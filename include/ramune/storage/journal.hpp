#pragma once
#include <limits>
#include <ramune/core.hpp>
#include <ramune/detail/wal.hpp>

namespace ramune {
// Two recovery banks. Steady-state append writes one atomic sector for
// small batches. Larger records publish their descriptor after all data.
// Hard state, truncation and snapshot publication are drained barriers.
template <block_device Device>
class journal {
    struct job {
        ticket id{};
        detail::buffer header, data;
        number address{}, body{}, sent{};
        bool last{};
    };

    Device& dev_;
    options opts_;
    detail::geometry format_;
    detail::manifest manifest_{};
    recovery state_;
    std::vector<job> jobs_;
    std::vector<std::size_t> free_, ready_;
    std::size_t head_{}, count_{}, pending_{};
    bool failed_{};

    static bool empty(bytes b) {
        return std::ranges::all_of(b, [](auto x) { return x == std::byte{}; });
    }

    number base_index() const { return state_.base ? state_.base->index : 0; }

    number end() const { return base_index() + state_.suffix.size(); }

    template <class Data, class F>
    void sync_chunks(number addr, Data data, F f) {
        while (!data.empty()) {
            const auto n = std::min<std::size_t>(dev_.max_transfer(), data.size());
            f(addr, data.first(n));
            data = data.subspan(n);
            addr += n;
        }
    }

    void read(number addr, detail::buffer& dst) {
        sync_chunks(addr, std::span(dst), [&](number a, auto p) { dev_.read(a, p); });
    }

    void open(open_mode mode) {
        detail::buffer page(format_.unit()), data;
        std::array<number, 2> roots{};
        for (number i = 0; i < 2; ++i) {
            read(i * format_.unit(), page);
            if (empty(page)) {
                continue;
            }
            auto m = format_.unpack(page);
            if (m.serial % 2 != i) {
                throw detail::bad_encoding{};
            }
            roots[i] = m.serial;
            if (m.serial > manifest_.serial) {
                manifest_ = m;
            }
        }
        auto& m = manifest_;
        if (mode == open_mode::create) {
            if (m.serial) {
                throw std::runtime_error("volume already initialized");
            }
            // A zeroed root pair alone is insufficient. An old descriptor
            // with a recycled generation could be mistaken for a fresh log.
            // Check only the assigned WAL extent, before writing anything.
            for (number address = 2 * format_.unit(); address < format_.size();) {
                auto n =
                    std::min<number>({format_.size() - address, dev_.max_transfer(), 1u << 20});
                data.resize(n);
                read(address, data);
                if (!empty(data)) {
                    throw std::runtime_error("WAL extent contains data");
                }
                address += n;
            }
        } else {
            if (!m.serial) {
                throw std::runtime_error("uninitialized WAL");
            }
            // A missing root must never roll a durable term/vote back to
            // the older descriptor. Generation one is the only bootstrap
            // exception and never contains votes or log slots.
            if (roots[(m.serial & 1) ^ 1] != m.serial - 1) {
                throw detail::bad_encoding{};
            }
            data.resize(format_.round(m.size));
            read(format_.bank(m), data);
            state_ = format_.load_image(data, m);
            while (state_.suffix.size() < opts_.capacity) {
                auto addr = format_.slot(m, state_.suffix.size());
                read(addr, page);
                if (empty(page)) {
                    break;
                }
                auto d = format_.parse(page);
                if (d.generation != m.generation) {
                    break;
                }
                if (d.first != end() + 1) {
                    throw detail::bad_encoding{};
                }
                if (d.external) {
                    data.resize(format_.round(d.size));
                    read(addr + format_.unit(), data);
                    format_.append(state_, d, data);
                } else {
                    format_.append(state_, d, bytes(page).subspan(detail::geometry::header_size));
                }
            }
            if (end() < m.required) {
                throw detail::bad_encoding{};
            }
            // Validate all term/configuration transitions before publishing.
            core verified(opts_, state_);
        }
        // Fence any durable records beyond the first hole. Even if a later
        // write fills that hole, the orphan suffix must never reappear.
        if (m.serial == UINT64_MAX) {
            throw detail::bad_encoding{};
        }
        ++m.serial;
        m.bank ^= 1;
        m.generation = m.serial;
        format_.store_image(data, m, state_);
        format_.pack(page, m);
        sync_chunks(format_.bank(m), bytes(data), [&](number a, auto p) { dev_.write_sync(a, p); });
        dev_.write_sync(format_.root(m), page);
        if (mode == open_mode::create) {
            // Leave two valid, consecutive roots before serving any writes.
            ++m.serial;
            format_.pack(page, m);
            dev_.write_sync(format_.root(m), page);
        }
    }

    void queue(std::size_t id) { ready_[(head_ + count_++) % jobs_.size()] = id; }

    void launch() {
        if (!count_ || failed_) {
            return;
        }
        auto i = ready_[head_];
        auto& j = jobs_[i];
        j.last = j.sent == j.data.size();
        const auto addr = j.last ? j.address : j.body + j.sent;
        auto b = j.last ? bytes(j.header) : bytes(j.data).subspan(j.sent);
        b = b.first(std::min<std::size_t>(b.size(), dev_.max_transfer()));
        auto s = dev_.try_write(i, addr, b);
        if (s == submission::busy) {
            return;
        }
        if (s == submission::failed) {
            failed_ = true;
            return;
        }
        ++pending_;
        if (!j.last) {
            j.sent += b.size();
        }
        head_ = (head_ + 1) % jobs_.size();
        --count_;
    }

    void stage(job& j, const write& w) {
        auto& m = manifest_;
        auto& suffix = state_.suffix;
        if (w.type == operation::append) {
            if (w.id.first != end() + 1 || suffix.size() + w.batch.size() > opts_.capacity ||
                w.state != state_.state) {
                throw detail::bad_encoding{};
            }
            j.address = format_.slot(m, suffix.size());
            j.body = j.address + format_.unit();
            format_.record(j.header, j.data, m, w);
            suffix.insert(suffix.end(), w.batch.begin(), w.batch.end());
            return;
        }
        if (m.serial == UINT64_MAX) {
            throw detail::bad_encoding{};
        }
        ++m.serial;
        if (w.type == operation::hard) {
            if (w.state.term < state_.state.term ||
                (w.state.term == state_.state.term && state_.state.vote &&
                 w.state.vote != state_.state.vote)) {
                throw detail::bad_encoding{};
            }
            state_.state = m.hard = w.state;
            m.required = end();
        } else {
            if (w.state != state_.state) {
                throw detail::bad_encoding{};
            }
            if (w.type == operation::replace) {
                if (w.id.first <= base_index() || w.id.first > end()) {
                    throw detail::bad_encoding{};
                }
                suffix.resize(w.id.first - 1 - base_index());
                suffix.insert(suffix.end(), w.batch.begin(), w.batch.end());
            } else {
                if (!w.checkpoint || w.checkpoint->index <= base_index()) {
                    throw detail::bad_encoding{};
                }
                if (w.retain_suffix) {
                    if (w.checkpoint->index > end()) {
                        throw detail::bad_encoding{};
                    }
                    suffix.erase(suffix.begin(),
                                 suffix.begin() +
                                     std::ptrdiff_t(w.checkpoint->index - base_index()));
                } else {
                    suffix.clear();
                }
                state_.base = w.checkpoint;
            }
            m.bank ^= 1;
            m.generation = m.serial;
            format_.store_image(j.data, m, state_);
            j.body = format_.bank(m);
        }
        format_.pack(j.header, m);
        j.address = format_.root(m);
    }

public:
    static number required_bytes(options opts, std::size_t unit) {
        return detail::geometry(opts, unit).size();
    }

    journal(Device& dev, options opts, open_mode mode)
        : dev_(dev), opts_(opts), format_(opts, dev.block_size()) {
        if (dev.size() < format_.size() || !dev.max_transfer() ||
            dev.max_transfer() % dev.block_size()) {
            throw std::invalid_argument("WAL device geometry");
        }
        core validate(opts);
        open(mode);
        state_.reserve(opts_.capacity, opts_.prefault);
        jobs_.resize(opts.window + 1);
        free_.reserve(jobs_.size());
        ready_.resize(jobs_.size());
        for (std::size_t i = 0; i < jobs_.size(); ++i) {
            free_.push_back(i);
            auto& j = jobs_[i];
            if (opts.prefault) {
                j.header.resize(format_.unit());
                j.data.resize(format_.stride() - format_.unit());
                j.data.clear();
            } else {
                j.header.reserve(format_.unit());
                j.data.reserve(format_.stride() - format_.unit());
            }
        }
    }

    journal(const journal&) = delete;
    journal& operator=(const journal&) = delete;

    ~journal() {
        // Ensure the device never holds a borrowed pointer past destruction.
        while (pending_) {
            if (dev_.poll()) {
                --pending_;
            }
        }
    }

    const recovery& opened() const {
        if (!idle() || failed_) {
            throw std::logic_error("WAL has unsettled or failed writes");
        }
        return state_;
    }

    bool idle() const noexcept { return !pending_ && (!count_ || failed_); }

    bool submit(const write& w) noexcept {
        if (failed_ || free_.empty() || (w.type != operation::append && !idle())) {
            return false;
        }
        try {
            auto i = free_.back();
            free_.pop_back();
            auto& j = jobs_[i];
            j.id = w.id;
            j.sent = 0;
            j.data.clear();
            stage(j, w);
            queue(i);
            launch();
            return !failed_;
        } catch (...) {
            failed_ = true;
            return false;
        }
    }

    std::optional<persisted> poll() {
        if (auto c = dev_.poll()) {
            --pending_;
            auto& j = jobs_.at(c->tag);
            if (!c->success) {
                failed_ = true;
            }
            if (failed_ || j.last) {
                const auto id = j.id;
                free_.push_back(c->tag);
                launch();
                return persisted{id, c->success && !failed_};
            }
            queue(c->tag);
        }
        if (count_ && !failed_) {
            auto i = ready_[head_];
            launch();
            if (failed_) {
                return persisted{jobs_[i].id, false};
            }
        }
        return {};
    }
};
} // namespace ramune

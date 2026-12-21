#include <cstdlib>
#include <limits>
#include <optional>
#include <ramune/codec.hpp>
#include <ramune/transport/fabric.hpp>
#include <rdma/fabric.h>
#include <rdma/fi_cm.h>
#include <rdma/fi_domain.h>
#include <rdma/fi_endpoint.h>
#include <rdma/fi_errno.h>
#include <rdma/fi_rma.h>

namespace ramune {
namespace {
constexpr std::uint32_t chunk_magic = 0x31464d52;
constexpr std::size_t chunk_header = 4 + 2 + 12 * sizeof(number) + 4;
using callback = void (*)(void*, const message&);
using info_ptr = std::unique_ptr<fi_info, decltype(&fi_freeinfo)>;

[[noreturn]] void error(std::string_view call, int code) {
    throw std::runtime_error(std::string(call) + " failed (" + fi_strerror(-code) + ")");
}
void check(int rc, std::string_view call) {
    if (rc < 0)
        error(call, rc);
}
template <class T>
struct closer {
    void operator()(T* object) const noexcept { fi_close(&object->fid); }
};
template <class T>
using handle = std::unique_ptr<T, closer<T>>;

info_ptr resolve(const fabric_options& opt) {
    info_ptr hints(fi_allocinfo(), fi_freeinfo);
    if (!hints)
        throw std::bad_alloc();
    auto copy = [](const std::string& name) -> char* {
        if (name.empty())
            return nullptr;
        auto* p = strdup(name.c_str());
        if (!p)
            throw std::bad_alloc();
        return p;
    };
    hints->ep_attr->type = FI_EP_RDM;
    hints->caps = FI_MSG;
    hints->mode = FI_CONTEXT | FI_CONTEXT2;
    hints->domain_attr->mr_mode = FI_MR_LOCAL | FI_MR_VIRT_ADDR | FI_MR_ALLOCATED | FI_MR_PROV_KEY;
    hints->domain_attr->threading = FI_THREAD_DOMAIN;
    hints->fabric_attr->prov_name = copy(opt.provider);
    hints->fabric_attr->name = copy(opt.fabric);
    hints->domain_attr->name = copy(opt.domain);
    fi_info* found{};
    check(fi_getinfo(FI_VERSION(1, 18), opt.source.empty() ? nullptr : opt.source.c_str(),
                     opt.service.empty() ? nullptr : opt.service.c_str(),
                     opt.source.empty() && opt.service.empty() ? 0 : FI_SOURCE, hints.get(),
                     &found),
          "fi_getinfo " + opt.provider);
    return {found, fi_freeinfo};
}
struct slot {
    fi_context2 context{};
    std::byte* data{};
    bool rx{};
};
struct outbound {
    message msg;
    std::size_t offset{};
};
struct inbound {
    message msg;
    std::shared_ptr<snapshot> image;
    std::vector<bool> seen;
    std::size_t received{};
    number touch{};
};
} // namespace

struct fabric_transport::impl {
    fabric_options opt;
    info_ptr info{nullptr, fi_freeinfo};
    handle<fid_fabric> fab;
    handle<fid_domain> domain;
    std::vector<std::byte> name, pool;
    std::vector<slot> slots;
    handle<fid_mr> mr;
    handle<fid_av> av;
    handle<fid_cq> cq;
    handle<fid_ep> ep;
    std::vector<slot*> free_tx, free_rx;
    std::array<fi_addr_t, 64> destinations{};
    std::array<std::vector<std::byte>, 64> routes;
    std::vector<entry> scratch;
    std::vector<outbound> sending;
    std::vector<inbound> receiving;
    std::size_t next{}, packet{}, inject_limit{};
    number clock{};
    fabric_stats counts;
    bool stopped{};

    explicit impl(fabric_options options) : opt(std::move(options)) {
        if (!bit(opt.self) || opt.provider.empty() || !opt.depth || opt.depth > 65536 ||
            !opt.batch || opt.batch > 65536 || !opt.snapshot_streams || !opt.fragments_per_poll ||
            opt.packet_size > (1u << 20) || opt.snapshot_limit > UINT32_MAX)
            throw std::invalid_argument("invalid fabric limits");
        info = resolve(opt);
        packet = std::min(opt.packet_size, info->ep_attr->max_msg_size);
        inject_limit = opt.inject ? info->tx_attr->inject_size : 0;
        fid_fabric* f{};
        check(fi_fabric(info->fabric_attr, &f, nullptr), "fi_fabric");
        fab.reset(f);
        fid_domain* d{};
        check(fi_domain(f, info.get(), &d, nullptr), "fi_domain");
        domain.reset(d);
        fi_av_attr addresses{};
        addresses.type = FI_AV_TABLE;
        addresses.count = 64;
        fid_av* a{};
        check(fi_av_open(d, &addresses, &a, nullptr), "fi_av_open");
        av.reset(a);
        fi_cq_attr cq_opts{};
        cq_opts.size = opt.depth * 2;
        cq_opts.format = FI_CQ_FORMAT_MSG;
        cq_opts.wait_obj = FI_WAIT_NONE;
        fid_cq* q{};
        check(fi_cq_open(d, &cq_opts, &q, nullptr), "fi_cq_open");
        cq.reset(q);
        fid_ep* e{};
        check(fi_endpoint(d, info.get(), &e, nullptr), "fi_endpoint");
        ep.reset(e);
        check(fi_ep_bind(e, &a->fid, 0), "bind av");
        check(fi_ep_bind(e, &q->fid, FI_TRANSMIT | FI_RECV), "bind cq");
        check(fi_enable(e), "fi_enable");
#if FI_MAJOR_VERSION > 2 || (FI_MAJOR_VERSION == 2 && FI_MINOR_VERSION >= 1)
        // efa-direct has different maxima for message and RMA operations.
        // Bound FI_MSG frames by the endpoint's actual negotiated limit.
        auto bound = [&](int option, std::size_t& value) {
            std::size_t maximum{}, length = sizeof(maximum);
            int rc = fi_getopt(&e->fid, FI_OPT_ENDPOINT, option, &maximum, &length);
            if (!rc && length == sizeof(maximum))
                value = std::min(value, maximum);
        };
        bound(FI_OPT_MAX_MSG_SIZE, packet);
        bound(FI_OPT_INJECT_MSG_SIZE, inject_limit);
#endif
        if (packet < codec::frame_overhead + opt.batch * codec::max_entry_size ||
            packet <= chunk_header || (info->mode & FI_MSG_PREFIX))
            throw std::invalid_argument("RDM packet cannot fit max append batch");
        if (opt.provider == "efa" && !opt.fabric.empty() &&
            (!info->fabric_attr->name || opt.fabric != info->fabric_attr->name))
            throw std::runtime_error("unexpected EFA fabric");
        name.resize(std::max<std::size_t>(info->src_addrlen, 512));
        auto length = name.size();
        check(fi_getname(&e->fid, name.data(), &length), "fi_getname");
        name.resize(length);
        destinations.fill(FI_ADDR_UNSPEC);
        auto stride = (packet + 63u) & ~std::size_t{63};
        pool.resize(2 * opt.depth * stride);
        if (info->domain_attr->mr_mode & FI_MR_LOCAL) {
            fid_mr* m{};
            check(fi_mr_reg(d, pool.data(), pool.size(), FI_SEND | FI_RECV, 0, 0, 0, &m, nullptr),
                  "fi_mr_reg");
            mr.reset(m);
        }
        scratch.resize(opt.batch);
        sending.resize(opt.snapshot_streams);
        receiving.resize(opt.snapshot_streams);
        slots.resize(opt.depth * 2);
        free_rx.reserve(opt.depth);
        free_tx.reserve(opt.depth);
        for (std::size_t i = 0; i < slots.size(); ++i) {
            auto& s = slots[i];
            s.data = pool.data() + i * stride;
            s.rx = i < opt.depth;
            (s.rx ? free_rx : free_tx).push_back(&s);
        }
        refill();
    }
    void* descriptor() const { return mr ? fi_mr_desc(mr.get()) : nullptr; }
    void refill() {
        while (!free_rx.empty()) {
            auto* s = free_rx.back();
            auto rc = fi_recv(ep.get(), s->data, packet, descriptor(), FI_ADDR_UNSPEC, &s->context);
            if (rc == -FI_EAGAIN)
                break;
            check(static_cast<int>(rc), "fi_recv");
            free_rx.pop_back();
        }
    }
    void connect(node_id id, bytes remote) {
        if (!bit(id) || id == opt.self || remote.size() != name.size() || stopped)
            throw std::invalid_argument("invalid peer endpoint");
        auto& saved = routes[id - 1];
        if (std::ranges::equal(saved, remote))
            return;
        auto& dest = destinations[id - 1];
        if (dest != FI_ADDR_UNSPEC) {
            // A route can be replaced only after its old sends have drained.
            if (free_tx.size() != opt.depth)
                throw std::logic_error("fabric sends pending");
            check(fi_av_remove(av.get(), &dest, 1, 0), "fi_av_remove");
            dest = FI_ADDR_UNSPEC;
            saved.clear();
        }
        auto rc = fi_av_insert(av.get(), remote.data(), 1, &dest, 0, nullptr);
        if (rc != 1) {
            dest = FI_ADDR_UNSPEC;
            error("fi_av_insert", rc < 0 ? rc : -FI_EINVAL);
        }
        saved.assign(remote.begin(), remote.end());
    }
    bool post(node_id to, std::size_t n) {
        auto* s = free_tx.back();
        auto dst = destinations[to - 1];
        if (n <= inject_limit) {
            auto rc = fi_inject(ep.get(), s->data, n, dst);
            if (rc == 0) {
                ++counts.injected;
                ++counts.posted;
                ++counts.completed;
                return true;
            }
            if (rc == -FI_EAGAIN) {
                ++counts.backpressure;
                return false;
            }
            if (rc == -FI_ENOSYS || rc == -FI_EOPNOTSUPP)
                inject_limit = 0;
            else {
                ++counts.errors;
                return false;
            }
        }
        auto rc = fi_send(ep.get(), s->data, n, descriptor(), dst, &s->context);
        if (rc) {
            if (rc == -FI_EAGAIN)
                ++counts.backpressure;
            else
                ++counts.errors;
            return false;
        }
        free_tx.pop_back();
        ++counts.posted;
        return true;
    }
    bool send(const message& m) {
        if (stopped || m.from != opt.self || !bit(m.to) ||
            destinations[m.to - 1] == FI_ADDR_UNSPEC || m.batch.size() > opt.batch)
            return false;
        if (m.checkpoint && m.checkpoint->data.size() > opt.snapshot_limit)
            return false;
        if (m.checkpoint && m.checkpoint->data.size() > packet - codec::frame_overhead) {
            if (m.type != rpc::install || !m.batch.empty())
                return false;
            outbound* empty = nullptr;
            for (auto& stream : sending) {
                auto& prev = stream.msg;
                if (!prev.checkpoint)
                    empty = &stream;
                if (prev.group == m.group && prev.to == m.to) {
                    if (prev.checkpoint != m.checkpoint || prev.term != m.term)
                        stream.offset = 0;
                    prev = m;
                    return true;
                }
            }
            if (!empty) {
                ++counts.backpressure;
                return false;
            }
            *empty = {m};
            return true;
        }
        if (free_tx.empty()) {
            ++counts.backpressure;
            return false;
        }
        auto n = codec::encode(m, {free_tx.back()->data, packet});
        return post(m.to, n);
    }
    bool fragment(outbound& stream) {
        const auto& m = stream.msg;
        const auto& s = *m.checkpoint;
        auto n = std::min(packet - chunk_header, s.data.size() - stream.offset);
        detail::encoder w({free_tx.back()->data, packet});
        w.integer(chunk_magic);
        w.byte(m.from);
        w.byte(m.to);
        for (number x : {m.group, m.term, m.seq, m.commit, s.index, s.term, s.config.voters,
                         s.config.next, s.config_index, number(s.data.size()),
                         number(stream.offset), number(packet - chunk_header)})
            w.integer(x);
        w.put(bytes(s.data).subspan(stream.offset, n));
        w.integer(codec::checksum(w.written()));
        if (!post(m.to, w.size()))
            return false;
        ++counts.fragments;
        stream.offset += n;
        if (stream.offset == s.data.size())
            stream = {};
        return true;
    }
    std::optional<message> decode(bytes data) {
        using namespace detail;
        if (decoder(data).integer<std::uint32_t>() != chunk_magic) {
            auto m = codec::decode(data, scratch, opt.snapshot_limit);
            if (m.to != opt.self || destinations[m.from - 1] == FI_ADDR_UNSPEC)
                throw bad_encoding{};
            return m;
        }
        if (data.size() <= chunk_header || decoder(data.last(4)).integer<std::uint32_t>() !=
                                               codec::checksum(data.first(data.size() - 4)))
            throw bad_encoding{};
        decoder r(data.subspan(4, data.size() - 8));
        message m;
        m.type = rpc::install;
        m.from = r.byte();
        m.to = r.byte();
        m.group = r.word();
        m.term = r.word();
        m.seq = r.word();
        m.commit = r.word();
        m.index = r.word();
        m.log_term = r.word();
        configuration config{r.word(), r.word()};
        auto ci = r.word(), total = r.word(), offset = r.word(), unit = r.word();
        if (!bit(m.from) || destinations[m.from - 1] == FI_ADDR_UNSPEC || m.to != opt.self ||
            !m.group || !m.term || !m.seq || !m.index || !config.voters || ci > m.index ||
            !m.log_term || m.log_term > m.term || total > opt.snapshot_limit ||
            unit != packet - chunk_header || offset >= total || offset % unit ||
            r.left() != std::min(total - offset, unit))
            throw bad_encoding{};
        auto* stream = &receiving.front();
        for (auto& candidate : receiving) {
            if (candidate.msg.group == m.group && candidate.msg.from == m.from) {
                stream = &candidate;
                break;
            }
            if (candidate.touch < stream->touch)
                stream = &candidate;
        }
        auto& old = stream->msg;
        const bool same_peer = old.group == m.group && old.from == m.from;
        if (same_peer && (old.term > m.term || (old.term == m.term && old.index > m.index)))
            return {};
        if (!same_peer || m.term != old.term || m.index != old.index ||
            m.log_term != old.log_term || stream->image->config != config ||
            stream->image->config_index != ci || stream->image->data.size() != total) {
            *stream = {};
            stream->image = std::make_shared<snapshot>(m.index, m.log_term, config, ci);
            stream->image->data.resize(total);
            stream->seen.resize((total - 1) / unit + 1);
        } else {
            m.seq = std::max(m.seq, old.seq);
        }
        old = m;
        stream->touch = ++clock;
        if (!stream->seen[offset / unit]) {
            auto payload = r.take(r.left());
            std::memcpy(stream->image->data.data() + offset, payload.data(), payload.size());
            stream->seen[offset / unit] = true;
            stream->received += payload.size();
        }
        if (stream->received != total)
            return {};
        m.checkpoint = std::move(stream->image);
        *stream = {};
        return m;
    }
    void release(slot* s) {
        if (s->rx)
            free_rx.push_back(s);
        else {
            ++counts.completed;
            free_tx.push_back(s);
        }
    }
    bool poll(std::size_t budget, void* context, callback receive) {
        if (stopped || !budget)
            return false;
        bool work = false;
        std::array<fi_cq_msg_entry, 32> completions;
        while (budget) {
            auto rc =
                fi_cq_read(cq.get(), completions.data(), std::min(completions.size(), budget));
            if (rc == -FI_EAGAIN || rc == 0)
                break;
            work = true;
            if (rc == -FI_EAVAIL) {
                fi_cq_err_entry err{};
                const auto got = fi_cq_readerr(cq.get(), &err, 0);
                if (got == -FI_EAGAIN)
                    break;
                check(static_cast<int>(got), "fi_cq_readerr");
                ++counts.errors;
                if (err.op_context)
                    release(static_cast<slot*>(err.op_context));
                --budget;
                continue;
            }
            check(static_cast<int>(rc), "fi_cq_read");
            budget -= static_cast<std::size_t>(rc);
            for (auto& completion : std::span(completions).first(static_cast<std::size_t>(rc))) {
                auto* s = static_cast<slot*>(completion.op_context);
                if (!s)
                    throw std::runtime_error("missing libfabric completion context");
                release(s);
                if (!s->rx)
                    continue;
                ++counts.received;
                std::optional<message> m;
                try {
                    if (completion.len > packet)
                        throw detail::bad_encoding{};
                    m = decode({s->data, completion.len});
                } catch (const detail::bad_encoding&) {
                    ++counts.malformed;
                }
                if (m)
                    receive(context, *m);
            }
        }
        refill();
        std::size_t skipped = 0;
        for (auto left = opt.fragments_per_poll;
             left && !free_tx.empty() && skipped < sending.size();) {
            auto& stream = sending[next];
            next = (next + 1) % sending.size();
            if (!stream.msg.checkpoint) {
                ++skipped;
                continue;
            }
            skipped = 0;
            if (!fragment(stream))
                break;
            --left;
            work = true;
        }
        return work;
    }
};
fabric_transport::fabric_transport(fabric_options options)
    : p_(std::make_unique<impl>(std::move(options))) {
}
fabric_transport::~fabric_transport() = default;
bytes fabric_transport::address() const noexcept {
    return p_->name;
}
std::string_view fabric_transport::provider() const noexcept {
    return p_->info->fabric_attr->prov_name;
}
std::string_view fabric_transport::fabric() const noexcept {
    return p_->info->fabric_attr->name;
}
std::string_view fabric_transport::domain() const noexcept {
    auto* name = p_->info->domain_attr->name;
    return name ? name : "";
}
std::size_t fabric_transport::inject_size() const noexcept {
    return p_->inject_limit;
}
bool fabric_transport::registered_memory() const noexcept {
    return bool(p_->mr);
}
std::size_t fabric_transport::packet_size() const noexcept {
    return p_->packet;
}
fabric_stats fabric_transport::stats() const noexcept {
    return p_->counts;
}
void fabric_transport::connect(node_id id, bytes remote) {
    p_->connect(id, remote);
}
bool fabric_transport::send(const message& m) {
    return p_->send(m);
}
bool fabric_transport::progress(std::size_t budget, void* context, callback receive) {
    return p_->poll(budget, context, receive);
}
void fabric_transport::stop() noexcept {
    // Protocol clients have already detached all waiters. Close the endpoint
    // before releasing any posted buffers, even if the remote peer has died.
    p_->stopped = true;
    p_->ep.reset();
    p_->sending.clear();
    p_->receiving.clear();
}
bool fabric_transport::idle() const noexcept {
    return p_->stopped || (p_->free_tx.size() == p_->opt.depth &&
                           std::ranges::none_of(p_->sending, [](auto& stream) {
                               return bool(stream.msg.checkpoint);
                           }));
}
} // namespace ramune

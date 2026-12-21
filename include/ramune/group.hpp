#pragma once
#include <cassert>
#include <limits>
#include <okonomiyaki/runtime/scheduler.hpp>
#include <ramune/services.hpp>
#include <random>

namespace ramune {
namespace rt = okonomiyaki::runtime;
inline constexpr number never = std::numeric_limits<number>::max();
struct timing {
    number heartbeat_us = 40'000;
    number election_us = 250'000; // Randomized in [election_us, 2*election_us).
    number seed = 0;              // Supply independent seeds for reproducible simulations.
};
struct completion {
    void* context{};
    void (*callback)(void*, const result&) noexcept {};
};
struct group_stats {
    number admitted{}, rejected{}, sends{}, dropped{}, writes{}, applied{}, timeouts{},
        applied_before_local{};
};

namespace detail {
struct waiter {
    number term{}, index{}, deadline = never;
    wait_for mode{};
    completion direct{};
    std::optional<rt::promise<result>> promise;
    bool active() const noexcept { return promise.has_value() || direct.callback; }
    void finish(status s, const output& value = {}) {
        if (!active())
            return;
        auto stored = std::exchange(promise, {});
        auto cb = std::exchange(direct, {});
        result r{s, term, index, value};
        deadline = never;
        if (stored)
            stored->set_value(std::move(r));
        else
            cb.callback(cb.context, r);
    }
};
inline rt::future<result> resolved(status s) {
    rt::promise<result> ready;
    auto f = ready.get_future();
    ready.set_value(result{s});
    return f;
}
} // namespace detail

// A checkpoint can only be sealed by replaying an immutable applied
// prefix. A state machine may share its checkpoint format across sinks.
template <class Machine>
struct checkpoint_format {
    using type = Machine;
};
template <class Machine>
    requires requires { typename Machine::checkpoint_format; }
struct checkpoint_format<Machine> {
    using type = typename Machine::checkpoint_format;
};
template <class Machine>
using checkpoint_format_t = typename checkpoint_format<Machine>::type;

template <class Format>
class prepared_checkpoint {
    friend class checkpoint_job;
    image result_, previous_;
    number group_, incarnation_;
    node_id self_;
    prepared_checkpoint(image result, image previous, number group_id, number incarnation,
                        node_id self)
        : result_(std::move(result)), previous_(std::move(previous)), group_(group_id),
          incarnation_(incarnation), self_(self) {}

public:
    const snapshot* operator->() const noexcept { return result_.get(); }
    const image& value() const noexcept { return result_; }
    bool matches(const core& source) const noexcept {
        const auto& o = source.limits();
        return result_ && group_ == o.group && incarnation_ == o.incarnation && self_ == o.self &&
               previous_ == source.base();
    }
};

// Construct on the owning shard. Backends and machine outlive the group.
// Callbacks must be nonblocking and must not reenter the driver.
template <Transport Net, Storage Store, StateMachine Machine, Clock Time = monotonic_clock>
class group {
    core protocol_;
    Net& net_;
    Store& store_;
    Machine& machine_;
    Time time_;
    timing timer_;
    std::mt19937_64 random_;
    number election_at_{}, pulse_at_{}, leader_contact_until_{}, next_deadline_ = never;
    bool closing_{}, failed_{}, running_{};
    effects out_{192}; // At most three control/data packets per peer.
    application pending_{};
    image queued_checkpoint_;
    std::vector<output> results_;
    std::vector<detail::waiter> waiters_;
    detail::waiter read_, change_, snapshot_;
    members requested_{};
    std::optional<rt::promise<void>> closed_;
    group_stats counters_;

    bool accepts(const command& c) const {
        if (c.size > command::capacity)
            return false;
        if constexpr (requires { machine_.accepts(c); })
            return machine_.accepts(c);
        return true;
    }
    bool valid(entries batch) const {
        for (const auto& e : batch)
            if (e.type == kind::data && !accepts(e.value))
                return false;
        return true;
    }

    struct guard {
        bool& flag;
        explicit guard(bool& f) : flag(f) {
            assert(!flag);
            flag = true;
        }
        ~guard() { flag = false; }
    };
    void reset_timer() {
        election_at_ = time_() + timer_.election_us + random_() % timer_.election_us;
    }
    detail::waiter& slot(number i) { return waiters_[(i - 1) % waiters_.size()]; }
    void abandon() {
        for (auto& w : waiters_)
            w.finish(status::unknown);
        read_.finish(status::unknown);
        change_.finish(status::unknown);
        next_deadline_ = snapshot_.deadline;
    }
    void fail() {
        failed_ = true;
        abandon();
        queued_checkpoint_.reset();
        snapshot_.finish(status::unknown);
    }
    status unavailable() const noexcept {
        if (failed_)
            return status::failed;
        if (closing_)
            return status::closed;
        if (running_)
            return status::busy;
        return status::ok;
    }
    void expire(number now) {
        if (now < next_deadline_)
            return;
        next_deadline_ = never;
        auto expire_one = [&](detail::waiter& w) {
            if (!w.active())
                return;
            if (w.deadline <= now) {
                ++counters_.timeouts;
                w.finish(status::unknown);
            } else
                next_deadline_ = std::min(next_deadline_, w.deadline);
        };
        for (auto& w : waiters_)
            expire_one(w);
        expire_one(change_);
        expire_one(snapshot_);
        if (!snapshot_.active())
            queued_checkpoint_.reset();
        if (read_.active() && read_.deadline <= now) {
            expire_one(read_);
            drive(abort_read{protocol_.read_round()});
        } else
            expire_one(read_);
    }
    // A large state machine can build a replacement exactly once, before
    // the install is submitted. Activation follows successful publication.
    static constexpr bool staged_restore = requires(Machine& machine, bytes data) {
        { machine.prepare_restore(data) } -> std::same_as<bool>;
        { machine.activate_restore() } -> std::same_as<bool>;
    };
    bool stage_install(bytes data) {
        if constexpr (staged_restore)
            return machine_.prepare_restore(data);
        else
            return machine_.validate(data);
    }
    bool activate_install(bytes data) {
        if constexpr (staged_restore)
            return machine_.activate_restore();
        else
            return machine_.restore(data);
    }
    // All networking happens after durable barrier checks in core.
    void dispatch(progress old) try {
        auto p = protocol_.inspect();
        if (p.state == role::failed) {
            fail();
            return;
        }
        if (out_.restore && !activate_install(out_.restore->data)) {
            fail();
            return;
        }
        if (out_.io.id.serial) {
            if (out_.io.type == operation::install && !stage_install(out_.io.checkpoint->data)) {
                fail();
                return;
            }
            ++counters_.writes;
            if (!store_.submit(out_.io)) {
                fail();
                return;
            }
        }
        for (const auto& m : out_.sends) {
            ++counters_.sends;
            if (!net_.send(m))
                ++counters_.dropped;
        }
        if (out_.reset_timeout || (p.state != role::leader && old.state == role::leader))
            reset_timer();
        if ((p.state == role::leader || p.state == role::candidate) && old.state != p.state)
            pulse_at_ = time_() + timer_.heartbeat_us;
        if (out_.apply.first) {
            assert(!pending_.first);
            pending_ = out_.apply;
        }
        if (change_.active() && p.term == change_.term && p.config.voters == requested_ &&
            !p.config.next && p.config_index <= p.commit) {
            change_.index = p.config_index;
            change_.finish(status::ok);
        }
        if (snapshot_.active() && p.snapshot >= snapshot_.index)
            snapshot_.finish(status::ok);
        if (old.state == role::leader && p.state != role::leader) {
            abandon();
            return;
        }
        if (p.state != role::leader)
            return;
        for (number k = old.commit + 1; k <= p.commit; ++k) {
            auto& w = slot(k);
            if (w.index == k && w.term == p.term && w.mode == wait_for::committed)
                w.finish(status::ok);
        }
        if (out_.readable.round) {
            read_.index = out_.readable.index;
            read_.finish(status::ok);
        } else if (read_.active() && !protocol_.read_round())
            read_.finish(status::unknown);
    } catch (...) {
        // A synchronous adapter exception may follow submission. Never
        // report a known rejection for an already admitted request.
        fail();
    }
    template <class E>
    status drive(const E& ev) {
        auto old = protocol_.inspect();
        auto s = protocol_.step(ev, out_);
        dispatch(old);
        return failed_ ? status::failed : s;
    }
    void publish_when_drained() {
        if (!queued_checkpoint_ || protocol_.writing())
            return;
        auto candidate = std::exchange(queued_checkpoint_, {});
        auto s = drive(ramune::checkpoint{candidate});
        if (s != status::ok)
            snapshot_.finish(s);
    }
    void apply_pending() {
        auto a = std::exchange(pending_, {});
        auto results = std::span(results_).first(a.batch.size());
        for (std::size_t i = 0; i < a.batch.size();) {
            if (a.batch[i].type != kind::data) {
                ++i;
                continue;
            }
            auto first = i;
            while (i < a.batch.size() && a.batch[i].type == kind::data)
                ++i;
            auto n = i - first;
            machine_.apply(a.first + first, a.batch.subspan(first, n), results.subspan(first, n));
            counters_.applied += n;
            auto local = protocol_.inspect().durable;
            auto through = a.first + i - 1;
            if (local < through)
                counters_.applied_before_local += std::min<number>(n, through - local);
        }
        if (drive(executed{a.last()}) != status::ok) {
            fail();
            return;
        }
        for (std::size_t i = 0; i < a.batch.size(); ++i) {
            auto k = a.first + i;
            auto& w = slot(k);
            if (w.index == k && w.term == a.batch[i].term && w.mode == wait_for::applied)
                w.finish(status::ok, results[i]);
        }
    }
    template <class E>
    rt::future<result> request(E ev, detail::waiter& w, number index, number deadline,
                               wait_for mode = wait_for::applied) {
        if (auto s = unavailable(); s != status::ok)
            return detail::resolved(s);
        if constexpr (std::is_same_v<E, proposals> || std::is_same_v<E, ramune::reconfigure>)
            if (queued_checkpoint_)
                return detail::resolved(status::busy);
        if (w.active() || (deadline != never && deadline <= time_()))
            return detail::resolved(status::busy);
        guard g(running_);
        auto old = inspect();
        rt::promise<result> promise;
        auto f = promise.get_future();
        auto s = protocol_.step(ev, out_);
        if (s != status::ok) {
            promise.set_value(result{s});
            ++counters_.rejected;
        } else {
            w = {old.term, index, deadline, mode, {}, std::move(promise)};
            next_deadline_ = std::min(next_deadline_, deadline);
            if constexpr (std::is_same_v<E, proposals>)
                ++counters_.admitted;
            if constexpr (std::is_same_v<E, ramune::reconfigure>)
                requested_ = ev.voters;
        }
        dispatch(old);
        return f;
    }

public:
    group(options o, Net& net, Store& store, Machine& machine, Time time = {}, timing schedule = {})
        : protocol_(o, store.opened()), net_(net), store_(store), machine_(machine),
          time_(std::move(time)), timer_(schedule),
          random_(schedule.seed ? schedule.seed : std::random_device{}()), results_(o.apply_budget),
          waiters_(o.window + 1) {
        if (!timer_.heartbeat_us || timer_.election_us <= timer_.heartbeat_us ||
            timer_.election_us > never / 4 || !store_.idle())
            throw std::invalid_argument("invalid timer or non-idle storage");
        if (!valid(store_.opened().suffix))
            throw std::invalid_argument("invalid state machine command in WAL");
        if (auto s = protocol_.base(); s && !machine_.restore(s->data))
            throw std::invalid_argument("invalid state machine snapshot");
        reset_timer();
    }
    progress inspect() const noexcept {
        auto p = protocol_.inspect();
        if (failed_)
            p.state = role::failed;
        return p;
    }
    const core& protocol() const noexcept { return protocol_; }
    const group_stats& stats() const noexcept { return counters_; }
    rt::future<result> propose(const command& cmd, wait_for mode = wait_for::applied,
                               number deadline = never) {
        if (!accepts(cmd))
            return detail::resolved(status::invalid);
        auto index = inspect().last + 1;
        return request(proposals{{&cmd, 1}}, slot(index), index, deadline, mode);
    }
    status propose_batch(std::span<const command> values,
                         std::span<const completion> callbacks = {},
                         wait_for mode = wait_for::applied, number deadline = never) {
        if (auto s = unavailable(); s != status::ok)
            return s;
        if (!callbacks.empty() && values.size() != callbacks.size())
            return status::invalid;
        for (const auto& value : values)
            if (!accepts(value))
                return status::invalid;
        if (queued_checkpoint_ || (deadline != never && deadline <= time_()))
            return status::busy;
        guard g(running_);
        auto old = inspect();
        auto s = protocol_.step(proposals{values}, out_);
        if (s == status::ok) {
            counters_.admitted += values.size();
            for (std::size_t i = 0; i < callbacks.size(); ++i) {
                auto k = old.last + 1 + i;
                assert(!slot(k).active());
                slot(k) = {old.term, k, deadline, mode, callbacks[i], {}};
            }
            if (!callbacks.empty())
                next_deadline_ = std::min(next_deadline_, deadline);
        } else
            counters_.rejected += values.size();
        dispatch(old);
        return s;
    }
    rt::future<result> read_index(number deadline = never) {
        return request(read_request{}, read_, 0, deadline);
    }
    rt::future<result> reconfigure(members target, number deadline = never) {
        return request(ramune::reconfigure{target}, change_, 0, deadline);
    }
    // Only the drained publication step excludes ordinary writes. In-flight
    // appends may complete while the sealed image waits for the barrier.
    rt::future<result> checkpoint(const prepared_checkpoint<checkpoint_format_t<Machine>>& snap,
                                  number deadline = never) {
        if (auto s = unavailable(); s != status::ok)
            return detail::resolved(s);
        if (!snap.matches(protocol_) || snap->data.size() > protocol_.limits().snapshot_limit)
            return detail::resolved(status::invalid);
        if constexpr (requires { machine_.compatible(bytes{}); })
            if (!machine_.compatible(snap->data))
                return detail::resolved(status::invalid);
        auto p = inspect();
        if (p.barrier || snapshot_.active() || (deadline != never && deadline <= time_()))
            return detail::resolved(status::busy);
        guard g(running_);
        rt::promise<result> promise;
        auto f = promise.get_future();
        snapshot_ = {p.term, snap->index, deadline, wait_for::applied, {}, std::move(promise)};
        next_deadline_ = std::min(next_deadline_, deadline);
        queued_checkpoint_ = snap.value();
        publish_when_drained();
        return f;
    }
    status receive(const message& m) {
        if (auto s = unavailable(); s != status::ok)
            return s;
        guard g(running_);
        if (m.type == rpc::pre_vote && time_() < leader_contact_until_)
            return status::busy;
        if (queued_checkpoint_ && (m.type == rpc::install || !m.batch.empty()) &&
            m.term <= inspect().term)
            return status::busy;
        if (!valid(m.batch))
            return status::invalid;
        if (m.checkpoint && m.checkpoint->data.size() > protocol_.limits().snapshot_limit)
            return status::invalid;
        const auto s = drive(m);
        if (out_.reset_timeout &&
            (m.type == rpc::append || m.type == rpc::install || m.type == rpc::probe))
            leader_contact_until_ = time_() + timer_.election_us;
        return s;
    }
    status campaign() {
        if (auto s = unavailable(); s != status::ok)
            return s;
        guard g(running_);
        return drive(ramune::campaign{});
    }
    // At most one bounded application span and budget device callbacks.
    bool poll(std::size_t budget = 16) {
        if (running_)
            return false;
        guard g(running_);
        bool work = false;
        try {
            const auto now = time_();
            if (!closing_ && !failed_)
                expire(now);
            for (std::size_t i = 0; i < budget; ++i) {
                auto event = store_.poll();
                if (!event)
                    break;
                work = true;
                if (!closing_ && !failed_)
                    drive(*event);
            }
            if (closing_ || failed_) {
                if (closing_ && store_.idle() && closed_) {
                    closed_->set_value();
                    closed_.reset();
                }
                return work;
            }
            if (queued_checkpoint_ && !protocol_.writing()) {
                publish_when_drained();
                if (failed_)
                    return true;
                work = true;
            }
            if (pending_.first) {
                apply_pending();
                work = true;
            }
            if (failed_)
                return true;
            const auto state = inspect().state;
            if (state == role::leader ||
                ((state == role::candidate || protocol_.pre_electing()) && now < election_at_)) {
                if (now >= pulse_at_) {
                    pulse_at_ = now + timer_.heartbeat_us;
                    drive(pulse{});
                    work = true;
                }
            } else if (now >= election_at_) {
                reset_timer();
                pulse_at_ = now + timer_.heartbeat_us;
                drive(pre_election{});
                work = true;
            }
        } catch (...) {
            fail();
            return true;
        }
        return work;
    }
    bool cancel(number index) {
        if (!index || running_)
            return false;
        guard g(running_);
        auto& w = slot(index);
        if (w.index != index || !w.active())
            return false;
        w.finish(status::unknown);
        return true;
    }
    void stop() {
        if (closing_)
            return;
        guard g(running_);
        closing_ = true;
        abandon();
        queued_checkpoint_.reset();
        snapshot_.finish(status::unknown);
    }
    rt::future<void> close() {
        if (closed_)
            throw std::logic_error("close already awaited");
        stop();
        closed_.emplace();
        auto f = closed_->get_future();
        if (store_.idle()) {
            closed_->set_value();
            closed_.reset();
        }
        return f;
    }
    bool drained() const noexcept { return closing_ && store_.idle() && !closed_; }
};
} // namespace ramune

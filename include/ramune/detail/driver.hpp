#pragma once

#include <cassert>
#include <optional>

#include <ramune/checkpoint.hpp>
#include <ramune/detail/election.hpp>
#include <ramune/detail/pending.hpp>

namespace ramune::detail {

// Coordinates effects on one shard. No application coroutine runs inside a
// transition. The direct bulk sinks must be nonblocking and non-reentrant.
template <message_transport Net, log_storage Store, state_machine Machine, clock_source Time>
class driver {
    using codec = application_codec<Machine>;
    using requests = pending_requests<codec>;
    using command_type = typename codec::command_type;
    using reply_type = typename codec::reply_type;

    core protocol_;
    Net& net_;
    Store& store_;
    Machine& machine_;
    [[no_unique_address]] Time time_;
    election_timer timer_;
    bool closing_{}, failed_{}, running_{};
    effects out_{192}; // At most three packets per peer in one transition.
    image queued_checkpoint_;
    std::vector<output> results_;
    std::vector<command> encoded_;
    requests requests_;
    members requested_{};
    std::optional<rt::promise<void>> closed_;
    group_stats counters_;

    class transition {
        bool& running_;

    public:
        explicit transition(bool& running) noexcept : running_(running) {
            assert(!running_);
            running_ = true;
        }

        transition(const transition&) = delete;
        transition& operator=(const transition&) = delete;

        ~transition() { running_ = false; }
    };

    bool accepts(const command& c) const {
        if (c.size > command::capacity) {
            return false;
        }
        if constexpr (requires { machine_.accepts(c); }) {
            return machine_.accepts(c);
        }
        return true;
    }

    bool valid(entries batch) const {
        for (const auto& e : batch) {
            if (e.type == kind::data && !accepts(e.value)) {
                return false;
            }
        }
        return true;
    }

    [[gnu::cold]] void fail() {
        failed_ = true;
        queued_checkpoint_.reset();
        requests_.stop();
    }

    status unavailable() const noexcept {
        if (failed_) {
            return status::failed;
        }
        if (closing_) {
            return status::closed;
        }
        if (running_) {
            return status::busy;
        }
        return status::ok;
    }

    [[nodiscard]] bool expired(deadline until) { return until != no_deadline && until <= time_(); }

    // A large state machine can build a replacement exactly once, before
    // the install is submitted. Activation follows successful publication.
    static constexpr bool staged_restore = requires(Machine& machine, bytes data) {
        { machine.prepare_restore(data) } -> std::same_as<bool>;
        { machine.activate_restore() } -> std::same_as<bool>;
    };

    bool stage_install(bytes data) {
        if constexpr (staged_restore) {
            return machine_.prepare_restore(data);
        } else {
            return machine_.validate(data);
        }
    }

    bool activate_install(bytes data) {
        if constexpr (staged_restore) {
            return machine_.activate_restore();
        } else {
            return machine_.restore(data);
        }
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
            if (!net_.send(m)) {
                ++counters_.dropped;
            }
        }
        if (out_.reset_timeout || (p.state != role::leader && old.state == role::leader)) {
            timer_.reset(time_());
        }
        if ((p.state == role::leader || p.state == role::candidate) && old.state != p.state) {
            timer_.schedule_pulse(time_());
        }
        auto& change = requests_.change;
        if (change.active() && p.term == change.position().term.value &&
            p.config.voters == requested_ && !p.config.next && p.config_index <= p.commit) {
            change.resolve({p.config_index});
        }
        auto& snapshot = requests_.snapshot;
        if (snapshot.active() && p.snapshot >= snapshot.position().index.value) {
            snapshot.finish(status::ok);
        }
        if (old.state == role::leader && p.state != role::leader) {
            requests_.step_down();
            return;
        }
        if (p.state != role::leader) {
            return;
        }
        for (number k = old.commit + 1; k <= p.commit; ++k) {
            requests_.at({k}).complete({{p.term}, {k}}, wait_for::committed);
        }
        auto& read = requests_.read;
        if (out_.readable.round) {
            read.resolve({out_.readable.index});
        } else if (read.active() && !protocol_.read_round()) {
            read.finish(status::unknown);
        }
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
        if (!queued_checkpoint_ || protocol_.writing()) {
            return;
        }
        auto candidate = std::exchange(queued_checkpoint_, {});
        auto s = drive(ramune::checkpoint{candidate});
        if (s != status::ok) {
            requests_.snapshot.finish(s);
        }
    }

    void apply_pending(application a) {
        auto results = std::span(results_).first(a.batch.size());
        for (std::size_t i = 0; i < a.batch.size();) {
            if (a.batch[i].type != kind::data) {
                ++i;
                continue;
            }
            auto first = i;
            while (i < a.batch.size() && a.batch[i].type == kind::data) {
                ++i;
            }
            auto n = i - first;
            machine_.apply(a.first + first, a.batch.subspan(first, n), results.subspan(first, n));
            counters_.applied += n;
            auto local = protocol_.inspect().durable;
            auto through = a.first + i - 1;
            if (local < through) {
                counters_.applied_before_local += std::min<number>(n, through - local);
            }
        }
        if (drive(executed{a.last()}) != status::ok) {
            fail();
            return;
        }
        // executed invalidated the previous view. This committed range is
        // still in the log until a later checkpoint can reclaim it.
        const auto completed = protocol_.view(a.first, results.size());
        if (completed.size() != results.size()) {
            fail();
            return;
        }
        for (std::size_t i = 0; i < completed.size(); ++i) {
            auto k = a.first + i;
            requests_.at({k}).complete({{completed[i].term}, {k}}, wait_for::applied, results[i]);
        }
    }

    // All submission styles pass this point. Install the destination after
    // admission and before any synchronous storage or transport failure.
    template <class Register>
        requires std::is_nothrow_invocable_v<Register&, log_position>
    status admit(std::span<const command> values, deadline until, Register&& record) {
        if (auto s = unavailable(); s != status::ok) {
            return s;
        }
        for (const auto& value : values) {
            if (!accepts(value)) {
                return status::invalid;
            }
        }
        if (queued_checkpoint_ || expired(until)) {
            return status::busy;
        }
        transition guard(running_);
        const auto old = inspect();
        auto code = protocol_.step(proposals{values}, out_);
        if (code == status::ok) {
            counters_.admitted += values.size();
            record(log_position{{old.term}, {old.last + 1}});
        } else {
            ++counters_.rejected;
        }
        dispatch(old);
        return code;
    }

    [[nodiscard]] static rt::future<result> resolved(status code) {
        rt::promise<result> ready;
        auto future = ready.get_future();
        ready.set_value(result{code});
        return future;
    }

    template <class Event>
    rt::future<result> control(Event event, typename requests::slot& request, deadline until) {
        if (auto code = unavailable(); code != status::ok) {
            return resolved(code);
        }
        if constexpr (std::same_as<Event, ramune::reconfigure>) {
            if (queued_checkpoint_) {
                return resolved(status::busy);
            }
        }
        if (request.active() || expired(until)) {
            return resolved(status::busy);
        }
        transition guard(running_);
        const auto old = inspect();
        rt::promise<result> promise;
        auto future = promise.get_future();
        const auto code = protocol_.step(event, out_);
        if (code != status::ok) {
            promise.set_value(result{code});
            ++counters_.rejected;
        } else {
            requests_.bind(request, {{old.term}, {}}, until, wait_for::applied, std::move(promise));
            if constexpr (std::same_as<Event, ramune::reconfigure>) {
                requested_ = event.voters;
            }
        }
        dispatch(old);
        return future;
    }

public:
    using scoped_results = typename requests::scoped_results;

    driver(options o, Net& net, Store& store, Machine& machine, Time time, timing schedule)
        : protocol_(o, store.opened()), net_(net), store_(store), machine_(machine),
          time_(std::move(time)), timer_(schedule), results_(o.apply_budget),
          encoded_(typed_state_machine<Machine> ? o.batch : 0), requests_(o.window) {
        if (!store_.idle()) {
            throw std::invalid_argument("storage must be idle on open");
        }
        if (!valid(store_.opened().suffix)) {
            throw std::invalid_argument("invalid state machine command in WAL");
        }
        if (auto s = protocol_.base(); s && !machine_.restore(s->data)) {
            throw std::invalid_argument("invalid state machine snapshot");
        }
        timer_.reset(time_());
    }

    ~driver() { stop(); }

    [[nodiscard]] progress inspect() const noexcept {
        auto p = protocol_.inspect();
        if (failed_) {
            p.state = role::failed;
        }
        return p;
    }

    [[nodiscard]] const core& protocol() const noexcept { return protocol_; }

    [[nodiscard]] const group_stats& stats() const noexcept { return counters_; }

    // The encoded scratch span is valid only through admission. No borrowed
    // command bytes cross the suspension point.
    [[nodiscard]] status start(std::span<const command_type> input, scoped_results& scope,
                               deadline until) {
        auto attach = [&](log_position first) noexcept {
            requests_.attach(first, until, scope);
        };
        if constexpr (typed_state_machine<Machine>) {
            if (auto code = unavailable(); code != status::ok) {
                return code;
            }
            if (input.empty() || input.size() > encoded_.size()) {
                return status::invalid;
            }
            for (std::size_t i = 0; i < input.size(); ++i) {
                encoded_[i] = codec::encode(input[i]);
            }
            return admit(std::span(encoded_).first(input.size()), until, attach);
        } else {
            return admit(input, until, attach);
        }
    }

    [[nodiscard]] rt::future<reply_type> submit(const command_type& input, deadline until,
                                                log_position* position = nullptr) {
        const auto& encoded = codec::encode(input);
        typename requests::submitted target;
        auto future = target.promise.get_future();
        auto code = admit({&encoded, 1}, until, [&](log_position id) noexcept {
            if (position) {
                *position = id;
            }
            requests_.bind(requests_.at(id.index), id, until, wait_for::applied, std::move(target));
        });
        if (code != status::ok) {
            target.promise.set_value(codec::decode(result{code}));
        }
        return future;
    }

    [[nodiscard]] rt::future<result> propose(const command& value, wait_for mode, deadline until) {
        rt::promise<result> promise;
        auto future = promise.get_future();
        auto code = admit({&value, 1}, until, [&](log_position id) noexcept {
            requests_.bind(requests_.at(id.index), id, until, mode, std::move(promise));
        });
        if (code != status::ok) {
            promise.set_value(result{code});
        }
        return future;
    }

    template <result_sink Sink>
    [[nodiscard]] status propose_batch(std::span<const command> values, std::span<Sink> sinks,
                                       wait_for mode, deadline until) {
        if (sinks.size() != values.size()) {
            return status::invalid;
        }
        return admit(values, until, [&](log_position first) noexcept {
            for (std::size_t i = 0; i < sinks.size(); ++i) {
                log_position id{first.term, {first.index.value + i}};
                requests_.bind(requests_.at(id.index), id, until, mode,
                               sink_ref{std::ref(sinks[i])});
            }
        });
    }

    [[nodiscard]] status propose_batch(std::span<const command> values, deadline until) {
        return admit(values, until, [](log_position) noexcept {});
    }

    [[nodiscard]] rt::future<result> read_index(deadline until) {
        return control(read_request{}, requests_.read, until);
    }

    [[nodiscard]] rt::future<result> reconfigure(members target, deadline until) {
        return control(ramune::reconfigure{target}, requests_.change, until);
    }

    // Only the drained publication step excludes ordinary writes. In-flight
    // appends may complete while the sealed image waits for the barrier.
    [[nodiscard]] rt::future<result>
    checkpoint(const prepared_checkpoint<checkpoint_format_t<Machine>>& snap, deadline until) {
        if (auto s = unavailable(); s != status::ok) {
            return resolved(s);
        }
        if (!snap.matches(protocol_) || snap->data.size() > protocol_.limits().snapshot_limit) {
            return resolved(status::invalid);
        }
        if constexpr (requires { machine_.compatible(bytes{}); }) {
            if (!machine_.compatible(snap->data)) {
                return resolved(status::invalid);
            }
        }
        const auto p = inspect();
        if (p.barrier || requests_.snapshot.active() || expired(until)) {
            return resolved(status::busy);
        }
        transition guard(running_);
        rt::promise<result> promise;
        auto future = promise.get_future();
        requests_.bind(requests_.snapshot, {{p.term}, {snap->index}}, until, wait_for::applied,
                       std::move(promise));
        queued_checkpoint_ = snap.value();
        publish_when_drained();
        return future;
    }

    status receive(const message& m) {
        if (auto s = unavailable(); s != status::ok) {
            return s;
        }
        transition guard(running_);
        if (m.type == rpc::pre_vote && timer_.recent_leader(time_())) {
            return status::busy;
        }
        if (queued_checkpoint_ && (m.type == rpc::install || !m.batch.empty()) &&
            m.term <= inspect().term) {
            return status::busy;
        }
        if (!valid(m.batch)) {
            return status::invalid;
        }
        if (m.checkpoint && m.checkpoint->data.size() > protocol_.limits().snapshot_limit) {
            return status::invalid;
        }
        const auto s = drive(m);
        if (out_.reset_timeout &&
            (m.type == rpc::append || m.type == rpc::install || m.type == rpc::probe)) {
            timer_.contact(time_());
        }
        return s;
    }

    status campaign() {
        if (auto s = unavailable(); s != status::ok) {
            return s;
        }
        transition guard(running_);
        return drive(ramune::campaign{});
    }

    // At most one bounded application span and budget device callbacks.
    bool poll(std::size_t budget = 16) {
        if (running_) {
            return false;
        }
        transition guard(running_);
        bool work = false;
        try {
            const auto now = time_();
            if (!closing_ && !failed_) {
                const bool abort = requests_.expire(now, counters_);
                if (queued_checkpoint_ && !requests_.snapshot.active()) {
                    queued_checkpoint_.reset();
                }
                if (abort) {
                    drive(abort_read{protocol_.read_round()});
                }
            }
            for (std::size_t i = 0; i < budget; ++i) {
                auto event = store_.poll();
                if (!event) {
                    break;
                }
                work = true;
                if (!closing_ && !failed_) {
                    drive(*event);
                }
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
                if (failed_) {
                    return true;
                }
                work = true;
            }
            if (const auto next = protocol_.pending_application(); next.first) {
                apply_pending(next);
                work = true;
            }
            if (failed_) {
                return true;
            }
            using enum election_timer::action;
            switch (timer_.poll(now, inspect().state, protocol_.pre_electing())) {
            case heartbeat:
                drive(pulse{});
                return true;
            case campaign:
                drive(ramune::pre_election{});
                return true;
            case idle:
                return work;
            }
            return work;
        } catch (...) {
            fail();
            return true;
        }
    }

    [[nodiscard]] bool cancel(log_position id) {
        if (running_) {
            return false;
        }
        transition guard(running_);
        return requests_.cancel(id);
    }

    void stop() {
        if (closing_) {
            return;
        }
        transition guard(running_);
        closing_ = true;
        queued_checkpoint_.reset();
        requests_.stop();
    }

    [[nodiscard]] rt::future<void> close() {
        if (closed_) {
            throw std::logic_error("close already awaited");
        }
        stop();
        closed_.emplace();
        auto f = closed_->get_future();
        if (store_.idle()) {
            closed_->set_value();
            closed_.reset();
        }
        return f;
    }

    [[nodiscard]] bool drained() const noexcept { return closing_ && store_.idle() && !closed_; }
};
} // namespace ramune::detail

#pragma once

#include <cassert>
#include <exception>
#include <functional>
#include <utility>
#include <variant>
#include <vector>

#include <okonomiyaki/runtime/future.hpp>
#include <ramune/detail/application.hpp>

namespace ramune::detail {

namespace rt = okonomiyaki::runtime;

// The direct path stores a reference_wrapper to an lvalue sink. Its caller
// keeps the callable alive until its one invocation on the owning shard.
using sink_ref = std::move_only_function<void(const result&) noexcept>;

template <class Codec>
class pending_requests {
    using reply_type = typename Codec::reply_type;

public:
    // Lives in an apply coroutine. All entries in a batch share one wakeup.
    // Issuing and completing the request both happen on the owning shard.
    class scoped_results {
    public:
        explicit scoped_results(std::span<reply_type> output) : replies_(output) {}

        scoped_results(const scoped_results&) = delete;
        scoped_results& operator=(const scoped_results&) = delete;

        ~scoped_results() {
            if (remaining_) {
                owner_->detach(*this);
            }
        }

        [[nodiscard]] rt::future<void> completion() { return ready_.get_future(); }

    private:
        friend class pending_requests;
        pending_requests* owner_{};
        log_position first_{};
        std::span<reply_type> replies_;
        std::size_t remaining_{};
        rt::promise<void> ready_;
        std::exception_ptr error_;

        void deliver(const result& raw) {
            assert(remaining_ && raw.term == first_.term.value);
            const auto offset = raw.index - first_.index.value;
            assert(offset < replies_.size());
            try {
                replies_[offset] = Codec::decode(raw);
            } catch (...) {
                if (!error_) {
                    error_ = std::current_exception();
                }
            }
            // An early exception must not release the other entries' output.
            if (--remaining_) {
                return;
            }
            if (error_) {
                ready_.set_exception(std::move(error_));
            } else {
                ready_.set_value();
            }
        }
    };

    // Separate wrapper because a byte-oriented machine also uses result for
    // typed submissions. A slot always has exactly one destination.
    struct submitted {
        rt::promise<reply_type> promise;
    };

    class slot {
    public:
        [[nodiscard]] bool active() const noexcept {
            return !std::holds_alternative<std::monostate>(destination_);
        }

        [[nodiscard]] bool matches(log_position id) const noexcept {
            return position_ == id && active();
        }

        [[nodiscard]] log_position position() const noexcept { return position_; }

        template <class Target>
        void bind(log_position id, deadline until, wait_for mode, Target&& target) noexcept {
            assert(!active());
            position_ = id;
            expires_ = until;
            mode_ = mode;
            destination_.template emplace<std::remove_cvref_t<Target>>(
                std::forward<Target>(target));
        }

        void complete(log_position id, wait_for mode, const output& data = {}) {
            if (mode_ == mode && matches(id)) {
                finish(status::ok, data);
            }
        }

        void resolve(log_index index) {
            position_.index = index;
            finish(status::ok);
        }

        void finish(status code, const output& data = {}) {
            if (!active()) {
                return;
            }
            // Release the registration before publishing a result. A future
            // may already have been discarded or be awaited on another shard.
            auto target = std::exchange(destination_, {});
            const result raw{code, position_.term.value, position_.index.value, data};
            if (auto* local = std::get_if<scoped_results*>(&target)) {
                (*local)->deliver(raw);
            } else if (auto* independent = std::get_if<submitted>(&target)) {
                try {
                    independent->promise.set_value(Codec::decode(raw));
                } catch (...) {
                    independent->promise.set_exception(std::current_exception());
                }
            } else if (auto* direct = std::get_if<sink_ref>(&target)) {
                (*direct)(raw);
            } else {
                std::get<rt::promise<result>>(target).set_value(raw);
            }
        }

    private:
        friend class pending_requests;
        log_position position_{};
        deadline expires_{no_deadline};
        wait_for mode_{};
        std::variant<std::monostate, scoped_results*, submitted, rt::promise<result>, sink_ref>
            destination_;
    };

    explicit pending_requests(std::size_t window) : writes_(window + 1) {}

    slot read, change, snapshot;
    members requested_voters{};

    [[nodiscard]] slot& at(log_index index) noexcept {
        assert(index.value);
        return writes_[(index.value - 1) % writes_.size()];
    }

    template <class Target>
    void bind(slot& entry, log_position id, deadline until, wait_for mode,
              Target&& target) noexcept {
        entry.bind(id, until, mode, std::forward<Target>(target));
        next_ = std::min(next_, until);
    }

    void attach(log_position first, deadline until, scoped_results& scope) noexcept {
        scope.owner_ = this;
        scope.first_ = first;
        scope.remaining_ = scope.replies_.size();
        for (std::size_t i = 0; i < scope.remaining_; ++i) {
            log_position position{first.term, {first.index.value + i}};
            at(position.index).bind(position, until, wait_for::applied, &scope);
        }
        next_ = std::min(next_, until);
    }

    [[nodiscard]] bool cancel(log_position id) {
        if (!id.index.value || !at(id.index).matches(id)) {
            return false;
        }
        at(id.index).finish(status::unknown);
        return true;
    }

    // The caller aborts the core's read round when its local observer expires.
    [[nodiscard]] bool expire(deadline now, group_stats& counters) {
        if (next_ == no_deadline || now < next_) {
            return false;
        }
        next_ = no_deadline;
        auto check = [&](slot& entry) {
            if (!entry.active()) {
                return false;
            }
            if (entry.expires_ == no_deadline || entry.expires_ > now) {
                next_ = std::min(next_, entry.expires_);
                return false;
            }
            ++counters.timeouts;
            entry.finish(status::unknown);
            return true;
        };
        for (auto& entry : writes_) {
            check(entry);
        }
        check(change);
        check(snapshot);
        return check(read);
    }

    void advance(const progress& previous, const progress& current, read_barrier readable,
                 number read_round) {
        // Committing the final configuration can remove the leader on this
        // very step. Resolve the change before abandoning its other requests.
        if (change.active() && current.term == change.position().term.value &&
            current.config.voters == requested_voters && !current.config.next &&
            current.config_index <= current.commit) {
            change.resolve({current.config_index});
        }
        if (snapshot.active() && current.snapshot >= snapshot.position().index.value) {
            snapshot.finish(status::ok);
        }
        if (current.state != role::leader) {
            if (previous.state == role::leader) {
                step_down();
            }
            return;
        }
        for (number k = previous.commit + 1; k <= current.commit; ++k) {
            at({k}).complete({{current.term}, {k}}, wait_for::committed);
        }
        if (readable.round) {
            read.resolve({readable.index});
        } else if (read.active() && !read_round) {
            read.finish(status::unknown);
        }
    }

    void step_down() {
        for (auto& entry : writes_) {
            entry.finish(status::unknown);
        }
        read.finish(status::unknown);
        change.finish(status::unknown);
        next_ = snapshot.active() ? snapshot.expires_ : no_deadline;
    }

    void stop() {
        step_down();
        snapshot.finish(status::unknown);
        next_ = no_deadline;
    }

private:
    std::vector<slot> writes_;
    deadline next_{no_deadline};

    // Exceptional unwinding while registering a wait must leave no pointer
    // into a dead frame. Already completed slots may have been reused.
    void detach(scoped_results& scope) noexcept {
        for (std::size_t i = 0; i < scope.replies_.size(); ++i) {
            auto& entry = at({scope.first_.index.value + i});
            auto* local = std::get_if<scoped_results*>(&entry.destination_);
            if (local && *local == &scope) {
                entry.destination_.template emplace<std::monostate>();
            }
        }
    }
};

} // namespace ramune::detail

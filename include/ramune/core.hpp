#pragma once

#include <concepts>
#include <ramune/detail/log.hpp>
#include <ramune/detail/replication.hpp>

namespace ramune {

// A single-owner state machine. No clocks, background threads, or I/O callbacks.
// Effects borrow log slots until the next step. A driver must dispatch each
// successful write once, and report completion with the exact ticket.
class core {
public:
    explicit core(options opts, const recovery& initial = {});
    core(const core&) = delete;
    core& operator=(const core&) = delete;

    [[nodiscard]] progress inspect() const noexcept;

    [[nodiscard]] log_position last_position() const noexcept {
        return {{term_at(last_)}, {last_}};
    }

    [[nodiscard]] number match_index(node_id peer) const noexcept;

    [[nodiscard]] const options& limits() const noexcept { return opt_; }

    [[nodiscard]] const image& base() const noexcept { return base_; }

    [[nodiscard]] entries view(number first, std::size_t count) const noexcept;
    [[nodiscard]] number term_at(number index) const noexcept;
    [[nodiscard]] configuration config_at(number index, number& config_index) const;
    [[nodiscard]] bool can_campaign() const;

    [[nodiscard]] bool pre_electing() const noexcept { return pre_round_ != 0; }

    [[nodiscard]] number read_round() const noexcept { return read_.round; }

    [[nodiscard]] members pending_change() const noexcept { return target_; }

    // Reborrow the exact range awaiting executed, even if another transition
    // has since advanced commit. The view expires on the next step.
    [[nodiscard]] application pending_application() const noexcept {
        if (!dispatched_ || role_ == role::failed) {
            return {};
        }
        const auto first = applied_ + 1;
        return {first, log_.view({first}, std::size_t(dispatched_ - applied_))};
    }

    [[nodiscard]] bool writing() const noexcept { return barrier_.id.serial || durable_ < last_; }

    [[nodiscard]] bool idle() const noexcept {
        return !writing() && !dispatched_ && applied_ == commit_;
    }

    template <class Event>
    status step(const Event& ev, effects& out) {
        out.reset();
        if (role_ == role::failed) {
            return status::failed;
        }
        // Only completions and read cancellation can cross a durable barrier.
        if constexpr (!std::same_as<Event, persisted> && !std::same_as<Event, executed> &&
                      !std::same_as<Event, abort_read>) {
            if (blocked()) {
                return status::busy;
            }
        }
        const auto outcome = handle(ev, out);
        if (role_ == role::failed) {
            out.reset();
            return status::failed;
        }
        advance(out);
        return outcome;
    }

private:
    struct pending_read {
        number round{}, barrier{};
        members replies{};
    };

    options opt_;
    hard_state hard_{};
    role role_{role::follower};
    node_id leader_{};
    members votes_{}, target_{}, preliminary_{};
    number pre_round_{};
    number catchup_{};
    configuration config_{};
    number config_index_{};
    detail::log_ring log_;
    number last_{}, durable_{}, commit_{}, applied_{}, dispatched_{}, learned_{};
    image base_;
    detail::replication_window replication_;
    number serial_{};
    pending_read read_{};
    write barrier_{};
    bool hard_dirty_{};
    message after_hard_{};
    message after_install_{};
    bool resend_{};

    number start() const noexcept { return base_ ? base_->index : 0; }

    bool blocked() const noexcept { return hard_dirty_ || barrier_.id.serial; }

    bool ready() const noexcept { return commit_ && term_at(commit_) == hard_.term; }

    bool space(std::size_t size, std::size_t reserved = 0) const noexcept;
    bool valid_extension(configuration cfg, entries data, number previous_term,
                         number max_term) const noexcept;
    void refresh();
    void append(number term, kind type, configuration config, const command& payload);

    void append(const entry& value) { append(value.term, value.type, value.config, value.value); }

    message packet(node_id to, rpc type) const noexcept;
    void demote(node_id leader = 0) noexcept;
    void win(effects&);
    void hard_barrier(effects&);
    void issue(operation op, number first, std::size_t count, effects&);
    void advance(effects&);
    void advance_commit();
    void change(effects&);
    void replicate(node_id, bool heartbeat, effects&);
    void broadcast(effects&);
    void acknowledge(node_id, number seq, number through, effects&);
    void receive_append(const message&, effects&);
    void response(const message&, effects&);
    void install(const message&, effects&);
    void release_barrier(effects&);
    status handle(const message&, effects&);
    status handle(campaign, effects&);
    status handle(pre_election, effects&);
    status handle(pulse, effects&);

    status handle(pump, effects&) { return status::ok; }

    status handle(proposals, effects&);
    status handle(persisted, effects&);
    status handle(executed, effects&);
    status handle(reconfigure, effects&);
    status handle(read_request, effects&);
    status handle(checkpoint, effects&);

    status handle(abort_read ev, effects&) {
        if (ev.round == read_.round) {
            read_ = {};
        }
        return status::ok;
    }
};
} // namespace ramune

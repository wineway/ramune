#pragma once
#include <ramune/types.hpp>

namespace ramune {

// A single-owner state machine. No clocks, background threads, or I/O callbacks.
// Effects borrow log slots until the next step. A driver must dispatch each
// successful write once, and report completion with the exact ticket.
class core {
public:
    explicit core(options opts, const recovery& initial = {});
    core(const core&) = delete;
    core& operator=(const core&) = delete;
    progress inspect() const noexcept;
    number match_index(node_id peer) const noexcept;
    const options& limits() const noexcept { return opt_; }
    const image& base() const noexcept { return base_; }
    entries view(number first, std::size_t count) const noexcept;
    number term_at(number index) const noexcept;
    configuration config_at(number index, number& config_index) const;
    bool can_campaign() const;
    bool pre_electing() const noexcept { return pre_round_ != 0; }
    number read_round() const noexcept { return read_.round; }
    members pending_change() const noexcept { return target_; }
    bool writing() const noexcept { return barrier_.id.serial || durable_ < last_; }
    bool idle() const noexcept { return !writing() && !dispatched_ && applied_ == commit_; }

    template <class Event>
    status step(const Event& ev, effects& out) {
        out.reset();
        if (role_ == role::failed)
            return status::failed;
        status s;
        if constexpr (std::is_same_v<Event, persisted> || std::is_same_v<Event, executed> ||
                      std::is_same_v<Event, abort_read>) {
            s = handle(ev, out);
        } else {
            if (blocked())
                return status::busy;
            s = handle(ev, out);
        }
        if (role_ == role::failed) {
            out.reset();
            return status::failed;
        }
        advance(out);
        return s;
    }

private:
    struct flight {
        number seq{}, first{}, through{};
    };
    struct peer_state {
        number match{}, next{1}, previous_match{};
        std::size_t head{}, count{};
    };
    struct slot {
        number serial{}, length{};
        bool complete{};
        number ack{}, ack_term{};
        node_id sender{};
    };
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
    std::vector<entry> log_;
    std::vector<slot> slots_;
    number last_{}, durable_{}, commit_{}, applied_{}, dispatched_{}, learned_{};
    image base_;
    std::array<peer_state, 64> peers_{};
    std::vector<flight> requests_;
    number serial_{};
    pending_read read_{};
    write barrier_{};
    bool hard_dirty_{};
    message after_hard_{};
    message after_install_{};
    bool resend_{};

    number start() const noexcept { return base_ ? base_->index : 0; }
    std::size_t pos(number i) const noexcept { return (i - 1) % opt_.capacity; }
    const entry& at(number i) const noexcept { return log_[pos(i)]; }
    slot& meta(number i) noexcept { return slots_[pos(i)]; }
    peer_state& peer(node_id id) noexcept { return peers_[id - 1]; }
    flight& inflight(node_id id, std::size_t p) noexcept {
        return requests_[(id - 1) * opt_.pipeline + p % opt_.pipeline];
    }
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
        if (ev.round == read_.round)
            read_ = {};
        return status::ok;
    }
};
} // namespace ramune

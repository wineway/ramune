#pragma once

#include <cassert>
#include <ramune/types.hpp>

namespace ramune::detail {

// An optimistic send cursor is never evidence of a durable prefix.
// Only an ACK for an outstanding sequence and its exact endpoint advances match.
class replication_window {
    struct flight {
        number seq{}, first{}, through{};
    };

    struct peer_state {
        number match{}, next{1}, previous_match{};
        std::size_t head{}, count{};
    };

public:
    explicit replication_window(std::size_t depth) : depth_(depth), requests_(depth * 64) {}

    void begin_term(members peers, log_index last) noexcept {
        peers_.fill({});
        each(peers, [&](node_id id) { peer(id).next = last.value + 1; });
    }

    void add_learner(node_id id) noexcept { peer(id) = {}; }

    [[nodiscard]] number match(node_id id) const noexcept { return peers_[id - 1].match; }

    [[nodiscard]] number next(node_id id) const noexcept { return peers_[id - 1].next; }

    void heartbeat(node_id id) noexcept {
        auto& state = peer(id);
        if (state.count && state.previous_match == state.match) {
            state.next = inflight(id, state.head).first;
            state.head = state.count = 0;
        }
        state.previous_match = state.match;
    }

    // A compaction hint can move next to the tip. Send a correlated empty
    // append there so that a real ACK still establishes the durable match.
    [[nodiscard]] bool can_send(node_id id, log_index last) const noexcept {
        const auto& state = peers_[id - 1];
        const bool probe_tip =
            !state.count && state.next == last.value + 1 && state.match < last.value;
        return state.count < depth_ && (state.next <= last.value || probe_tip);
    }

    void sent(node_id id, number sequence, log_index through) noexcept {
        auto& state = peer(id);
        assert(state.count < depth_);
        inflight(id, state.head + state.count) = {sequence, state.next, through.value};
        ++state.count;
        state.next = through.value + 1;
    }

    // True requests another send on this turn. A rejected packet that outran
    // an earlier append invalidates only its own position and the later tail.
    template <class TermAt>
    [[nodiscard]] bool respond(const message& reply, log_index last, TermAt&& term_at) {
        auto& state = peer(reply.from);
        for (std::size_t i = 0; i < state.count; ++i) {
            const auto& request = inflight(reply.from, state.head + i);
            if (reply.seq != request.seq) {
                continue;
            }
            if (reply.type == rpc::ack) {
                if (reply.index != request.through || reply.index > last.value) {
                    return false;
                }
                state.match = std::max(state.match, reply.index);
                state.head = (state.head + i + 1) % depth_;
                state.count -= i + 1;
                return true;
            }
            if (i) {
                state.next = request.first;
                state.count = i;
                return false;
            }
            state.head = state.count = 0;
            if (reply.log_term && reply.index > request.first && reply.index <= last.value + 1 &&
                term_at(reply.index - 1) == reply.log_term) {
                state.next = reply.index;
                return true;
            }
            const auto hint = std::clamp(reply.index, number{1}, request.first);
            state.next = std::max(state.match + 1, hint);
            return state.next < request.first;
        }
        return false;
    }

    // The leader contributes only its local durable prefix. In a three-node
    // group the two followers alone can establish the median.
    [[nodiscard]] log_index quorum_index(configuration config, node_id self,
                                         log_index durable) const {
        auto threshold = [&](members voters) {
            std::array<number, 64> values;
            std::size_t count = 0;
            each(voters,
                 [&](node_id id) { values[count++] = id == self ? durable.value : match(id); });
            assert(count);
            if (count == 1) {
                return values[0];
            }
            if (count == 3) {
                const auto [low, high] = std::minmax(values[0], values[1]);
                return std::clamp(values[2], low, high);
            }
            auto middle = values.begin() + (count - 1) / 2;
            std::nth_element(values.begin(), middle, values.begin() + count);
            return *middle;
        };
        auto index = threshold(config.voters);
        if (config.next) {
            index = std::min(index, threshold(config.next));
        }
        return {index};
    }

private:
    std::size_t depth_;
    std::array<peer_state, 64> peers_{};
    std::vector<flight> requests_;

    [[nodiscard]] peer_state& peer(node_id id) noexcept { return peers_[id - 1]; }

    [[nodiscard]] flight& inflight(node_id id, std::size_t offset) noexcept {
        return requests_[(id - 1) * depth_ + offset % depth_];
    }
};

} // namespace ramune::detail

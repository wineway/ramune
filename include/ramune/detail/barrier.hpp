#pragma once

#include <cassert>
#include <ramune/types.hpp>

namespace ramune::detail {

// A new term or vote first drains older appends. Other exclusive writes
// start with an already drained log. The ticket owns at most one reply.
class write_barrier {
public:
    enum class phase : std::uint8_t { open, draining, submitted };

    [[nodiscard]] phase state() const noexcept { return state_; }

    [[nodiscard]] bool blocked() const noexcept { return state_ != phase::open; }

    [[nodiscard]] bool matches(ticket id) const noexcept {
        return state_ == phase::submitted && request_.id == id;
    }

    void hard_state_changed() noexcept {
        assert(state_ != phase::submitted);
        state_ = phase::draining;
    }

    void submit(const write& request) noexcept {
        assert(request.id.serial && state_ != phase::submitted);
        assert((request.type == operation::hard) == (state_ == phase::draining));
        request_ = request;
        request_.batch = {}; // The completion needs no borrowed log view.
        state_ = phase::submitted;
    }

    void reply(message m, effects& out) {
        if (!blocked()) {
            out.sends.push_back(std::move(m));
            return;
        }
        // No borrowed packet or log view may cross the barrier.
        assert(!reply_.to && m.to && m.batch.empty() && !m.checkpoint);
        reply_ = std::move(m);
    }

    [[nodiscard]] write release(effects& out) {
        assert(state_ == phase::submitted);
        state_ = phase::open;
        if (reply_.to) {
            out.sends.push_back(std::exchange(reply_, {}));
        }
        return std::exchange(request_, {});
    }

private:
    phase state_{phase::open};
    write request_{};
    message reply_{};
};

} // namespace ramune::detail

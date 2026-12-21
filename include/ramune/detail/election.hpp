#pragma once

#include <chrono>
#include <random>
#include <stdexcept>

#include <ramune/services.hpp>

namespace ramune::detail {

// The deterministic core only receives pulse and pre_election events. Clock
// readings, jitter and the short pre-vote suppression period belong here.
class election_timer {
    using interval = std::chrono::microseconds;

public:
    explicit election_timer(timing settings)
        : settings_(settings), random_(settings.seed ? settings.seed : std::random_device{}()) {
        constexpr auto limit = std::chrono::duration_cast<interval>(deadline::duration::max()) / 2;
        if (settings.heartbeat <= interval::zero() || settings.election <= settings.heartbeat ||
            settings.election > limit) {
            throw std::invalid_argument("invalid election timing");
        }
    }

    void reset(deadline now) noexcept {
        const auto range = static_cast<number>(settings_.election.count());
        const auto jitter = interval{random_() % range};
        election_at_ = after(now, settings_.election + jitter);
    }

    void contact(deadline now) noexcept { suppress_until_ = after(now, settings_.election); }

    [[nodiscard]] bool recent_leader(deadline now) const noexcept { return now < suppress_until_; }

    void schedule_pulse(deadline now) noexcept { pulse_at_ = after(now, settings_.heartbeat); }

    void observe(role previous, role current, bool reset_timeout, clock_source auto& clock) {
        if (reset_timeout || (previous == role::leader && current != role::leader)) {
            reset(clock());
        }
        if (previous != current && (current == role::leader || current == role::candidate)) {
            schedule_pulse(clock());
        }
    }

    enum class action { idle, heartbeat, campaign };

    [[nodiscard]] action poll(deadline now, role state, bool pre_electing) noexcept {
        if (state == role::leader ||
            ((state == role::candidate || pre_electing) && now < election_at_)) {
            if (now < pulse_at_) {
                return action::idle;
            }
            schedule_pulse(now);
            return action::heartbeat;
        }
        if (now < election_at_) {
            return action::idle;
        }
        reset(now);
        schedule_pulse(now);
        return action::campaign;
    }

private:
    timing settings_;
    std::mt19937_64 random_;
    deadline election_at_{}, pulse_at_{}, suppress_until_{deadline::min()};

    static deadline after(deadline now, interval delay) noexcept {
        return now >= no_deadline - delay ? no_deadline : now + delay;
    }
};

} // namespace ramune::detail

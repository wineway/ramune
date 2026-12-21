#pragma once

#include <functional>
#include <thread>

#include <ramune/group.hpp>

namespace ramune {

// Per-shard networking with heterogeneous state machines. Registration is
// cold. The dispatch table borrows the groups until the poller is drained.
template <pollable_transport Net>
class shard {
    struct registration {
        number id;
        std::move_only_function<bool(std::size_t) const> poll;
        std::move_only_function<void(const message&) const> deliver;
        std::move_only_function<void() const> stop;
        std::move_only_function<bool() const> drained;
    };

    Net& net_;
    std::vector<registration> groups_;
    std::thread::id owner_ = std::this_thread::get_id();
    std::size_t cursor_{}, network_budget_, group_budget_, io_budget_;
    bool closing_{}, failed_{};

    void receive(const message& m) {
        auto it = std::ranges::lower_bound(groups_, m.group, {}, &registration::id);
        if (it != groups_.end() && it->id == m.group) {
            it->deliver(m);
        }
    }

public:
    explicit shard(Net& net, std::size_t network_budget = 32, std::size_t group_budget = 16,
                   std::size_t io_budget = 16)
        : net_(net), network_budget_(network_budget), group_budget_(group_budget),
          io_budget_(io_budget) {
        if (!network_budget || !group_budget || !io_budget) {
            throw std::invalid_argument("empty poll budget");
        }
    }

    template <log_storage Store, state_machine Machine, clock_source Time>
    void add(group<Net, Store, Machine, Time>& g) {
        assert(owner_ == std::this_thread::get_id());
        const auto id = g.protocol().limits().group;
        auto it = std::ranges::lower_bound(groups_, id, {}, &registration::id);
        if (closing_ || (it != groups_.end() && it->id == id)) {
            throw std::logic_error("duplicate group or shard closing");
        }
        groups_.insert(it, registration{
                               id,
                               [&g](std::size_t budget) { return g.poll(budget); },
                               [&g](const message& packet) { g.receive(packet); },
                               [&g] { g.stop(); },
                               [&g] { return g.drained(); },
                           });
    }

    [[nodiscard]] bool failed() const noexcept { return failed_; }

    [[nodiscard]] rt::poll_result poll(rt::poll_phase phase) noexcept {
        assert(owner_ == std::this_thread::get_id());
        try {
            if (!closing_ && (phase == rt::poll_phase::draining || failed_)) {
                closing_ = true;
                for (const auto& r : groups_) {
                    r.stop();
                }
                net_.stop();
            }
            bool work =
                (!closing_ || !net_.idle()) && net_.poll(network_budget_, [&](const message& m) {
                    if (!closing_) {
                        receive(m);
                    }
                });
            const auto count = std::min(group_budget_, groups_.size());
            for (std::size_t i = 0; i < count; ++i) {
                const auto& r = groups_[cursor_];
                work |= r.poll(io_budget_);
                if (++cursor_ == groups_.size()) {
                    cursor_ = 0;
                }
            }
            if (closing_ && net_.idle() &&
                std::ranges::all_of(groups_, [](const auto& r) { return r.drained(); })) {
                return phase == rt::poll_phase::draining ? rt::poll_result::drained
                                                         : rt::poll_result::idle;
            }
            return work ? rt::poll_result::busy : rt::poll_result::idle;
        } catch (...) {
            failed_ = true;
            return rt::poll_result::busy;
        }
    }
};

// Install a single owner object for the complete lifetime of a shard.
template <class Owner>
rt::poller make_poller(std::unique_ptr<Owner> owner) {
    return [owner = std::move(owner)](rt::poll_phase phase) noexcept {
        return owner->poll(phase);
    };
}
} // namespace ramune

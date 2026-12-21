#pragma once
#include <ramune/group.hpp>
#include <thread>

namespace ramune {

// Per-shard networking with heterogeneous state machines. Registration is
// cold. The dispatch table borrows the groups until the poller is drained.
template <Transport Net>
class shard {
    struct registration {
        number id;
        void* instance;
        bool (*poll)(void*, std::size_t);
        void (*deliver)(void*, const message&);
        void (*stop)(void*);
        bool (*drained)(void*);
    };
    Net& net_;
    std::vector<registration> groups_;
    std::thread::id owner_ = std::this_thread::get_id();
    std::size_t cursor_{}, network_budget_, group_budget_, io_budget_;
    bool closing_{}, failed_{};
    void receive(const message& m) {
        auto it = std::ranges::lower_bound(groups_, m.group, {}, &registration::id);
        if (it != groups_.end() && it->id == m.group)
            it->deliver(it->instance, m);
    }

public:
    explicit shard(Net& net, std::size_t network_budget = 32, std::size_t group_budget = 16,
                   std::size_t io_budget = 16)
        : net_(net), network_budget_(network_budget), group_budget_(group_budget),
          io_budget_(io_budget) {
        if (!network_budget || !group_budget || !io_budget)
            throw std::invalid_argument("empty poll budget");
    }
    template <class G>
    void add(G& g) {
        assert(owner_ == std::this_thread::get_id());
        const auto id = g.protocol().limits().group;
        auto it = std::ranges::lower_bound(groups_, id, {}, &registration::id);
        if (closing_ || (it != groups_.end() && it->id == id))
            throw std::logic_error("duplicate group or shard closing");
        groups_.insert(
            it,
            registration{id, &g, [](void* p, std::size_t n) { return static_cast<G*>(p)->poll(n); },
                         [](void* p, const message& m) { static_cast<G*>(p)->receive(m); },
                         [](void* p) { static_cast<G*>(p)->stop(); },
                         [](void* p) { return static_cast<G*>(p)->drained(); }});
    }
    bool failed() const noexcept { return failed_; }
    rt::poll_result poll(rt::poll_phase phase) noexcept {
        assert(owner_ == std::this_thread::get_id());
        try {
            if (!closing_ && (phase == rt::poll_phase::draining || failed_)) {
                closing_ = true;
                for (const auto& r : groups_)
                    r.stop(r.instance);
                net_.stop();
            }
            bool work =
                (!closing_ || !net_.idle()) && net_.poll(network_budget_, [&](const message& m) {
                    if (!closing_)
                        receive(m);
                });
            const auto count = std::min(group_budget_, groups_.size());
            for (std::size_t i = 0; i < count; ++i) {
                const auto& r = groups_[cursor_];
                work |= r.poll(r.instance, io_budget_);
                if (++cursor_ == groups_.size())
                    cursor_ = 0;
            }
            if (closing_ && net_.idle() &&
                std::ranges::all_of(groups_, [](const auto& r) { return r.drained(r.instance); })) {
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

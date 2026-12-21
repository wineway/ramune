#pragma once
#include <atomic>
#include <ramune/types.hpp>

namespace ramune {
namespace detail {
// One writer and one reader per lane. The consumer returns the slot only
// after the receiving Raft step has consumed the borrowed entry span.
class memory_lane {
    std::vector<message> frames_;
    std::vector<entry> payload_;
    std::size_t batch_{};
    alignas(64) std::atomic<number> head_{};
    alignas(64) std::atomic<number> tail_{};

public:
    void init(const options& cfg) {
        batch_ = cfg.batch;
        frames_.resize(2 * cfg.pipeline + 64);
        payload_.resize(batch_ * frames_.size());
    }

    bool push(const message& m) {
        if (m.batch.size() > batch_) {
            return false;
        }
        auto t = tail_.load(std::memory_order_relaxed);
        if (t - head_.load(std::memory_order_acquire) >= frames_.size()) {
            return false;
        }
        auto i = t % frames_.size();
        auto& e = frames_[i];
        e = m;
        auto first = payload_.data() + i * batch_;
        for (std::size_t j = 0; j < m.batch.size(); ++j) {
            first[j].assign(m.batch[j]);
        }
        e.batch = {first, m.batch.size()};
        tail_.store(t + 1, std::memory_order_release);
        return true;
    }

    bool pop(auto& consume) {
        auto h = head_.load(std::memory_order_relaxed);
        if (h == tail_.load(std::memory_order_acquire)) {
            return false;
        }
        auto& m = frames_[h % frames_.size()];
        consume(m);
        m.checkpoint.reset();
        head_.store(h + 1, std::memory_order_release);
        return true;
    }
};

} // namespace detail

// In-process transport for testing. Construct the bus before starting
// workers and use exactly one endpoint for each ID from 1 through N.
template <std::size_t N>
class loopback_bus {
    static_assert(N > 1 && N <= 64);
    template <std::size_t>
    friend class loopback_transport;
    detail::memory_lane lanes_[N][N];

public:
    explicit loopback_bus(const options& limits) {
        if (!limits.batch || limits.batch > UINT32_MAX || !limits.pipeline ||
            limits.pipeline > 1024) {
            throw std::invalid_argument("invalid loopback limits");
        }
        for (std::size_t i = 0; i < N; ++i) {
            for (std::size_t j = 0; j < N; ++j) {
                if (i != j) {
                    lanes_[i][j].init(limits);
                }
            }
        }
    }
};

template <std::size_t N>
class loopback_transport {
    loopback_bus<N>& bus_;
    node_id self_;
    std::size_t cursor_{};
    bool stopped_{};

public:
    loopback_transport(loopback_bus<N>& shared, node_id self) : bus_(shared), self_(self) {
        if (!self || self > N) {
            throw std::invalid_argument("invalid loopback id");
        }
    }

    loopback_transport(const loopback_transport&) = delete;
    loopback_transport& operator=(const loopback_transport&) = delete;

    bool send(const message& m) {
        return !stopped_ && m.from == self_ && m.to && m.to <= N && m.to != self_ &&
               bus_.lanes_[self_ - 1][m.to - 1].push(m);
    }

    bool poll(std::size_t budget, auto&& receive) {
        if (stopped_) {
            return false;
        }
        bool work = false;
        std::size_t idle_lanes = 0;
        while (budget && idle_lanes < N - 1) {
            auto n = (self_ + cursor_) % N;
            cursor_ = (cursor_ + 1) % (N - 1);
            if (bus_.lanes_[n][self_ - 1].pop(receive)) {
                work = true;
                idle_lanes = 0;
                --budget;
            } else {
                ++idle_lanes;
            }
        }
        return work;
    }

    void stop() noexcept { stopped_ = true; }

    bool idle() const noexcept { return true; }
};
} // namespace ramune

#pragma once
#include "workload.hpp"
#include <ramune/transport/loopback.hpp>
#ifdef RAMUNE_BENCH_FABRIC
#include <ramune/transport/fabric.hpp>
#endif

namespace benchmark {
struct bus {
    std::optional<loopback_bus<3>> memory;
    std::vector<std::byte> address[3];
    explicit bus(const settings& cfg) {
        if (cfg.transport == "memory")
            memory.emplace(cfg.group);
    }
};

class network {
    [[maybe_unused]] bus& bus_;
    [[maybe_unused]] node_id self_;
    std::optional<loopback_transport<3>> memory_;
#ifdef RAMUNE_BENCH_FABRIC
    std::unique_ptr<fabric_transport> transport_;
#endif
public:
    network(bus& shared, node_id id, const settings& cfg) : bus_(shared), self_(id) {
        if (cfg.transport == "memory") {
            memory_.emplace(*shared.memory, id);
            return;
        }
#ifdef RAMUNE_BENCH_FABRIC
        transport_ = std::make_unique<fabric_transport>(cfg.fabric(id));
        auto address = transport_->address();
        shared.address[id - 1].assign(address.begin(), address.end());
#else
        throw std::invalid_argument("configure RAMUNE_FABRIC for this transport");
#endif
    }
    void capture([[maybe_unused]] load& driver, [[maybe_unused]] bool start) const {
#ifdef RAMUNE_BENCH_FABRIC
        if (transport_)
            driver.transport_stats(*transport_, start);
#endif
    }
    void connect() {
#ifdef RAMUNE_BENCH_FABRIC
        if (transport_)
            for (node_id n = 1; n <= 3; ++n)
                if (n != self_)
                    transport_->connect(n, bus_.address[n - 1]);
#endif
    }
    bool send(const message& m) {
#ifdef RAMUNE_BENCH_FABRIC
        if (transport_)
            return transport_->send(m);
#endif
        return memory_->send(m);
    }
    void stop() {
        if (memory_)
            memory_->stop();
#ifdef RAMUNE_BENCH_FABRIC
        if (transport_)
            transport_->stop();
#endif
    }
    bool idle() const {
#ifdef RAMUNE_BENCH_FABRIC
        if (transport_)
            return transport_->idle();
#endif
        return true;
    }
    bool poll(std::size_t budget, auto receive) {
#ifdef RAMUNE_BENCH_FABRIC
        if (transport_)
            return transport_->poll(budget, receive);
#endif
        return memory_->poll(budget, receive);
    }
};

class delayed_memory {
    memory_storage wal_;
    number delay_, pushed_{}, head_{};
    std::vector<number> due_;

public:
    delayed_memory(const options& o, const settings& cfg, image snap)
        : wal_(o, {{1, 0}, std::move(snap), {}}),
          delay_(1000 *
                 (o.self == 1 ? cfg.leader_delay_us : (o.self == 3 ? cfg.follower_delay_us : 0))),
          due_(o.window + 1) {}
    const recovery& opened() const { return wal_.opened(); }
    bool idle() const { return wal_.idle(); }
    bool submit(const ramune::write& w) {
        if (!wal_.submit(w))
            return false;
        if (delay_)
            due_[pushed_++ % due_.size()] = now() + delay_;
        return true;
    }
    std::optional<persisted> poll() {
        if (delay_ && (head_ == pushed_ || now() < due_[head_ % due_.size()]))
            return {};
        auto v = wal_.poll();
        if (v && delay_)
            ++head_;
        return v;
    }
};
} // namespace benchmark

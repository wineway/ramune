#pragma once
#include <ramune/types.hpp>
#include <string>

namespace ramune {
struct fabric_options {
    node_id self{};
    std::string provider = "efa";
    std::string fabric; // Optional filter, e.g. "efa-direct".
    std::string domain;
    std::string source;
    std::string service;
    std::size_t depth = 128;
    std::size_t packet_size = 8192;
    std::size_t batch = 16;
    std::size_t snapshot_limit = 128u << 20;
    std::size_t snapshot_streams = 2;
    std::size_t fragments_per_poll = 2;
    bool inject = true;
};

struct fabric_stats {
    number posted{}, completed{}, received{}, backpressure{}, errors{}, malformed{}, fragments{},
        injected{};
};

// One endpoint per owning shard. Address exchange and fencing node identities
// belong to the caller. All peers must use compatible frame limits.
class fabric_transport {
    struct impl;
    std::unique_ptr<impl> p_;
    bool progress(std::size_t, void*, void (*)(void*, const message&));

public:
    explicit fabric_transport(fabric_options);
    ~fabric_transport();
    bytes address() const noexcept;
    std::string_view provider() const noexcept;
    std::string_view fabric() const noexcept;
    std::string_view domain() const noexcept;
    std::size_t packet_size() const noexcept;
    std::size_t inject_size() const noexcept;
    bool registered_memory() const noexcept;
    fabric_stats stats() const noexcept;
    void connect(node_id, bytes);
    bool send(const message&);

    template <class F>
    bool poll(std::size_t budget, F&& receive) {
        return progress(
            budget, const_cast<void*>(static_cast<const void*>(&receive)),
            [](void* p, const message& m) { (*static_cast<std::remove_reference_t<F>*>(p))(m); });
    }

    void stop() noexcept;
    bool idle() const noexcept;
};
} // namespace ramune

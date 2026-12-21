// Count all C++ allocations, including over-aligned pool allocations, while
// exercising the direct completion path. Setup and teardown are excluded.
#include "support/check.hpp"
#include <cstdlib>
#include <iostream>
#include <new>
#include <ramune/adapters/mazesoba.hpp>
#include <ramune/group.hpp>
#include <ramune/transport/loopback.hpp>

namespace {
thread_local bool measuring;
thread_local std::size_t allocations;
[[gnu::noinline]] void* allocate(std::size_t n, std::size_t alignment) {
    if (measuring)
        ++allocations;
    void* p = nullptr;
    if (posix_memalign(&p, std::max(alignment, sizeof(void*)), std::max<std::size_t>(1, n)))
        throw std::bad_alloc();
    return p;
}
[[gnu::noinline]] void release(void* p) noexcept {
    std::free(p);
}
} // namespace
void* operator new(std::size_t n) {
    return allocate(n, alignof(std::max_align_t));
}
void* operator new[](std::size_t n) {
    return ::operator new(n);
}
void* operator new(std::size_t n, std::align_val_t a) {
    return allocate(n, std::size_t(a));
}
void* operator new[](std::size_t n, std::align_val_t a) {
    return ::operator new(n, a);
}
void operator delete(void* p) noexcept {
    release(p);
}
void operator delete[](void* p) noexcept {
    release(p);
}
void operator delete(void* p, std::size_t) noexcept {
    release(p);
}
void operator delete[](void* p, std::size_t) noexcept {
    release(p);
}
void operator delete(void* p, std::align_val_t) noexcept {
    release(p);
}
void operator delete[](void* p, std::align_val_t) noexcept {
    release(p);
}
void operator delete(void* p, std::size_t, std::align_val_t) noexcept {
    release(p);
}
void operator delete[](void* p, std::size_t, std::align_val_t) noexcept {
    release(p);
}

namespace {
using namespace ramune;
using bus = loopback_bus<3>;
using network = loopback_transport<3>;
using book = mazesoba::order_book<2, 3>;
using engine = book_machine<book>;
struct tick {
    number* time;
    deadline operator()() const noexcept { return deadline{std::chrono::microseconds{*time}}; }
};
struct site {
    options opts;
    network net;
    memory_storage disk;
    engine app;
    group<network, memory_storage, engine, tick> instance;
    static options local(options o, node_id id) {
        o.self = id;
        return o;
    }
    site(bus& b, options cfg, node_id id, number& clock)
        : opts(local(cfg, id)), net(b, id), disk(opts), app({.max_orders = 128}),
          instance(opts, net, disk, app, tick{&clock},
                   timing{std::chrono::microseconds{4}, std::chrono::microseconds{500}, id}) {}
};
} // namespace
int main() {
    options cfg{.capacity = 5000, .window = 256};
    bus b(cfg);
    number clock = 0;
    site first(b, cfg, 1, clock), second(b, cfg, 2, clock), third(b, cfg, 3, clock);
    auto pump_all = [&] {
        ++clock;
        for (auto* replica : {&first, &second, &third}) {
            replica->net.poll(32, [&](const message& m) { replica->instance.receive(m); });
            replica->instance.poll();
        }
    };
    CHECK(first.instance.campaign() == status::ok);
    for (int i = 0; i < 30; ++i)
        pump_all();
    CHECK(first.instance.inspect().applied == 1);
    struct counter {
        number count{};
        void operator()(const result& r) noexcept {
            if (r.code == status::ok && r.value.size)
                ++count;
        }
    };
    std::array<command, 9> batch;
    std::array<counter, 9> sinks{};
    for (unsigned i = 0; i < batch.size(); ++i) {
        batch[i] =
            engine::encode(book::limit_order{{i + 1},
                                             i == 8 ? mazesoba::side::buy : mazesoba::side::sell,
                                             {1000 + std::min(i, 7u)},
                                             {i == 8 ? 8u : 1u}});
    }
    measuring = true;
    for (int i = 0; i < 512; ++i) {
        CHECK(first.instance.propose_batch(batch, std::span{sinks}) == status::ok);
        pump_all();
    }
    for (int i = 0; i < 30; ++i)
        pump_all();
    measuring = false;
    number count = 0;
    for (const auto& sink : sinks) {
        CHECK(sink.count == 512);
        count += sink.count;
    }
    for (auto* replica : {&first, &second, &third}) {
        CHECK(replica->instance.inspect().applied == count + 1);
        CHECK(replica->app.save() == first.app.save());
        replica->instance.stop();
    }
    std::cout << count << " mazesoba applications, " << allocations << " allocations\n";
    CHECK(allocations == 0);
}

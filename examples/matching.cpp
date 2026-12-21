// Three okonomiyaki shards, one replica per shard. Transport and storage
// are both volatile. Run the same application on a durable journal in a
// deployment where acknowledged commands must survive a restart.
#include <iostream>
#include <ramune/loopback.hpp>
#include <ramune/mazesoba.hpp>
#include <ramune/shard.hpp>

namespace {
using namespace ramune;
using book = mazesoba::order_book<2, 3>;
using machine = book_machine<book>;
using link_type = loopback_transport<3>;

struct replica {
    link_type net;
    memory_storage disk;
    machine app;
    group<link_type, memory_storage, machine> raft;
    shard<link_type> owner;

    replica(options o, loopback_bus<3>& bus)
        : net(bus, o.self), disk(o), app({.max_orders = 1024}), raft(o, net, disk, app),
          owner(net) {
        owner.add(raft);
    }
    rt::poll_result poll(rt::poll_phase phase) noexcept { return owner.poll(phase); }

    rt::task<number> match() {
        const number deadline = monotonic_clock{}() + 3'000'000;
        if (raft.campaign() != status::ok)
            throw std::runtime_error("election failed");
        while (!raft.inspect().applied) {
            if (monotonic_clock{}() >= deadline)
                throw std::runtime_error("no committed leader entry");
            co_await rt::this_shard::yield();
        }
        using enum mazesoba::side;
        auto offer = machine::encode(book::limit_order{{1}, sell, {1234}, {1000}});
        auto bid = machine::encode(book::limit_order{{2}, buy, {1234}, {600}});
        auto a = co_await raft.propose(offer, wait_for::applied, deadline);
        auto b = co_await raft.propose(bid, wait_for::applied, deadline);
        if (a.code != status::ok || b.code != status::ok ||
            machine::decode_result(a.value).remaining.value != 1000 ||
            machine::decode_result(b.value).filled.value != 600)
            throw std::runtime_error("unexpected application result");
        auto barrier = co_await raft.read_index(deadline);
        if (barrier.code != status::ok || barrier.index < b.index)
            throw std::runtime_error("read confirmation failed");
        number remaining = 0;
        app.book().visit_orders([&](const auto& order) { remaining += order.amount.value; });
        if (remaining != 400)
            throw std::runtime_error("book mismatch");
        std::cout << "matched 600, remaining " << remaining << ", ReadIndex " << barrier.index
                  << '\n';
        co_return barrier.index;
    }
    rt::task<std::vector<std::byte>> state_after(number index) {
        const auto deadline = monotonic_clock{}() + 3'000'000;
        while (raft.inspect().applied < index) {
            if (monotonic_clock{}() >= deadline)
                throw std::runtime_error("replica did not catch up");
            co_await rt::this_shard::yield();
        }
        co_return app.save();
    }
};
} // namespace

int main() try {
    options opts{.capacity = 256, .window = 64};
    loopback_bus<3> bus(opts);
    std::array<replica*, 3> replicas{};
    rt::scheduler_options config;
    config.make_pollers = [&](std::size_t i) {
        auto local = opts;
        local.self = static_cast<node_id>(i + 1);
        auto r = std::make_unique<replica>(local, bus);
        replicas[i] = r.get();
        std::vector<rt::poller> pollers;
        pollers.push_back(make_poller(std::move(r)));
        return pollers;
    };
    rt::scheduler runtime(3, config);
    auto index = runtime.submit(0, replicas[0]->match()).get();
    auto first = runtime.submit(0, replicas[0]->state_after(index)).get();
    for (std::size_t i = 1; i < replicas.size(); ++i)
        if (runtime.submit(i, replicas[i]->state_after(index)).get() != first)
            throw std::runtime_error("replicas disagree");
    runtime.shutdown();
    std::cout << "three matching order books\n";
    return 0;
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}

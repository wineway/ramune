// Three okonomiyaki shards, one replica per shard. Both backends are volatile.
#include <array>
#include <chrono>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <vector>

#include <ramune/adapters/mazesoba.hpp>
#include <ramune/shard.hpp>
#include <ramune/storage/memory.hpp>
#include <ramune/transport/loopback.hpp>

namespace {
namespace rt = okonomiyaki::runtime;
using namespace std::chrono_literals;
using book = mazesoba::order_book<2, 3>;
using machine = ramune::book_machine<book>;
using transport = ramune::loopback_transport<3>;
using clock_type = std::chrono::steady_clock;

struct replica {
    transport net;
    ramune::memory_storage disk;
    machine app;
    ramune::group<transport, ramune::memory_storage, machine> orders;
    ramune::shard<transport> owner;

    replica(ramune::options options, ramune::loopback_bus<3>& bus)
        : net(bus, options.self), disk(options), app({.max_orders = 1024}),
          orders(options, net, disk, app), owner(net) {
        owner.add(orders);
    }

    rt::poll_result poll(rt::poll_phase phase) noexcept { return owner.poll(phase); }

    rt::task<ramune::log_index> match() {
        const auto until = clock_type::now() + 3s;
        if (orders.campaign() != ramune::status::ok) {
            throw std::runtime_error("election failed");
        }
        while (!orders.inspect().applied) {
            if (clock_type::now() >= until) {
                throw std::runtime_error("no committed leader entry");
            }
            co_await rt::this_shard::yield();
        }

        using enum mazesoba::side;
        const book::limit_order offer{{1}, sell, {1234}, {1000}};
        const book::limit_order bid{{2}, buy, {1234}, {600}};
        const auto first = co_await orders.apply(offer, until);
        if (!first.result || first.result->code != mazesoba::status::accepted ||
            first.result->remaining.value != 1000) {
            throw std::runtime_error("offer failed");
        }

        const auto second = co_await orders.apply(bid, until);
        if (!second.result || second.result->code != mazesoba::status::accepted ||
            second.result->filled.value != 600) {
            throw std::runtime_error("bid failed");
        }

        const auto barrier = co_await orders.read_index(until);
        if (barrier.code != ramune::status::ok ||
            barrier.position().index < second.position.index) {
            throw std::runtime_error("read confirmation failed");
        }
        const auto resting = app.book().find(offer.id);
        if (!resting || resting->amount.value != 400) {
            throw std::runtime_error("book mismatch");
        }
        std::cout << "matched " << second.result->filled.value << ", remaining "
                  << resting->amount.value << ", ReadIndex " << barrier.index << '\n';
        co_return barrier.position().index;
    }

    rt::task<std::vector<std::byte>> state_after(ramune::log_index index) {
        const auto until = clock_type::now() + 3s;
        while (orders.inspect().applied < index.value) {
            if (clock_type::now() >= until) {
                throw std::runtime_error("replica did not catch up");
            }
            co_await rt::this_shard::yield();
        }
        co_return app.save();
    }
};
} // namespace

int main() try {
    ramune::options options{.capacity = 256, .window = 64};
    ramune::loopback_bus<3> bus(options);
    std::array<replica*, 3> replicas{};
    rt::scheduler_options config;
    config.make_pollers = [&](std::size_t i) {
        auto local = options;
        local.self = static_cast<ramune::node_id>(i + 1);
        auto member = std::make_unique<replica>(local, bus);
        replicas[i] = member.get();
        std::vector<rt::poller> pollers;
        pollers.push_back(ramune::make_poller(std::move(member)));
        return pollers;
    };
    rt::scheduler runtime(3, config);
    const auto index = runtime.submit(0, [leader = replicas[0]] { return leader->match(); }).get();
    auto snapshot = [&](std::size_t i) {
        return runtime
            .submit(i, [member = replicas[i], index] { return member->state_after(index); })
            .get();
    };
    const auto first = snapshot(0);
    for (std::size_t i = 1; i < replicas.size(); ++i) {
        if (snapshot(i) != first) {
            throw std::runtime_error("replicas disagree");
        }
    }
    runtime.shutdown();
    std::cout << "three matching order books\n";
    return 0;
} catch (const std::exception& error) {

    std::cerr << error.what() << '\n';
    return 1;
}

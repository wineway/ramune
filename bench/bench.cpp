#include "loopback.hpp"
#include <mutex>
#include <ramune/shard.hpp>

namespace benchmark {
struct shared_state {
    const settings& cfg;
    image base;
    bus channels;
    load generator;
    std::atomic<bool> go{}, failed{};
    std::atomic<unsigned> connected{}, completed{};
    std::atomic<number> target{};
    std::mutex mutex;
    std::exception_ptr failure;
    std::array<std::vector<std::byte>, 3> output_data;
    number drops{}, remote{}, max_lag{};
    explicit shared_state(const settings& c)
        : cfg(c), base(c.initial()), channels(c), generator(c) {}
    void error() {
        std::lock_guard lock(mutex);
        if (!failure)
            failure = std::current_exception();
        failed.store(true);
    }
};

template <typename App>
App make_app(const settings& cfg) {
    if constexpr (std::is_same_v<App, null_machine>)
        return {};
    else
        return App(cfg.book_config());
}

template <typename App>
struct replica {
    shared_state& state;
    node_id id;
    network net;
    delayed_memory memory;
    App app;
    group<network, delayed_memory, App> g;
    shard<network> loop;
    bool online{}, elected{}, done{};
    group_stats baseline{};
    replica(shared_state& shared, options o)
        : state(shared), id(o.self), net(shared.channels, id, shared.cfg),
          memory(o, shared.cfg, shared.base), app(make_app<App>(shared.cfg)),
          g(o, net, memory, app, {},
            timing{std::chrono::microseconds{shared.cfg.heartbeat_us}, std::chrono::seconds{30},
                   id}),
          loop(net, shared.cfg.network_budget, 1, shared.cfg.disk_budget) {
        loop.add(g);
    }
    void tick() {
        if (!online) {
            if (!state.go.load())
                return;
            net.connect();
            online = true;
            state.connected.fetch_add(1);
        }
        auto p = g.inspect();
        if (p.state == role::failed || loop.failed())
            throw std::runtime_error("failed replica");
        if (id == 1) {
            if (!elected) {
                if (state.connected.load() != 3)
                    return;
                if (g.campaign() != status::ok)
                    throw std::runtime_error("campaign failed");
                elected = true;
                return;
            }
            auto& driver = state.generator;
            if (!driver.begin) {
                if (p.state != role::leader || p.applied < 2 || p.durable < 2)
                    return;
                driver.start(true, p.last);
            }
            if (!driver.finished) {
                bool warm = driver.warming;
                driver.poll(g);
                if (warm && !driver.warming) {
                    baseline = g.stats();
                    net.capture(driver, true);
                }
                if (!driver.warming && p.commit > p.durable)
                    state.max_lag = std::max(state.max_lag, p.commit - p.durable);
                if (driver.finished) {
                    net.capture(driver, false);
                    if (p.last != driver.start_index + driver.completed)
                        throw std::runtime_error("inconsistent command count");
                    state.drops = g.stats().dropped - baseline.dropped;
                    state.remote = g.stats().applied_before_local - baseline.applied_before_local;
                    state.target.store(p.last);
                }
            }
        }
        const auto target = state.target.load();
        if (!done && target && p.applied >= target && p.durable >= target) {
            state.output_data[id - 1] = app.save();
            done = true;
            state.completed.fetch_add(1);
        }
    }
    rt::poll_result poll(rt::poll_phase phase) noexcept {
        if (id == 1 && phase == rt::poll_phase::draining)
            state.generator.stopping = true;
        auto result = loop.poll(phase);
        if (phase != rt::poll_phase::draining && !state.failed.load() && !done) {
            try {
                tick();
            } catch (...) {
                state.error();
            }
        }
        return result;
    }
};

template <class App>
void run(const settings& cfg) {
    shared_state state(cfg);
    replica<App>* leader{};
    rt::scheduler_options runopts;
    runopts.cpus = cfg.cpus;
    runopts.make_pollers = [&](std::size_t i) {
        options o = cfg.group;
        o.self = static_cast<node_id>(i + 1);
        std::vector<rt::poller> pollers;
        auto member = std::make_unique<replica<App>>(state, o);
        if (i == 0)
            leader = member.get();
        pollers.push_back(make_poller(std::move(member)));
        return pollers;
    };
    rt::scheduler scheduler(3, runopts);
    std::optional<rt::future<void>> caller;
    if (!state.generator.direct)
        caller.emplace(
            scheduler.submit(0, [leader] { return leader->state.generator.requests(leader->g); }));
    state.go.store(true);
    auto timeout = now() + 60'000'000'000ull +
                   (cfg.rate ? (cfg.samples + cfg.warmup) * 1'000'000'000 / cfg.rate : 0);
    while (state.completed.load() != 3 && !state.failed.load() && now() < timeout) {
        if (caller && caller->is_ready()) {
            caller->get();
            caller.reset();
        }
        std::this_thread::sleep_for(std::chrono::milliseconds(1));
    }
    scheduler.shutdown();
    if (state.failure)
        std::rethrow_exception(state.failure);
    if (caller)
        caller->get();
    if (state.completed.load() != 3)
        throw std::runtime_error("timed out waiting for convergence");
    if (state.output_data[0] != state.output_data[1] ||
        state.output_data[1] != state.output_data[2])
        throw std::runtime_error("state machine mismatch");
    state.generator.report(state.drops, state.remote, state.max_lag);
}
} // namespace benchmark

int main(int argc, char** argv) try {
    benchmark::settings cfg(argc, argv);
    if (cfg.workload == "null")
        benchmark::run<ramune::null_machine>(cfg);
    else
        benchmark::run<benchmark::engine>(cfg);
    return 0;
} catch (const std::exception& e) {
    std::cerr << "benchmark failed: " << e.what() << '\n';
    return 1;
}

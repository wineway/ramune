// Explicitly selected test namespace extents only. Address exchange is an
// out-of-band control channel. No PCI discovery, binding or formatting.
#include "../examples/hex.hpp"
#include "workload.hpp"
#include <atomic>
#include <ramune/codec.hpp>
#include <ramune/shard.hpp>
#include <ramune/storage/journal.hpp>
#include <ramune/storage/nvme.hpp>
#include <ramune/transport/fabric.hpp>
#include <sched.h>
#include <spdk/env.h>
#include <spdk/nvme.h>

namespace benchmark {
struct attach {
    unsigned cpu;
    spdk_nvme_ctrlr* ctrl{};
    spdk_nvme_ns* ns{};
    number first{}, count{};
    bool pcie = false;
    attach(const char* transport, number nsid, number lba, number length)
        : cpu(static_cast<unsigned>(sched_getcpu())), first(lba), count(length) {
        if (!nsid || nsid > UINT32_MAX || !length)
            throw std::invalid_argument("invalid extent");
        spdk_nvme_transport_id id{};
        if (spdk_nvme_transport_id_parse(&id, transport) != 0)
            throw std::invalid_argument("invalid SPDK transport ID");
        pcie = id.trtype == SPDK_NVME_TRANSPORT_PCIE;
        spdk_env_opts env{};
        env.opts_size = sizeof(env);
        spdk_env_opts_init(&env);
        env.name = "ramune_io";
        auto mapping = "0@" + std::to_string(cpu);
        env.core_mask = nullptr;
        env.lcore_map = mapping.c_str();
        spdk_pci_addr address{};
        if (pcie) {
            if (spdk_pci_addr_parse(&address, id.traddr) != 0)
                throw std::invalid_argument("specify one PCI address");
            env.num_pci_addr = 1;
            env.pci_allowed = &address;
        } else {
            if (id.trtype != SPDK_NVME_TRANSPORT_TCP || std::string_view(id.traddr) != "127.0.0.1")
                throw std::invalid_argument("expected PCIe or loopback NVMe/TCP");
            env.no_pci = true;
            env.no_huge = true;
            env.mem_size = 128;
        }
        if (spdk_env_init(&env) != 0)
            throw std::runtime_error("SPDK environment initialization");
        ctrl = spdk_nvme_connect(&id, nullptr, 0);
        if (!ctrl) {
            spdk_env_fini();
            throw std::runtime_error("NVMe connect");
        }
        ns = spdk_nvme_ctrlr_get_ns(ctrl, static_cast<std::uint32_t>(nsid));
        if (!ns) {
            spdk_nvme_detach(ctrl);
            spdk_env_fini();
            throw std::runtime_error("missing NVMe namespace");
        }
    }
    ~attach() {
        spdk_nvme_detach(ctrl);
        spdk_env_fini();
    }
};
struct control {
    std::atomic<bool> complete{}, failed{};
    std::exception_ptr error;
};
template <class App>
App make_machine(const settings& cfg) {
    if constexpr (std::is_same_v<App, null_machine>)
        return {};
    else
        return App(cfg.book_config());
}

template <class App>
struct replica {
    const settings& cfg;
    attach& device;
    bool verify;
    control& signals;
    fabric_transport network;
    nvme_device nvme;
    journal<nvme_device> disk;
    App app;
    group<fabric_transport, journal<nvme_device>, App> g;
    shard<fabric_transport> loop;
    std::unique_ptr<load> driver;
    bool started{}, done{}, measuring{};
    number max_lag{}, expected{};
    deadline next_admin{};
    group_stats baseline{};
    replica(const settings& conf, attach& dev, bool recovering, control& shared)
        : cfg(conf), device(dev), verify(recovering), signals(shared),
          network(cfg.fabric(cfg.group.self)), nvme(dev.ns, dev.first, dev.count, cfg.nvme_depth),
          disk(nvme, cfg.group, verify ? open_mode::recover : open_mode::create),
          app(make_machine<App>(cfg)), g(cfg.group, network, disk, app, {},
                                         timing{std::chrono::microseconds{cfg.heartbeat_us},
                                                std::chrono::seconds{120}, cfg.group.self}),
          loop(network, cfg.network_budget, 1, cfg.disk_budget) {
        // Deterministic initial application state. A restart rebuilds this
        // same genesis on each replica before the committed WAL is replayed.
        if (disk.opened().base || !app.restore(cfg.initial()->data))
            throw std::runtime_error("invalid genesis");
        // Each campaign adds one no-op. The recovery harness reopens a
        // fully drained run and checks the exact workload before electing.
        expected = cfg.samples + cfg.warmup + 1;
        if (verify) {
            const auto& log = disk.opened().suffix;
            if (log.size() < expected || log.front().type != kind::noop)
                throw std::runtime_error("incomplete benchmark WAL");
            for (number i = 1; i < expected; ++i)
                if (log[i].type != kind::data || log[i].value != cfg.make(i - 1))
                    throw std::runtime_error("benchmark command mismatch");
            for (number i = expected; i < log.size(); ++i)
                if (log[i].type != kind::noop)
                    throw std::runtime_error("unexpected command after benchmark");
            if (log.size() >= cfg.group.capacity)
                throw std::runtime_error("no remaining slot for recovery no-op");
            expected = log.size() + 1;
        }
        if (cfg.group.self == 1 && !verify)
            driver = std::make_unique<load>(cfg);
        loop.add(g);
    }
    rt::task<std::string> address() { co_return harness::to_hex(network.address()); }
    rt::task<void> peer(node_id remote, std::vector<std::byte> address) {
        network.connect(remote, address);
        co_return;
    }
    rt::task<void> begin() {
        if (cfg.group.self == 1 && g.campaign() != status::ok)
            throw std::runtime_error("campaign");
        started = true;
        co_return;
    }
    rt::task<std::uint32_t> checksum() { co_return codec::checksum(app.save()); }
    void tick() {
        auto clock = monotonic_clock{}();
        if (clock >= next_admin) {
            next_admin = clock + std::chrono::milliseconds{10};
            if (spdk_nvme_ctrlr_process_admin_completions(device.ctrl) < 0)
                throw std::runtime_error("controller failure");
        }
        auto p = g.inspect();
        if (loop.failed() || p.state == role::failed)
            throw std::runtime_error("failed replica");
        if (!started || done)
            return;
        if (driver) {
            if (!driver->begin) {
                if (p.state != role::leader || !p.applied || !p.durable)
                    return;
                driver->start(true, p.last);
            }
            if (!driver->finished) {
                driver->poll(g);
                if (!driver->warming && !measuring) {
                    measuring = true;
                    baseline = g.stats();
                    driver->before_disk = nvme.stats();
                    driver->transport_stats(network, true);
                }
                if (driver->finished) {
                    driver->after_disk = nvme.stats();
                    driver->block = nvme.block_size();
                    driver->transport_stats(network, false);
                }
                if (measuring && p.commit > p.durable)
                    max_lag = std::max(max_lag, p.commit - p.durable);
                return;
            }
        }
        if (p.applied == expected && p.durable == expected) {
            done = true;
            signals.complete.store(true);
        }
    }
    rt::poll_result poll(rt::poll_phase phase) noexcept {
        if (driver && phase == rt::poll_phase::draining)
            driver->stopping = true;
        auto result = loop.poll(phase);
        if (phase != rt::poll_phase::draining && !signals.failed.load()) {
            try {
                tick();
            } catch (...) {
                signals.error = std::current_exception();
                signals.failed.store(true);
            }
        }
        return result;
    }
    struct measurement {
        std::unique_ptr<load> samples;
        number drops, remote, max_lag;
    };
    rt::task<measurement> collect() {
        co_return measurement{std::move(driver), g.stats().dropped - baseline.dropped,
                              g.stats().applied_before_local - baseline.applied_before_local,
                              max_lag};
    }
};
template <class App>
void run(const settings& cfg, attach& dev, bool recovering) {
    replica<App>* owner{};
    control flags;
    rt::scheduler_options sched;
    sched.cpus = {dev.cpu};
    sched.make_pollers = [&](std::size_t) {
        auto context = std::make_unique<replica<App>>(cfg, dev, recovering, flags);
        owner = context.get();
        std::vector<rt::poller> pollers;
        pollers.push_back(make_poller(std::move(context)));
        return pollers;
    };
    rt::scheduler runtime(1, sched);
    std::cout << "address " << runtime.submit(0, [owner] { return owner->address(); }).get()
              << std::endl;
    members peers = bit(cfg.group.self);
    for (unsigned i = 0; i < 2; ++i) {
        unsigned peer;
        std::string hex;
        if (!(std::cin >> peer >> hex) || peer < 1 || peer > 3 ||
            (peers & bit(static_cast<node_id>(peer))))
            throw std::invalid_argument("expected two distinct peer addresses");
        peers |= bit(static_cast<node_id>(peer));
        runtime
            .submit(0, [owner, id = static_cast<node_id>(peer),
                        address = harness::from_hex(
                            hex)]() mutable { return owner->peer(id, std::move(address)); })
            .get();
    }
    std::cout << "ready" << std::endl;
    std::string command;
    if (!(std::cin >> command) || command != "go")
        throw std::runtime_error("expected go");
    std::optional<rt::future<void>> caller;
    if (!recovering && cfg.group.self == 1 && cfg.api != "direct")
        caller.emplace(runtime.submit(0, [owner] { return owner->driver->requests(owner->g); }));
    runtime.submit(0, [owner] { return owner->begin(); }).get();
    auto timeout = now() + 120'000'000'000ull +
                   (cfg.rate ? (cfg.samples + cfg.warmup) * 1'000'000'000 / cfg.rate : 0);
    while (!flags.complete.load() && !flags.failed.load() && now() < timeout) {
        if (caller && caller->is_ready()) {
            caller->get();
            caller.reset();
        }
        std::this_thread::sleep_for(std::chrono::milliseconds(1));
    }
    if (flags.failed.load())
        std::rethrow_exception(flags.error);
    if (!flags.complete.load())
        throw std::runtime_error("timed out");
    if (caller)
        caller->get();
    auto result = runtime.submit(0, [owner] { return owner->collect(); }).get();
    if (result.samples)
        result.samples->report(result.drops, result.remote, result.max_lag);
    std::cout << "checksum " << runtime.submit(0, [owner] { return owner->checksum(); }).get()
              << std::endl;
    if (!(std::cin >> command) || command != "quit")
        throw std::runtime_error("expected quit");
    runtime.shutdown();
}
} // namespace benchmark
int main(int argc, char** argv) try {
    using namespace benchmark;
    if (argc < 7) {
        std::cerr << "ramune_io_bench ID create|recover TRID NSID FIRST_LBA COUNT [options]\n";
        return 2;
    }
    auto id = settings::parse_number(argv[1]);
    auto mode = std::string_view(argv[2]);
    if (id < 1 || id > 3 || (mode != "create" && mode != "recover"))
        throw std::invalid_argument("invalid replica or open mode");
    settings cfg(argc - 6, argv + 6, "efa");
    if (cfg.reject || cfg.transport == "memory" || cfg.leader_delay_us || cfg.follower_delay_us ||
        !cfg.cpus.empty())
        throw std::invalid_argument("incompatible physical benchmark options");
    cfg.group.self = static_cast<node_id>(id);
    cfg.group.snapshot_limit = cfg.workload == "null" ? 8192 : cfg.orders * 25 + 8192;
    attach dev(argv[3], settings::parse_number(argv[4]), settings::parse_number(argv[5]),
               settings::parse_number(argv[6]));
    cfg.storage = dev.pcie ? "spdk-pcie" : "spdk-tcp";
    if (cfg.workload == "null")
        run<null_machine>(cfg, dev, mode == "recover");
    else
        run<engine>(cfg, dev, mode == "recover");
    return 0;
} catch (const std::exception& e) {
    std::cerr << "I/O benchmark failed: " << e.what() << '\n';
    return 1;
}

#include "hex.hpp"
// Interactive process harness. stdin is a trusted test/control channel.
#include <charconv>
#include <iostream>
#include <ramune/checkpoint.hpp>
#include <ramune/codec.hpp>
#include <ramune/shard.hpp>
#include <ramune/storage/journal.hpp>
#include <ramune/transport/fabric.hpp>
#include <sstream>

namespace {
using namespace ramune;
using harness::from_hex;
using harness::to_hex;
struct counters {
    std::array<number, 4096> values{};
    bool accepts(const command& c) const {
        return c.size == 16 && detail::decoder(c.view()).word() < values.size();
    }
    void apply(number, entries batch, std::span<output> outputs) {
        for (std::size_t i = 0; i < batch.size(); ++i) {
            detail::decoder r(batch[i].value.view());
            auto& slot = values[r.word()];
            slot += r.word();
            detail::encoder w(outputs[i].data);
            w.integer(slot);
            outputs[i].size = 8;
        }
    }
    std::vector<std::byte> save() const {
        std::vector<std::byte> data(values.size() * 8);
        detail::encoder w(data);
        for (auto n : values)
            w.integer(n);
        return data;
    }
    bool validate(bytes data) const noexcept { return data.size() == values.size() * 8; }
    bool restore(bytes data) {
        if (!validate(data))
            return false;
        detail::decoder r(data);
        for (auto& v : values)
            v = r.word();
        return true;
    }
};

// Test-only backpressure before a write reaches the OS. The leader can
// still send appends and consume remote ACKs while its device is stalled.
struct gated_file : file_device {
    using file_device::file_device;
    bool paused{};
    submission try_write(std::size_t tag, number offset, bytes data) {
        return paused ? submission::busy : file_device::try_write(tag, offset, data);
    }
};
struct node {
    fabric_transport net;
    gated_file device;
    journal<gated_file> wal;
    counters machine;
    group<fabric_transport, journal<gated_file>, counters> instance;
    shard<fabric_transport> loop;

    node(options opt, fabric_options f, const std::string& path, open_mode mode, timing t)
        : net(std::move(f)), device(path, mode, journal<gated_file>::required_bytes(opt, 4096)),
          wal(device, opt, mode), instance(opt, net, wal, machine, {}, t), loop(net) {
        loop.add(instance);
    }
    rt::poll_result poll(rt::poll_phase phase) noexcept {
        if (phase == rt::poll_phase::draining || loop.failed())
            device.paused = false;
        return loop.poll(phase);
    }

    rt::task<std::string> run(std::string line) {
        std::istringstream in(line);
        std::ostringstream reply;
        std::string verb;
        in >> verb;
        auto until = monotonic_clock{}() + std::chrono::seconds{4};
        number x{}, y{};
        result r{};
        if (verb == "address")
            co_return to_hex(net.address());
        if (verb == "status") {
            auto p = instance.inspect();
            reply << +std::to_underlying(p.state) << " " << p.term << " " << p.last << " "
                  << p.durable << " " << p.commit << " " << p.applied << " " << p.snapshot << " "
                  << p.config.voters << " " << p.config.next << " " << machine.values[0] << " "
                  << net.stats().fragments << " " << net.stats().errors;
            co_return reply.str();
        }
        if (verb == "peer") {
            std::string addr;
            if (!(in >> x >> addr) || x < 1 || x > 64)
                co_return "invalid peer";
            auto binary = from_hex(addr);
            while (!net.idle() && monotonic_clock{}() < until)
                co_await rt::this_shard::yield();
            net.connect(static_cast<node_id>(x), binary);
        } else if (verb == "hold-writes") {
            if (!wal.idle())
                r.code = status::busy;
            else
                device.paused = true;
        } else if (verb == "resume-writes")
            device.paused = false;
        else if (verb == "campaign")
            r.code = instance.campaign();
        else if (verb == "add" && in >> x >> y) {
            command c;
            detail::encoder w(c.data);
            w.integer(x);
            w.integer(y);
            c.size = 16;
            r = co_await instance.apply(c, until);
        } else if (verb == "read" && in >> x && x < machine.values.size()) {
            r = co_await instance.read_index(until);
            if (r.code == status::ok) {
                detail::encoder w(r.value.data);
                w.integer(machine.values[x]);
                r.value.size = 8;
            }
        } else if (verb == "change" && in >> x)
            r = co_await instance.reconfigure(x, until);
        else if (verb == "snapshot") {
            checkpoint_job job(instance.protocol());
            while (!job.copy(instance.protocol()))
                co_await rt::this_shard::yield();
            counters shadow;
            auto image = std::move(job).build(shadow);
            r = co_await instance.checkpoint(image, until);
        } else
            co_return "invalid command";
        reply << +std::to_underlying(r.code) << " " << r.index << " "
              << (r.value.size ? detail::decoder(r.value.view()).word() : 0);
        co_return reply.str();
    }
};
} // namespace
int main(int argc, char** argv) try {
    if (argc < 5 || argc > 6 ||
        (std::string_view(argv[3]) != "create" && std::string_view(argv[3]) != "recover")) {
        std::cerr << "ramune_node ID WAL create|recover tcp|efa [election_us]\n";
        return 2;
    }
    auto id = std::stoul(argv[1]);
    if (!id || id > 64)
        throw std::invalid_argument("invalid node");
    options o{.self = static_cast<node_id>(id),
              .capacity = 1024,
              .window = 128,
              .batch = 8,
              .snapshot_limit = 1u << 20};
    fabric_options f;
    f.self = o.self;
    f.provider = argv[4];
    f.batch = o.batch;
    f.snapshot_limit = o.snapshot_limit;
    if (f.provider == "tcp") {
        f.source = "127.0.0.1";
        f.service = "0";
    }
    timing t{.heartbeat = std::chrono::milliseconds{10}};
    if (argc == 6)
        t.election = std::chrono::microseconds{std::stoll(argv[5])};
    node* active{};
    rt::scheduler_options sched;
    sched.make_pollers = [&](std::size_t) {
        auto ctx = std::make_unique<node>(
            o, f, argv[2],
            std::string_view(argv[3]) == "create" ? open_mode::create : open_mode::recover, t);
        active = ctx.get();
        std::vector<rt::poller> pollers;
        pollers.push_back(make_poller(std::move(ctx)));
        return pollers;
    };
    rt::scheduler scheduler(1, sched);
    auto run = [&](std::string input) {
        std::cout << scheduler
                         .submit(0,
                                 [active, line = std::move(input)]() mutable {
                                     return active->run(std::move(line));
                                 })
                         .get()
                  << std::endl;
    };
    run("address");
    std::string line;
    while (std::getline(std::cin, line) && line != "quit")
        run(line);
    scheduler.shutdown();
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}

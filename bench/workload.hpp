#pragma once
#include <charconv>
#include <fstream>
#include <iostream>
#include <ramune/adapters/mazesoba.hpp>
#include <ramune/group.hpp>
#include <ramune/storage/nvme.hpp>
#include <ramune/transport/fabric.hpp>
#include <sstream>
#include <sys/resource.h>

namespace benchmark {
using namespace ramune;
using book = mazesoba::order_book<2, 3>;
using engine = book_machine<book>;
inline number now() {
    using namespace std::chrono;
    return static_cast<number>(
        duration_cast<nanoseconds>(steady_clock::now().time_since_epoch()).count());
}
inline number cpu(clockid_t who) {
    timespec ts{};
    clock_gettime(who, &ts);
    return number(ts.tv_sec) * 1'000'000'000 + number(ts.tv_nsec);
}
struct settings {
    std::string workload = "null", transport = "memory", storage = "memory", raw, api = "direct";
    number samples = 1000000, warmup = 50000, rate = 100000, orders = 100000;
    number wait_ns = 0, leader_delay_us = 0, follower_delay_us = 0, heartbeat_us = 500;
    bool reject = false;
    fabric_options endpoint;
    std::size_t nvme_depth = 64;
    std::size_t network_budget = 32, disk_budget = 16;
    std::vector<unsigned> cpus;
    options group{.capacity = 8192, .window = 256, .batch = 16, .pipeline = 8};
    static number parse_number(std::string_view text) {
        number value{};
        auto [end, ec] = std::from_chars(text.begin(), text.end(), value);
        if (ec != std::errc{} || end != text.end())
            throw std::invalid_argument("expected an unsigned integer");
        return value;
    }
    explicit settings(int argc, char** argv, std::string provider = "memory")
        : transport(std::move(provider)) {
        for (int i = 1; i < argc; ++i) {
            std::string key(argv[i]);
            if (key == "--no-inject") {
                endpoint.inject = false;
                continue;
            }
            if (key == "--lazy-memory") {
                group.prefault = false;
                continue;
            }
            if (key == "--reject") {
                reject = true;
                continue;
            }
            if (++i == argc)
                throw std::invalid_argument("missing value for " + key);
            std::string value(argv[i]);
            if (key == "--workload")
                workload = value;
            else if (key == "--api")
                api = value;
            else if (key == "--transport")
                transport = value;
            else if (key == "--domain")
                endpoint.domain = value;
            else if (key == "--raw")
                raw = value;
            else if (key == "--cpus") {
                std::istringstream list(value);
                while (std::getline(list, value, ','))
                    cpus.push_back(static_cast<unsigned>(parse_number(value)));
                if (cpus.size() != 3)
                    throw std::invalid_argument("pass exactly three CPUs");
            } else {
                auto n = parse_number(value);
                if (key == "--samples")
                    samples = n;
                else if (key == "--warmup")
                    warmup = n;
                else if (key == "--rate")
                    rate = n;
                else if (key == "--orders")
                    orders = n;
                else if (key == "--batch")
                    group.batch = n;
                else if (key == "--window")
                    group.window = n;
                else if (key == "--pipeline")
                    group.pipeline = n;
                else if (key == "--apply-budget")
                    group.apply_budget = n;
                else if (key == "--packet-size")
                    endpoint.packet_size = n;
                else if (key == "--fabric-depth")
                    endpoint.depth = n;
                else if (key == "--nvme-depth")
                    nvme_depth = n;
                else if (key == "--net-budget")
                    network_budget = n;
                else if (key == "--io-budget")
                    disk_budget = n;
                else if (key == "--wait-ns")
                    wait_ns = n;
                else if (key == "--leader-delay-us")
                    leader_delay_us = n;
                else if (key == "--follower-delay-us")
                    follower_delay_us = n;
                else if (key == "--heartbeat-us")
                    heartbeat_us = n;
                else
                    throw std::invalid_argument("unknown option " + key);
            }
        }
        if (transport != "memory" && transport != "tcp" && transport != "efa" &&
            transport != "efa-direct")
            throw std::invalid_argument("unknown provider");
        if (api != "direct" && api != "apply" && api != "submit" && api != "apply_batch")
            throw std::invalid_argument("api must be direct, apply, submit or apply_batch");
        if ((api == "apply" || api == "submit") && wait_ns)
            throw std::invalid_argument("a single request cannot wait to form a batch");
        if (workload != "null" && workload != "book" && workload != "sweep")
            throw std::invalid_argument("workload must be null, book or sweep");
        if (!samples || !orders || orders > 4000000 || samples > 5000000 || warmup > 5000000 ||
            rate > 1000000000 || !group.batch || group.batch > 256 || !group.window ||
            group.window > 65536 || group.batch > group.window || !group.apply_budget ||
            group.apply_budget > 65536 || !group.pipeline || group.pipeline > 1024 ||
            leader_delay_us > 1000000 || follower_delay_us > 1000000 || wait_ns > 1000000000 ||
            !heartbeat_us || heartbeat_us > 1000000 || !nvme_depth || nvme_depth > 4096 ||
            !network_budget || !disk_budget || network_budget > 65536 || disk_budget > 65536)
            throw std::invalid_argument("invalid benchmark limits");
        group.capacity = samples + warmup + 32;
        group.capacity = std::max(group.capacity, group.window);
    }
    fabric_options fabric(node_id id) const {
        auto f = endpoint;
        f.self = id;
        f.batch = group.batch;
        f.snapshot_limit = group.snapshot_limit;
        f.provider = transport;
        if (transport == "tcp") {
            f.source = "127.0.0.1";
            f.service = "0";
        } else if (transport == "efa-direct" || transport == "efa") {
            f.fabric = transport;
            f.provider = "efa";
        }
        return f;
    }
    book::config book_config() const {
        return {.max_orders = orders + 128, .dense_start = {998976}, .dense_width = 2048};
    }
    static book::command resting(number id) {
        auto buy = id % 2 == 0;
        auto price = buy ? 999900 - (id / 2) % 512 : 1000100 + (id / 2) % 512;
        return book::limit_order{
            {id}, buy ? mazesoba::side::buy : mazesoba::side::sell, {price}, {1}};
    }
    book::command order(number i) const {
        if (workload == "sweep") {
            auto leg = i % 9;
            return book::limit_order{{orders + leg + 1},
                                     leg == 8 ? mazesoba::side::buy : mazesoba::side::sell,
                                     {1'000'000 + std::min<number>(leg, 7)},
                                     {leg == 8 ? 8u : 1u}};
        }
        auto id = (i / 2 * 104729) % orders + 1;
        if (i % 10 < 6) {
            if (i % 2)
                return resting(id);
            return mazesoba::cancel_order{{id}};
        }
        if (i % 10 == 9)
            return mazesoba::cancel_order{{orders + 3}};
        return book::limit_order{{orders + 1 + i % 10 - 6},
                                 i % 10 == 6 ? mazesoba::side::sell : mazesoba::side::buy,
                                 {1'000'000},
                                 {1}};
    }
    command make(number i) const {
        if (workload != "null")
            return engine::encode(order(i));
        command c;
        c.size = 32;
        std::memcpy(c.data.data(), &i, sizeof(i));
        return c;
    }
    image initial() const {
        auto s = std::make_shared<snapshot>(1, 1, configuration{group.initial}, 0);
        if (workload != "null") {
            engine app(book_config());
            std::array<entry, 64> batch;
            std::array<output, 64> out;
            for (number i = 1; i <= orders;) {
                auto n = std::min<number>(64, orders + 1 - i);
                for (number j = 0; j < n; ++j)
                    batch[j] = {1, kind::data, {}, engine::encode(resting(i + j))};
                app.apply(i, entries(batch).first(n), std::span(out).first(n));
                for (auto& reply : std::span(out).first(n))
                    if (engine::decode_result(reply).code != mazesoba::status::accepted)
                        throw std::runtime_error("book prefill failed");
                i += n;
            }
            s->data = app.save();
        }
        return s;
    }
};

// All samples reside on the leader. The schedule never moves forward when
// the group is busy. Backlogged commands retain their original due times.
struct load {
    struct sample {
        load* owner{};
        number due{}, submit{}, finish{};

        void operator()(const result& reply) noexcept;
    };
    const settings& cfg;
    std::vector<sample> data;
    std::vector<command> commands;
    number begin{}, end{}, thread_cpu{}, process_cpu{}, issued{}, accepted{}, completed{}, failed{},
        rejects{}, blocked{}, batches{}, app_errors{}, fills{}, start_index{};
    // Capture provider counters on the owner. String copies and sorting
    // occur only after measurement has stopped.
    fabric_stats before_net{}, after_net{};
    nvme_stats before_disk{}, after_disk{};
    rt::frame_pool_stats before_frames{}, after_frames{};
    rt::transport_stats before_runtime{}, after_runtime{};
    std::string provider, domain, fabric;
    std::size_t packet{}, inject{}, block{};
    bool registered{};
    void transport_stats(const fabric_transport& net, bool start) {
        if (start)
            before_net = net.stats();
        else {
            after_net = net.stats();
            provider = net.provider();
            domain = net.domain();
            fabric = net.fabric();
            packet = net.packet_size();
            inject = net.inject_size();
            registered = net.registered_memory();
        }
    }
    rusage usage{}, leader{};
    static rusage stats(int who) {
        rusage info{};
        if (::getrusage(who, &info))
            throw std::runtime_error("getrusage");
        return info;
    }
    bool warming = true, finished = false, stopping = false;
    const bool direct;
    explicit load(const settings& c)
        : cfg(c), data(std::max(c.samples, c.warmup)), commands(c.group.batch),
          direct(c.api == "direct") {}
    void start(bool warm, number index) {
        warming = warm;
        start_index = index;
        issued = accepted = completed = failed = rejects = blocked = batches = app_errors = fills =
            0;
        usage = stats(RUSAGE_SELF);
        leader = stats(RUSAGE_THREAD);
        before_frames = rt::this_shard::frame_stats();
        before_runtime = rt::this_shard::transport();
        process_cpu = cpu(CLOCK_PROCESS_CPUTIME_ID);
        thread_cpu = cpu(CLOCK_THREAD_CPUTIME_ID);
        begin = now();
    }
    number due(number i, number time) const {
        return cfg.rate ? begin + (i * 1'000'000'000) / cfg.rate : time;
    }
    template <class Group>
    void poll(Group& g) {
        if (finished)
            return;
        if (failed)
            throw std::runtime_error("accepted request failed");
        auto count = warming ? cfg.warmup : cfg.samples;
        if (issued == count) {
            if (completed != accepted)
                return;
            if (warming) {
                auto p = g.inspect();
                if (p.durable == p.last)
                    start(false, p.last);
            } else {
                end = now();
                thread_cpu = cpu(CLOCK_THREAD_CPUTIME_ID) - thread_cpu;
                process_cpu = cpu(CLOCK_PROCESS_CPUTIME_ID) - process_cpu;
                after_frames = rt::this_shard::frame_stats();
                after_runtime = rt::this_shard::transport();
                auto process = stats(RUSAGE_SELF);
                auto thread = stats(RUSAGE_THREAD);
                usage.ru_minflt = process.ru_minflt - usage.ru_minflt;
                usage.ru_majflt = process.ru_majflt - usage.ru_majflt;
                leader.ru_nivcsw = thread.ru_nivcsw - leader.ru_nivcsw;
                leader.ru_nvcsw = thread.ru_nvcsw - leader.ru_nvcsw;
                finished = true;
            }
            return;
        }
        if (!direct)
            return;
        const auto time = now();
        const auto n = ready(time, cfg.group.batch);
        if (!n)
            return;
        for (number i = 0; i < n; ++i) {
            auto& s = data[issued + i];
            s = {this, due(issued + i, time), 0, 0};
            commands[i] = cfg.make(issued + i + (warming ? 0 : cfg.warmup));
        }
        auto enter = now();
        for (number i = 0; i < n; ++i)
            data[issued + i].submit = enter;
        auto code =
            g.propose_batch(std::span(commands).first(n), std::span(data).subspan(issued, n));
        account(code, n);
    }

    [[nodiscard]] number ready(number time, number limit) const {
        const auto count = warming ? cfg.warmup : cfg.samples;
        if (issued == count || time < due(issued, time))
            return 0;
        limit = std::min(limit, count - issued);
        number n = 1;
        while (n < limit && due(issued + n, time) <= time)
            ++n;
        if (n < limit && time - due(issued, time) < cfg.wait_ns)
            return 0;
        return n;
    }

    void account(status code, number n) {
        if (code == status::busy) {
            ++blocked;
            if (!cfg.reject)
                return;
            rejects += n;
        } else if (code != status::ok)
            throw std::runtime_error("unexpected proposal status");
        else {
            accepted += n;
            ++batches;
        }
        issued += n;
    }
    void record(const book::apply_result& x) noexcept {
        app_errors += x.code != mazesoba::status::accepted && x.code != mazesoba::status::cancelled;
        fills += x.filled.value;
    }

    // One outstanding call on the leader. The timestamp includes the wakeup
    // and caller resumption. All entries in a batch become visible together.
    template <class Group>
    rt::task<void> requests(Group& g) {
        const bool batch = cfg.api == "apply_batch";
        const bool eager = cfg.api == "submit";
        const auto limit = batch ? cfg.group.batch : 1;
        std::vector<typename Group::command_type> input(limit);
        std::vector<typename Group::reply_type> replies(limit);
        while (!finished && !stopping) {
            const auto time = now();
            const auto n = begin ? ready(time, limit) : 0;
            if (!n) {
                co_await rt::this_shard::yield();
                continue;
            }
            for (number i = 0; i < n; ++i) {
                const auto index = issued + i + (warming ? 0 : cfg.warmup);
                if constexpr (std::same_as<typename Group::command_type, command>)
                    input[i] = cfg.make(index);
                else
                    input[i] = cfg.order(index);
            }
            status code = status::ok;
            const auto enter = now();
            if (batch)
                code =
                    co_await g.apply_batch(std::span(input).first(n), std::span(replies).first(n));
            else if (eager)
                replies[0] = co_await g.submit(input[0]);
            else
                replies[0] = co_await g.apply(input[0]);
            const auto returned = now();
            if (!batch) {
                if constexpr (std::same_as<typename Group::reply_type, result>)
                    code = replies[0].code;
                else if (!replies[0].result)
                    code = replies[0].result.error();
            }
            for (number i = 0; i < n; ++i) {
                auto& s = data[issued + i];
                s = {this, due(issued + i, time), enter, 0};
                if (code != status::ok)
                    continue;
                s.finish = returned;
                if constexpr (std::same_as<typename Group::reply_type, result>) {
                    if (replies[i].code != status::ok)
                        throw std::runtime_error("accepted request failed");
                } else {
                    record(replies[i].result.value());
                }
                ++completed;
            }
            account(code, n);
            if (code == status::busy)
                co_await rt::this_shard::yield();
        }
    }

    void report(number drops, number remote, number max_lag) const;
};

inline void load::sample::operator()(const result& r) noexcept {
    auto& self = *owner;
    finish = now();
    ++self.completed;
    if (r.code != status::ok) {
        ++self.failed;
        return;
    }
    if (self.cfg.workload != "null") {
        if (r.value.size != 17) {
            ++self.failed;
            return;
        }
        self.record(engine::decode_result(r.value));
    }
}
} // namespace benchmark

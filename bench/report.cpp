#include "workload.hpp"
#include <format>
#include <iomanip>

namespace benchmark {
void load::report(number drops, number remote, number max_lag) const {
    if (!finished || failed || completed != accepted || issued != cfg.samples || !completed)
        throw std::runtime_error("incomplete measurement");
    std::vector<number> submit, arrival, queue;
    std::ofstream raw;
    if (!cfg.raw.empty()) {
        raw.exceptions(std::ios::failbit | std::ios::badbit);
        raw.open(cfg.raw);
        raw << "event,due_ns,submitted_ns," << (direct ? "applied_ns" : "returned_ns") << '\n';
    }
    for (number i = 0; i < issued; ++i) {
        auto& s = data[i];
        if (raw.is_open())
            raw << i << ',' << s.due << ',' << s.submit << ',' << s.finish << '\n';
        if (!s.finish)
            continue;
        submit.push_back(s.finish - s.submit);
        arrival.push_back(s.finish - s.due);
        queue.push_back(s.submit - s.due);
    }
    auto stats = [](const char* key, auto& values) {
        std::ranges::sort(values);
        auto quantile = [&](number p) {
            return values[(values.size() * p + 9999) / 10000 - 1];
        };
        std::cout << std::format(R"(,"{}":{{"p50":{},"p99":{},"p999":{},"p9999":{},"max":{}}})",
                                 key, quantile(5000), quantile(9900), quantile(9990),
                                 quantile(9999), values.back());
    };
    auto wall = double(end - begin);
    std::cout << std::format(
        R"({{"api":"{}","workload":"{}","transport":"{}","storage":"{}","orders":{},"warmup":{},"offered":{},"rate":{},"batch":{},"wait_ns":{},"window":{},"pipeline":{},"apply_budget":{},"leader_delay_us":{},"follower_delay_us":{},"heartbeat_us":{},"reject_policy":{},"accepted":{},"rejected":{},"busy_polls":{},"drops":{},"application_errors":{},"filled":{},"applied_ahead_of_local_disk":{},"max_durable_lag":{},"mean_batch":{:.3f},"elapsed_ns":{},"throughput":{:.1f},"leader_cpu_ns":{:.2f},"process_cpu_ns":{:.2f})",
        cfg.api, cfg.workload, cfg.transport, cfg.storage, cfg.workload == "null" ? 0 : cfg.orders,
        cfg.warmup, issued, cfg.rate, cfg.group.batch, cfg.wait_ns, cfg.group.window,
        cfg.group.pipeline, cfg.group.apply_budget, cfg.leader_delay_us, cfg.follower_delay_us,
        cfg.heartbeat_us, cfg.reject, completed, rejects, blocked, drops, app_errors, fills, remote,
        max_lag, double(accepted) / double(batches), end - begin, double(completed) * 1e9 / wall,
        double(thread_cpu) / double(completed), double(process_cpu) / double(completed));
    std::cout << std::format(
        R"(,"prefault":{},"process_minor_faults":{},"process_major_faults":{},"leader_involuntary_switches":{},"leader_voluntary_switches":{})",
        cfg.group.prefault, usage.ru_minflt, usage.ru_majflt, leader.ru_nivcsw, leader.ru_nvcsw);
    std::cout << std::format(R"(,"net_budget":{},"io_budget":{})", cfg.network_budget,
                             cfg.disk_budget);
    std::cout << std::format(
        R"(,"leader_runtime":{{"frame_requests":{},"frame_hits":{},"future_allocations":{},"future_upstream_allocations":{}}})",
        after_frames.requests - before_frames.requests, after_frames.hits - before_frames.hits,
        after_runtime.future_allocations - before_runtime.future_allocations,
        after_runtime.future_upstream_allocations - before_runtime.future_upstream_allocations);
    if (!provider.empty()) {
        std::cout
            << ",\"leader_fabric\":{\"provider\":" << std::quoted(provider)
            << ",\"fabric\":" << std::quoted(fabric) << ",\"domain\":" << std::quoted(domain)
            << std::format(
                   R"(,"packet":{},"inject_limit":{},"registered":{},"depth":{},"posted":{},"completed":{},"received":{},"injected":{},"backpressure":{},"errors":{},"malformed":{},"fragments":{}}})",
                   packet, inject, registered, cfg.endpoint.depth,
                   after_net.posted - before_net.posted, after_net.completed - before_net.completed,
                   after_net.received - before_net.received,
                   after_net.injected - before_net.injected,
                   after_net.backpressure - before_net.backpressure,
                   after_net.errors - before_net.errors, after_net.malformed - before_net.malformed,
                   after_net.fragments - before_net.fragments);
    }
    if (block) {
        std::cout << std::format(
            R"(,"leader_nvme":{{"block_size":{},"depth":{},"writes":{},"bytes":{},"busy":{},"failed":{}}})",
            block, cfg.nvme_depth, after_disk.submitted - before_disk.submitted,
            after_disk.write_bytes - before_disk.write_bytes, after_disk.busy - before_disk.busy,
            after_disk.failed - before_disk.failed);
    }
    stats(direct ? "submit_to_apply_ns" : "submit_to_result_ns", submit);
    stats(direct ? "arrival_to_apply_ns" : "arrival_to_result_ns", arrival);
    stats("queue_ns", queue);
    std::cout << "}\n";
}
} // namespace benchmark

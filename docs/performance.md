# Performance results and reproduction

The primary metric is P99.9 latency from submitting a command to receiving the application result in a single hot group with three replicas. The benchmark also reports latency from scheduled arrival, queueing, throughput, rejections, and failures. No hardware latency threshold has been set.

**These are local, in-memory results.** The benchmark simulates durability completions for votes and log entries. Latency and throughput on AWS EFA with PCIe NVMe remain unmeasured.

## Test environment

The [per-run data](results/memory.csv) comes from 24 separate process runs on 2026-12-21. The host ran Linux 7.3.8 on an Intel Core i7-11700T. The release build used GCC 15.2 with `-O3 -g -DNDEBUG`. Each process pinned three okonomiyaki shards to logical CPUs 2, 4, and 6 on distinct physical cores. Replicas communicated through in-process single-producer, single-consumer channels and used an in-memory log with pages touched at startup.

The host was shared, the CPU governor was set to `powersave`, and transparent huge pages were set to `always`. Preemption, CPU topology, and frequency can affect the results.

Each run warmed up with 50,000 commands and measured 1,000,000 more. The tables report the median of three independent runs for each metric and also show the worst run's submission P99.9. Latencies are in microseconds. All runs had zero rejections, zero dropped sends at the leader, and zero application errors. After measurement, the replicas caught up and the benchmark compared their application snapshots byte for byte.

### Fixed arrival rate of 200,000 commands per second

| Workload and initial orders | Submit P50 | Submit P99 | Submit P99.9 | Worst P99.9 | Submit P99.99 | Arrival P99.9 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Null state machine | 0.995 | 3.296 | 18.072 | 18.187 | 39.254 | 53.441 |
| Mixed, 100,000 | 1.300 | 3.550 | 17.696 | 18.520 | 35.067 | 47.854 |
| Mixed, 1,000,000 | 1.377 | 4.071 | 12.153 | 12.976 | 19.158 | 16.920 |
| Eight-level sweep, 1,000,000 | 1.277 | 1.998 | 11.006 | 11.194 | 17.981 | 15.443 |

With 100,000 initial orders, the mixed workload averaged 1.02 commands per batch. The leader thread used about 4,991 ns of CPU time per command, including idle polling. P99.9 from scheduled arrival was substantially higher than P99.9 from submission. Evaluate both when setting acceptance criteria. The workloads ran sequentially, so the table cannot establish that more resting orders improve tail latency.

### Saturated submission

| Workload and initial orders | Million commands/s | Submit P50 | Submit P99 | Submit P99.9 | Worst P99.9 | Leader CPU ns/command |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Null state machine | 4.968 | 5.292 | 14.800 | 23.982 | 26.787 | 201 |
| Mixed, 100,000 | 3.151 | 8.372 | 17.660 | 28.678 | 31.265 | 317 |
| Mixed, 1,000,000 | 2.972 | 8.770 | 20.498 | 38.017 | 38.734 | 335 |
| Eight-level sweep, 1,000,000 | 3.566 | 7.293 | 16.421 | 28.066 | 32.904 | 280 |

With `--rate 0`, the generator fills each batch whenever possible. All four workloads averaged 16 commands per batch. The mixed workload with 100,000 initial orders used about 951 ns of CPU time per command across all three shards.

The benchmark reserves log space for all commands and excludes checkpoints, restarts, initial order placement, address exchange, percentile sorting, and final validation. The results describe capacity during that measurement window. Long-running tests must also measure snapshots, reclamation, and queueing during large latency spikes.

## Reproduce the runs

Install the dependencies listed in the [README](../README.md). Use `lscpu -e=CPU,CORE,NODE` to choose three available physical cores and substitute the appropriate logical CPU numbers below.

```bash
cmake --preset release
cmake --build --preset release -j 4
python3 scripts/measure.py --cpus 2,4,6 --rate 200000 --output build/bench/open
python3 scripts/measure.py --cpus 2,4,6 --rate 0 --output build/bench/saturated
python3 scripts/export_results.py build/bench/{open,saturated}/runs.jsonl >build/bench/memory.csv
python3 scripts/measure.py --cpus 2,4,6 --rate 200000 --samples 50000 --warmup 5000 \
    --repeat 1 --sweep --output build/bench/tuning
build/release/ramune_bench --workload book --orders 100000 --samples 1000000 \
    --warmup 50000 --cpus 2,4,6 --rate 200000 --raw build/bench/timestamps.csv
```

The [collection script](../scripts/measure.py) writes the environment, a JSONL file with complete commands, and a summary CSV in the output directory. The [export script](../scripts/export_results.py) converts one or more JSONL files to a CSV with one row per run. The benchmark prints one JSON object to standard output. The optional `--raw` file records monotonic nanosecond timestamps for each request. The benchmark computes percentiles and writes the file after sampling ends.

### Workloads

The [workload generator](../bench/workload.hpp) supports three command streams. Every replica executes the order workloads through mazesoba. The `filled` counter reports executed quantity.

| Workload | Command stream |
| --- | --- |
| `null` | Send opaque 32-byte commands to the null state machine. |
| `book` | Start with equal numbers of buy and sell orders. Each ten-command cycle cancels and replaces three orders at their original prices, submits a sell and a matching buy, then submits and cancels another buy. |
| `sweep` | In each nine-command cycle, place sells at eight consecutive prices and submit one buy that consumes all eight levels. |

### Metrics and admission

- `submit_to_apply_ns` starts just before the leader's `propose_batch` call and ends at callback entry when the result is available. Commands in the same batch share a submission timestamp.
- `arrival_to_apply_ns` starts at scheduled arrival and includes generator lateness, encoding, batch waiting, and backpressure. `queue_ns` measures the difference between scheduled arrival and submission. Each distribution uses nearest-rank percentiles. Subtracting two percentiles does not yield the queueing percentile.
- A positive rate uses a fixed arrival schedule. The generator retries `busy` by default while preserving the original arrival time. With `--reject` it rejects immediately on backpressure. Uncompleted requests have a completion timestamp of zero in the raw data. Percentiles include only successful samples. With `--rate 0` there is no external arrival schedule, and waiting under backpressure reduces throughput.
- `throughput` is the number of successful completions divided by elapsed wall time. `drops` counts sends refused by the leader's transport. Check `leader_fabric` for lower-level TCP and EFA errors. `process_cpu_ns` is process CPU time per successful request. In three-process runs it covers the leader process only.

The benchmark uses the batch callback API. Defaults are `--batch 16 --window 256 --pipeline 8 --wait-ns 0 --apply-budget 64 --net-budget 32 --io-budget 16 --heartbeat-us 500`. After warmup, `ramune_test_noalloc` observed zero C++ dynamic allocations while processing 4,608 mazesoba commands on three replicas. This test excludes provider internals and the future API.

### Backpressure and slow storage

The [parameter sweep](results/tuning.csv) measures only 50,000 commands per case. Use it to exercise code paths and plan follow-up experiments. The additional parameter cases use the null state machine.

With `--leader-delay-us 200`, all 50,000 commands finished applying before the leader received their local durability notifications. Commitment led local durability by up to 54 entries. With the same delay on replica 3, the number of commands applied ahead of local durability fell to zero. This experiment delays notifications. A separate [process test](io.md) blocks the leader's file writes and kills the entire group after the reply.

At 10 million arrivals per second with a window of 32, one outstanding request per follower, a 40-microsecond leader write completion delay, and rejection enabled, the benchmark rejected 46,259 of 50,000 arrivals and completed 3,741. P99.9 for successful requests alone understates the impact of overload. Compare batch sizes, windows, and pipeline depths at the same arrival rate and rejection limit.

## Optimization experiments

The two experiments alternated their respective variants in separate runs. Their gains cannot be multiplied together. The per-run data includes throughput, page faults, context switches, and latency percentiles.

| Experiment | Observations | Implementation choice |
| --- | --- | --- |
| [Three pairs of memory prefault runs](results/prefault.csv) | Median submission P99.9 under saturation with the null state machine fell from 118.0 to 35.9 microseconds. With 100,000 orders at 200,000 commands/s, arrival P99.9 fell from 73.1 to 53.9 microseconds. | Touch the log suffix pages on the owning shard at startup. This increases startup time and resident memory. Use `--lazy-memory` to disable this step. |
| [Five pairs of copy runs per workload](results/copy.csv) | With 100,000 orders under saturation, throughput rose from 2.68 to 3.03 million commands/s and submission P99.9 fell from 58.9 to 49.6 microseconds. At the fixed arrival rate, P50 rose from 1.19 to 1.33 microseconds. | Copy only occupied bytes when reusing log ring and in-process send slots. `full` denotes the previous whole-slot copy. The current implementation retains only `short`. |

One process-wide `perf stat` run recorded 3,365,630,304 user-mode cycles and 3,704,355,969 instructions, about 1.10 instructions per cycle. Generic cache counters recorded 32,091,683 misses and 65,000,609 references. Of 716,871,811 branches, 9,454,817 were mispredicted, about 1.32%. The run took 0.498 seconds of wall time, 0.895 seconds of user time, and 0.376 seconds of system time. The counters include startup, prefaulting, warmup, and reporting. These generic events cannot isolate the per-command cost of misses at a specific cache level.

```bash
perf stat --all-user -e cycles,instructions,cache-misses,cache-references,branch-misses,branches \
    -- build/release/ramune_bench --workload null --warmup 50000 --samples 1000000 \
    --rate 0 --cpus 2,4,6
```

## Independent adapter comparisons

```bash
scripts/build_comparisons.sh
scripts/compare.sh 4 >build/bench/comparison.csv
```

The [comparison fixtures](../bench/compare/common.hpp) drive three in-memory replicas on one thread pinned to one CPU. Each fixture submits one four-byte command at a time and drives the group to quiescence before submitting the next. Each run warms up for 1,000 commands and measures 50,000. The table reports [medians across three runs](results/comparison.csv).

The comparison used sibling working trees of NuRaft at `2e6595f5` and raft at `71ce8f26` with local C++ adapter changes in raft. This repository does not distribute those sources or local changes. Other versions may produce different results. Queues, logs, runtimes, and the work performed inside each timed operation differ between adapters. The numbers describe these fixtures only and cannot predict deployment speedups.

| Adapter | Commands/s | P50 (µs) | P99 (µs) | P99.9 (µs) |
| --- | ---: | ---: | ---: | ---: |
| raft-cpp | 276,298 | 3.203 | 7.617 | 21.473 |
| NuRaft-shard | 54,866 | 17.129 | 36.448 | 73.885 |
| Ramune | 908,339 | 1.007 | 1.650 | 16.634 |

## Hardware acceptance

Follow the [I/O guide](io.md) to run separate processes. The loopback integration run used 100,000 initial orders, 25,000 measured requests, 50,000 arrivals/s, injection disabled, a fabric depth of 64, and an NVMe depth of 16. All three replicas reported snapshot checksum `3983308773` after creation and after each of two recoveries. The temporary target used memory, and other verification processes were running concurrently. This run checked integration, replay, and counters only.

For hardware runs, fix the instance type, failure domains, NUMA placement, CPUs, EFA driver and libfabric versions, NVMe model, firmware, and block size. Measure the null state machine and both order workloads on standard EFA and efa-direct. Increase the arrival rate gradually. Record each run's raw results, worst P99.9, rejection rate, message limit, injection ratio, CQ backpressure, FUA write volume, queue-busy events, and local durability lag. On the same media meeting the acknowledgment and recovery requirements, compare tail latency during slow storage, packet loss, snapshots, member replacement, and reelection.

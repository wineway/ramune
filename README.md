# Ramune

Ramune is a C++26 Raft framework built on [okonomiyaki](https://github.com/wineway/okonomiyaki). Its primary performance target is P99.9 latency from command submission to the application result in a single hot group with three replicas. The deterministic core runs independently of clocks, randomness, networking, and storage. You can drive it directly or use the poller on each shard.

**When a write succeeds.** `co_await group.apply(cmd)` returns an application result once a durable quorum has committed a current-term entry covering the command and the state machine has applied the command in order. In a three-replica group, both followers can form that quorum. The leader can return an in-memory result while its local write-ahead log (WAL) is still catching up. Its local durable prefix limits how far it can checkpoint and reclaim log space. Recovery assumes the original media survive and devices honor their durability guarantees. The in-memory backend is for testing and benchmarking only.

**Responsibilities.** Ramune provides elections, pre-voting, pipelined replication, checkpoints, snapshot installation, online membership changes, ReadIndex, a [mazesoba](https://github.com/wineway/mazesoba) adapter, libfabric RDM transport, and an SPDK NVMe driver. Applications own request deduplication, retries, trade publication, and other external side effects. They must schedule checkpoints before the log fills up. Deployments manage node identities, address exchange, and fencing of old processes.

## Run the example

On Linux, install CMake 3.30 or later, Ninja, a C++26 compiler, a threading library, and zlib development files. The tested compilers are GCC 15.2 and Clang 21.1. CMake looks for both dependencies in sibling directories by default. To use other paths, set `RAMUNE_OKONOMIYAKI_SOURCE` and `RAMUNE_MAZESOBA_SOURCE` at configure time.

| Directory | Tested Git revision |
| --- | --- |
| `../okonomiyaki` | `bc83b8f4e48749e54d2e196dded6057d284fcfca` |
| `../mazesoba` | `7dbb745a407a778e9488cdb9eba9265e3c71de7c` |

```bash
cmake --preset debug
cmake --build --preset debug -j 4
ctest --preset debug
build/debug/ramune_matching
```

The [matching example](examples/matching.cpp) places one replica on each of three shards, submits a sell order and a buy order, waits for ReadIndex, and compares canonical snapshots of all three order books. Expected output includes `matched 600, remaining 400, ReadIndex 3`.

The `core` preset builds the deterministic core, codecs, file WAL, and simulator without either sibling dependency.

```bash
cmake --preset core
cmake --build --preset core -j 4
ctest --preset core
```

## Integrate an application

Add Ramune as a CMake subdirectory. Link `ramune::runtime` for the group driver and select the other targets you need. When embedded in another project, the mazesoba adapter, tests, and benchmarks default to off.

| Target | Provides | Option |
| --- | --- | --- |
| `ramune::core` | `core::step(event, effects)`, log ring, and membership configuration | Always built |
| `ramune::runtime` | Per-group driver, polling, and checkpoints on okonomiyaki | `RAMUNE_RUNTIME` |
| `ramune::io` | Binary codecs, `journal<Device>`, and file device | Always built |
| `ramune::mazesoba` | Single-instrument order book, typed commands, results, and trade sinks | `RAMUNE_MAZESOBA` |
| `ramune::fabric` | RDM transport | `RAMUNE_FABRIC` |
| `ramune::nvme` | NVMe queue pair | `RAMUNE_SPDK` |

Call the [group](include/ramune/group.hpp) on its owning shard. A [mazesoba adapter](include/ramune/adapters/mazesoba.hpp) accepts the book's own command types. It handles the byte encoding and decodes the application result. A successfully replicated order can still have a business outcome such as `duplicate_id`.

```cpp
using book = mazesoba::order_book<2, 3>;
using namespace std::chrono_literals;

// Inside an okonomiyaki task with a group over ramune::book_machine<book>.
const book::limit_order offer{{1}, mazesoba::side::sell, {1234}, {1000}};
const auto until = std::chrono::steady_clock::now() + 3s;
const auto reply = co_await orders.apply(offer, until);
if (reply.result) {
    // reply.result->code is a mazesoba::status.
    // reply.position identifies the replicated entry.
} else {
    // reply.result.error() is a ramune::status.
}
```

| Use | Start and ownership |
| --- | --- |
| `co_await orders.apply(offer, until)` | A lazy task owns one command and its reply. Discarding the unstarted task leaves the log unchanged. |
| `auto pending = orders.submit(offer, until)` | Starts immediately. Await the independent future with `co_await std::move(pending)`. Dropping it leaves the write in flight. |
| `co_await orders.apply_batch(input, replies, until)` | One task borrows both spans through completion. Check admission first, then each reply in order. |
| `group.propose(bytes, mode, until)` | The byte API exposes commit-only and applied acknowledgments. |
| `group.propose_batch(values, sinks)` | An eager bulk path delivers each raw result to a borrowed, nonblocking `noexcept` callable. |

A deadline is an absolute `steady_clock` time point. If it expires after admission, the caller may receive `unknown` even when the command subsequently commits. The [application contract](docs/protocol.md#application-api) covers lifetimes, cancellation, and migration. [TODO.md](TODO.md) tracks the remaining runtime support for allocation-free local wakeups.

## Test, benchmark, and verify

```bash
cmake --preset release
cmake --build --preset release -j 4
ctest --preset release
build/release/ramune_bench --api apply --workload book --orders 100000 --samples 1000000 --rate 200000
```

Run the formal checks separately.

```bash
scripts/install_formal.sh
cmake --build --preset release --target verify
```

The installer writes only to `build/deps` and requires Linux x86-64, curl, and Java. The `verify` target runs TLAPS, TLC, deterministic C++ trace replay, and negative controls. The release preset includes driver shutdown and failure traces. The core preset skips the C++ driver fixture. To use existing installations, set `TLAPM` and `TLA2TOOLS`.

Run the independent [source proof](docs/source-proof.md) with Clang 21, Java 21 and Rocq/Coq 8.20.1. The local installer targets Ubuntu 26.04 on x86-64.

```bash
scripts/install_source.sh
cmake --build --preset release --target verify-source
```

The source theorem covers finite group executions of the deterministic core under the caller and storage contracts. It checks translations of the production C++26 functions and TLA+ definitions. The [trust boundary](docs/source-proof.md#trust-boundary) includes those translations, library contracts and ownership assumptions.

- [Protocol and application contract](docs/protocol.md) covers event lifetimes, the write path, read semantics, membership changes, recovery, and backpressure.
- [Formal verification](docs/formal.md) describes the protocol theorems, [state machine refinement](docs/formal.md#state-machine-refinement), bounded exploration and finite trace checks.
- [I/O and integration tests](docs/io.md) explains how to run the process tests, configure EFA and SPDK, and verify the drivers with a loopback target and PCI disabled.
- [Performance results and reproduction](docs/performance.md) separates submission latency, arrival latency, throughput, overload, and fault injection. The local measurements do not cover physical EFA hardware or power cuts.

The optional comparison fixtures use `../raft` and `../NuRaft`. Ramune builds independently of both projects.

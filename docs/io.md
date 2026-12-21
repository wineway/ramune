# I/O, recovery, and hardware testing

## Local integration

To run libfabric transport with the file WAL, install the libfabric development package and pkg-config. CMake requires libfabric 1.18 or later. The TCP RDM tests ran with 2.1.0. The process harness requires Python 3.

```bash
cmake -S . -B build/tcp -G Ninja -DCMAKE_BUILD_TYPE=Release -DRAMUNE_FABRIC=ON
cmake --build build/tcp -j 4
ctest --test-dir build/tcp --output-on-failure
python3 scripts/cluster.py build/tcp/ramune_node
```

[cluster.py](../scripts/cluster.py) starts separate processes in a temporary directory. Nodes 1 and 2 serve requests first. Node 3 catches up using a fragmented snapshot. The harness then changes the voter set from nodes 1, 2, and 3 to nodes 1, 3, and 4. It kills the leader, submits another update, kills the whole group, restarts it, and checks the recovered state with ReadIndex.

Before the second group-wide shutdown, the harness uses `hold-writes` to prevent the leader from submitting new WAL writes to the file device. It verifies that both followers have persisted the command and the client has received the application result. On restart, it first checks that the former leader's media lack the last entry. The group then recovers a consistent state from the other two replicas.

The process test tool `ramune_node ID WAL create|recover tcp|efa [election_us]` prints its endpoint address in hexadecimal on the first line. Its standard input is a trusted control channel.

| Command | Action |
| --- | --- |
| `peer ID ADDRESS` | Configure a route to a peer. |
| `campaign` | Start an election. |
| `add SLOT VALUE` and `read SLOT` | Update or read a counter. |
| `snapshot` | Create a snapshot. |
| `change MASK` | Start a membership change. |
| `status` | Report replica progress. |
| `hold-writes` and `resume-writes` | Pause or resume WAL submissions for fault injection. |
| `quit` | Shut down cleanly. |

The file device locks the file exclusively, sets its length at creation, and performs `pwrite` and `fdatasync` on a background thread. Whether a 4 KiB file write is atomic across power loss depends on the device and filesystem. Killing a process cannot establish that guarantee.

## Build SPDK and run the loopback tests

Install the SPDK and DPDK build prerequisites, including a C/C++ toolchain, Make, Meson, Ninja, pkg-config, Python, and the NUMA, UUID, AIO, and OpenSSL development packages. See the [SPDK build guide](https://spdk.io/doc/getting_started.html).

The [local build script](../scripts/build_spdk.sh) extracts the following revisions from two sibling Git repositories and builds shared libraries and `nvmf_tgt` under `build/deps/spdk`. It leaves the source repositories and device bindings untouched. Set `SPDK_SOURCE` and `DPDK_SOURCE` to use other local repositories.

| Repository | Revision |
| --- | --- |
| [SPDK](https://github.com/spdk/spdk) | `5e718baec525c8da03c4469cf1d55464fc580927` |
| [DPDK](https://github.com/DPDK/dpdk) | `93ecf13ac97335e8afe81b57a36cc43f87669259` |

```bash
scripts/build_spdk.sh
source scripts/spdk_env.sh
cmake --preset io
cmake --build --preset io -j 4
ctest --preset io
cmake --build --preset io --target check-spdk-loopback
```

To use another SPDK build tree, export `RAMUNE_SPDK_DIR` before sourcing the environment script and pass `-DRAMUNE_SPDK_DIR="$RAMUNE_SPDK_DIR"` to CMake. If you use installed shared libraries, set the pkg-config and runtime library paths so they resolve `spdk_nvme`, `spdk_env_dpdk`, and `spdk_syslibs`. The loopback tests also need the RPC scripts and target executable from the SPDK tree.

The `check-spdk-loopback` target runs both scripts below. They require Python 3.11 or later and at least four available CPUs. The target listens only on loopback and starts with `--no-pci --no-huge`. All namespaces use temporary memory inside the target process.

```bash
python3 scripts/test_nvme.py
python3 scripts/io_bench.py --workload book --orders 100000 --mib 320 \
  --samples 25000 --rate 50000 --no-inject --fabric-depth 64 --nvme-depth 16
```

The first test uses separate creation and recovery processes to check multi-block batches and durable votes. The second starts three replicas with separate namespaces. Each uses libfabric TCP, SPDK NVMe/TCP, the WAL codecs, and mazesoba. The harness compares the three snapshot CRCs at the end of the run, then reopens all replicas twice by default. On each recovery it checks every application command in the WAL, runs an election, and compares the replayed application snapshots. Set `--recoveries` to a value from 1 to 31. Each recovery consumes one no-op slot. All data disappears when the target process exits.

## Device and WAL contract

[block_device](../include/ramune/storage/device.hpp) expresses offsets and lengths in bytes. Both must be aligned to logical blocks. Startup uses synchronous reads and writes. During operation, `try_write` returns `accepted`, `busy`, or `failed`. The device can borrow a write buffer until completion and must return the original tag. When the device is busy, the caller keeps the request queued and retries while polling. A successful completion guarantees that the written bytes remain readable after power loss. Each queue has one owning thread. Drain or reliably fence all DMA before releasing resources.

The [journal](../include/ramune/storage/journal.hpp) uses two publication roots and two data banks in an exclusive extent. Each root record and each batch descriptor occupies one logical block. Numeric fields use little-endian encoding. CRC32 detects transmission and storage errors. The persistent format has no online upgrade protocol.

1. **Open the extent.** `create` checks that the entire required extent is zero before writing anything. It rejects residual data. `recover` validates both roots, identity, geometry, checksums, and consecutive sequence numbers. The only valid single-root state occurs if power fails during initial creation after the first root is written. Recovery stops if it cannot determine the correct version.
2. **Append a batch.** A batch that fits in a descriptor block takes one write. For a larger batch, the journal persists the entire body before publishing its descriptor. Batches may complete out of order. Cumulative acknowledgments advance only across contiguous valid writes.
3. **Publish a change.** Term and vote changes drain earlier writes and update alternating roots. Truncation, snapshot installation, and checkpoint publication write the full image and retained suffix to the other bank, then switch the root. A partially written image must leave the published version intact.
4. **Recover the prefix.** On open, the journal reads the image from the newest root and follows consecutive records by generation and index. It can recover durable writes whose completions were never delivered. It ignores orphaned records beyond the first gap. Before accepting new writes, it switches generations so that filling a gap cannot revive old records. This is why `recover` requires write access.
5. **Expose recovered state.** `opened()` returns the recovered state only while the journal is idle and healthy. After a failure, fence the replica and reopen the journal to determine what reached the media.

Use `journal<Device>::required_bytes(opts, block_size)` for the exact size. The logical block size must be a power of two from 512 through 65,536 bytes. In the formula below, B is the block size, C is `capacity`, A is `batch`, S is `snapshot_limit`, and `round` rounds up to a whole block. The maximum encoded entry size is 283 bytes.

```text
image  = round(64 + S + 283*C)
stride = B + round(283*A)
bytes  = 2*B + 2*(image + C*stride)
```

Fixed slots avoid allocation and scanning on the hot path at the cost of additional reserved space. Startup touches memory pages in advance. Recovery reads the valid suffix and writes a new image. A background shard can reconstruct the application snapshot, but final image encoding, CRC computation, draining, and publication still take time on the owner. Measure tail latency separately for large snapshots and long-running workloads.

## AWS EFA and SPDK PCIe

Before deployment, check the [AWS EFA setup requirements](https://docs.aws.amazon.com/AWSEC2/latest/UserGuide/efa-start.html) and [libfabric EFA provider constraints](https://ofiwg.github.io/libfabric/main/man/fi_efa.7.html). Run `fi_info -p efa -t FI_EP_RDM` to confirm the target domain and fabric. Place the three nodes in independent failure domains on a restricted, trusted network. Use the hardware topology to place shards, device queues, and buffers on appropriate NUMA nodes.

The [transport](../src/fabric.cpp) requests `FI_EP_RDM` and `FI_MSG` and polls the completion queue (CQ) on the owning thread. Both `efa` and `efa-direct` use the `efa` provider. The latter selects the `efa-direct` fabric by name. The benchmark fails if the requested provider is unavailable. It never silently falls back to TCP. The protocol tolerates reordering and duplication.

- The transport requests `FI_CONTEXT2` and registers the send and receive pool once when `FI_MR_LOCAL` is required. A send completion releases a local buffer. A remote Raft ACK supplies evidence of durability.
- On supported libfabric versions, the transport queries `FI_OPT_MAX_MSG_SIZE` and `FI_OPT_INJECT_MSG_SIZE` on the open endpoint and applies the tighter of the endpoint and local limits. The device MTU limits `FI_MSG` on `efa-direct`. Choose `--batch` so that `128 + 283*batch` fits in one negotiated packet.
- The transport treats `-FI_EAGAIN` or a lack of free slots as a failed send. Raft heartbeats and retries handle recovery. You can disable `fi_inject` explicitly. Each poll advances a bounded number of snapshot fragments. The receiver reassembles them by sender, group, term, snapshot boundary, and offset. All peers need the same effective packet size. Fence the old instance and drain outstanding sends before replacing an address.
- `leader_fabric` reports the negotiated provider, fabric, domain, memory registration status, message and injection limits, sends, completions, backpressure, errors, and fragments. `leader_nvme` reports block size, write count, bytes written, queue-busy events, and failures during measurement. In distributed runs these counters cover the leader only.

The [SPDK driver](../src/nvme.cpp) uses an explicit namespace and LBA range, owns one queue pair, and uses a preallocated DMA pool. All writes carry FORCE UNIT ACCESS (FUA). The queue owner polls I/O completions. The host application must also poll controller admin completions. The design relies on the device honoring FUA and providing single-logical-block atomicity across power loss. Larger writes persist the full body before a final single-block publication. The driver supports namespaces without additional metadata. See the [SPDK NVMe documentation](https://spdk.io/doc/nvme.html).

**Media lifetime limits the durability guarantee.** The [AWS instance store lifetime guide](https://docs.aws.amazon.com/AWSEC2/latest/UserGuide/instance-store-lifetime.html) distinguishes rebooting an instance from stopping, hibernating, or terminating it. Those last three operations lose instance store data. If the failure model includes stopping or replacing the entire group, local instance store alone cannot preserve every acknowledged command. Use media with the required lifetime on a commit quorum and test those failures on the actual hardware.

### Benchmark separate nodes

**Both `create` and `recover` in `ramune_io_bench` write to the device.** Run only on authorized, isolated test extents with no filesystem or other users. Never use the system disk. The tool leaves device unbinding, formatting, partitioning, huge page configuration, and cloud provisioning to the operator.

Set the variables below for each node's authorized extent. `FIRST_LBA` and `LBA_COUNT` are in logical blocks of that namespace. `TRID` is an SPDK transport ID for one explicit PCI address, such as `trtype:PCIe traddr:<BDF>`. The tool limits PCI discovery to that address and accepts NVMe/TCP connections only on loopback.

```bash
source scripts/spdk_env.sh
taskset -c "$CPU" build/io/ramune_io_bench "$ID" "$MODE" "$TRID" \
  "$NSID" "$FIRST_LBA" "$LBA_COUNT" \
  --transport efa --domain "$EFA_DOMAIN" --api apply --workload book --orders 100000 \
  --samples 1000000 --warmup 50000 --rate 200000 --batch 16 --window 256 \
  --pipeline 8 --fabric-depth 128 --nvme-depth 64
```

1. Run one process per host with IDs 1, 2, and 3. Set `MODE` to `create` on the first run. Use identical submission API, workload, warmup, sample count, initial order count, batch size, and format settings. Check the capacity formula before first use. The benchmark sets C to `max(samples+warmup+32, window)` and S to `25*orders+8192`, or 8192 for the null state machine.
2. Each process prints `address HEX`. Write two lines of `PEER_ID HEX` to each process's standard input, one from each of the other nodes. Treat the address as opaque bytes. Wait for all three processes to print `ready`. Address exchange provides no authentication.
3. Send `go` to nodes 3, 2, and 1 in that order. Node 1 starts an election. Wait for node 1's JSON report and a `checksum N` line from each process. Compare the checksums and send `quit` to all three. With `--api apply` the submission latency ends when the caller receives the decoded result. See the [measurement guide](performance.md#choosing-a-submission-api) for other completion points. The control thread sorts samples outside the measurement window.
4. Switch `MODE` to `recover` with exactly the same workload and extents. Exchange addresses again and start the run. Recovery rebuilds the initial orders from the same parameters and replays the retained suffix after confirmation in a new term. It submits no new application commands. Check that all six checksums from creation and recovery agree. Use fresh, blank extents for each new benchmark.
5. Compare `--transport efa`, `--transport efa-direct`, `--no-inject`, `--packet-size`, `--fabric-depth`, `--nvme-depth`, `--net-budget`, and `--io-budget`. Inspect the actual negotiated settings in the JSON report. Loopback runs validate integration and recovery only.

For hardware acceptance, have an independent observer record commands and indices after each successful reply. At each fault injection point, cut power, reopen the original media, run an election, issue ReadIndex, and compare canonical application snapshots. Identify replies backed by a quorum of just the two followers. The project has yet to run this acceptance test on AWS EFA or physical PCIe drives.

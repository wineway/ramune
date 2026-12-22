# Runtime integration

## Shard-local completion in okonomiyaki

Ramune can keep a structured request and its result in the suspended task.
The public okonomiyaki API currently requires a separate `rt::promise<void>`
and `rt::future<void>` to wake that task. The promise owns shared state even
when its producer and consumer run on the same shard. A batch shares one signal.

- [ ] Add a single-consumer, one-shot, shard-local event to okonomiyaki.
  Allow `rt::task` to await it through a supported suspension point. Keep
  its state in the caller's frame and avoid a separate shared allocation.
- [ ] Preserve readiness when signalled before suspension. For a suspended
  consumer, enqueue exactly once on the owning shard. Running a continuation
  inline inside a Raft transition would allow reentrant writes.
- [ ] Define lifetime and shutdown rules for suspension, queued resumption,
  detachment and draining. Account for suspended work and respect frame-stack
  ownership, profiling and `when_all`. Test both a normal completion and
  cancellation while the continuation is queued.
- [ ] Switch the structured wait in Ramune to that public event. Keep the
  independent future returned by `submit`. Avoid direct access to dispatcher
  internals, custom task specializations and polling loops.
- [ ] Compare allocations, throughput and submission-to-result P99.9 for
  single commands and batches on three replicas. Exercise timeout, leader
  loss, stale term/index, dropped tasks, shutdown and adapter failure with
  the existing reference implementation.

## Discharge the source proof assumptions

- [ ] Prove that the [driver](include/ramune/detail/driver.hpp) implements
  the [core caller contract](docs/protocol.md#driving-the-core-directly).
  Include view lifetimes, application completion, restore before ACK,
  one submission per emitted write, cancellation and shutdown.
- [ ] Prove that the [journal](include/ramune/storage/journal.hpp) implements
  the [storage transitions](formal/source/Channel.v) under the device contract.
  Cover generation switches, torn bodies, fencing and recovery after gaps.
  See the [core proof boundary](docs/source-proof.md#trust-boundary).

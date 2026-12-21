# Protocol and application contract

## Ownership and failure model

Each `group` represents one replica. The log follows the prefix rules in the [Raft paper](https://raft.github.io/raft.pdf). Membership changes use joint consensus. [Ongaro’s dissertation](https://web.stanford.edu/~ouster/cgi-bin/papers/OngaroPhD.pdf) describes the basis for the read barrier. Ramune tracks writes reaching the device, durability notifications, and state machine progress separately.

- **Shard ownership.** One okonomiyaki shard owns the local `group`, `core`, state machine, device queues, and pending requests. Route work from other shards through `scheduler::submit`. Access the state machine and call `inspect()` only on the owning shard.
- **Group identity.** Set `options.group` to the same fixed, nonzero value on every replica. Node IDs range from 1 to 64. `bit(i)` selects bit `i-1`. Every node, including a new learner, must start with the same membership configuration and deterministic application state. The default mask of 7 selects nodes 1, 2, and 3.
- **Voting history.** Each ID has one durable voting history. Fence old processes and DMA before reopening a replica. Choose an `incarnation` distinct from any that could still produce callbacks. If a node loses its media, rejoin it as a learner under a new ID. Never reuse a voting identity on a blank disk. Bind routes to authenticated peers. The examples use a standard-input control channel intended for trusted environments.
- **Failures and progress.** The protocol allows lost, delayed, reordered, and duplicate messages, process crashes, and simultaneous power loss across the group. The original media must retain all writes acknowledged as durable. The model assumes non-Byzantine nodes, devices that honor the storage contract, and detectable encoding corruption. Progress requires an eventually reachable quorum, continued polling, sufficient log space, and timely I/O completion. Reads do not depend on leases.
- **Persistent format.** The WAL root records `options.capacity`, `batch`, `snapshot_limit`, the initial membership, group ID, and node ID. These values must match when reopening a replica. Peers must agree on compatible frame sizes, batch limits, application encodings, snapshot formats, and capacity limits. Logical indices and terms start at 1. Zero denotes an absent record. Runtime counters must never wrap.

## From submission to the application result

`core::step(event, effects&)` performs a deterministic local state transition. The positions returned by `inspect()` have the following meanings.

| Field | Meaning |
| --- | --- |
| `last` | End of the current logical log |
| `durable` | Largest contiguous prefix for which the core has received durability notifications |
| `commit` | Highest index this replica knows to be committed |
| `applied` | Highest index the local state machine has finished applying |
| `snapshot` | Index of the published snapshot |

Every replica maintains both invariants.

```text
snapshot <= applied <= commit <= last
snapshot <= durable <= last
```

On the leader, either `commit` or `durable` can be ahead. A restart resets the volatile local `commit` and `applied` positions to the published snapshot index. The globally committed history survives.

| Step | Action | Rule |
| --- | --- | --- |
| 1 | Submit a batch | The state machine checks command formats. The leader reserves consecutive indices. The driver records each destination before dispatching I/O. |
| 2 | Submit the local WAL write and send AppendEntries | For ordinary entries the leader can send after submitting the write, while the local device is still working. |
| 3 | A follower sends an ACK | The preceding index and term match, and the log is durably contiguous through the request endpoint. |
| 4 | Compute the quorum position | The leader counts its own `durable` position and each peer’s cumulative ACKs matched by term and sequence number. |
| 5 | Advance commitment and apply a bounded span | The direct commit point must belong to the current term. Earlier terms commit indirectly as part of the prefix. |
| 6 | Return application results | Once `executed` reports completion of the whole span, the driver delivers results in index order and signals each completed task or future. |

Suppose the durable positions are `[40, 43, 42]`, with the leader first, and index 42 belongs to the current term. The leader can commit and apply through 42 and return the results. Its local snapshot can advance only to 40. If all three machines lose volatile memory, a candidate still needs durable votes from a majority. A candidate missing the committed prefix cannot win a subsequent election. Once a new leader commits a no-op in its own term, it can confirm and replay the retained suffix.

The three-replica path takes the median of the three positions. For a general voter set of size `n`, take the value at zero-based offset `floor((n-1)/2)` in ascending order. A joint configuration computes both quorum positions independently and uses the smaller one.

One ACK can cover an entire matching prefix when consecutive entries such as 12 and 13 become durable together. Completions beyond a gap wait until the gap closes. An ACK cannot increase the match position if the request was canceled, the term or sequence number is wrong, or the endpoint differs from the one sent.

A follower receiving a shorter duplicate request can acknowledge only through that request’s endpoint. It keeps any longer matching suffix. If the follower has compacted the probed position, its rejection includes the snapshot boundary term and the next index. The leader can verify the boundary and skip redundant retries. Increasing `match_index` still requires a replication ACK tied to a sequence number.

## Reading the state transitions

[Each step](../include/ramune/core.hpp) consumes one event and produces one set of effects. Leadership, storage and membership can advance independently. A leader can therefore process a replication ACK during an ordinary local append.

| Decision | Where to look | Transition rule |
| --- | --- | --- |
| Incoming RPC | [Role and RPC table](../src/messages.cpp) | Validate the envelope, process its term, then use the resulting role's column. Pre-votes carry advisory terms. A higher real term always selects the follower column. |
| Election | [Election handlers](../src/core.cpp) | A timeout starts a pre-vote. A preliminary quorum starts a campaign. A candidate counts its own vote and solicits votes only after persistence. A quorum elects the leader. |
| Follower log | [Append plan](../src/replication.cpp) | Check the prefix and suffix before choosing rejection, a duplicate, extension or replacement. Both new and duplicate entries require durable coverage before an ACK. |
| Exclusive storage | [Write barrier](../include/ramune/detail/barrier.hpp) | A term or vote change goes from `open` to `draining` to `submitted`. Exclusive writes on a drained log start at `submitted`. Only a successful matching completion reopens the barrier and releases a deferred reply. |
| Membership | [Membership phases](../src/core.cpp) | The leader tracks learner catch-up and draining locally. The latest logged configuration and its commit status determine the joint and final phases, including after recovery. |

A pre-candidate still reports `role::follower` through `inspect()`. Use `pre_electing()` to distinguish it. While an exclusive barrier is closed, the core accepts only `persisted`, `executed` and `abort_read`. A failed replica rejects every event.

The [driver](../include/ramune/detail/driver.hpp) installs a restored image before sending its ACK. It submits writes, sends messages, updates election timers and then [settles requests](../include/ramune/detail/pending.hpp). A final configuration can remove the leader in the same step that completes a membership request. That request resolves before the remaining leadership-dependent requests become uncertain.

| Driver phase | New request | Device completions | Next event |
| --- | --- | --- | --- |
| `serving` | Check admission | Advance the protocol | Stop starts draining. An adapter or protocol failure enters `failed`. |
| `failed` | `failed` | Discard | Stop enters `draining_failed`. |
| `draining` | `closed` | Discard | An adapter failure enters `draining_failed`. |
| `draining_failed` | `failed` | Discard | The failure remains visible through shutdown. |

Both draining phases finish `close()` when the device becomes idle. A failed group still needs `stop()` or `close()` to enter a draining phase.

## Application API

Use [group.hpp](../include/ramune/group.hpp) on the owning shard. [matching.cpp](../examples/matching.cpp) shows how to register a group with a [shard](../include/ramune/shard.hpp) and run a client coroutine. The transport, storage and state machine must outlive the group. Finish the group's tasks and drain its I/O before releasing those objects.

| Call | Contract |
| --- | --- |
| `apply(input, until)` | A lazy `rt::task<reply_type>` takes the command by value and starts on await. It returns after application or a terminal error. |
| `submit(input, until)` | Consumes the command now and returns an independent `rt::future<reply_type>`. The future may cross shards. |
| `apply_batch(input, replies, until)` | A lazy `rt::task<status>` borrows both spans until it returns. See the batch contract below. |
| `propose(bytes, mode, until)` | Eager `rt::future<result>`. The default is `wait_for::applied`. With `wait_for::committed` the output is empty. |
| `propose_batch(values, sinks, mode, until)` | Eager byte submission with one borrowed sink per command. Omit the sinks and mode to submit without waiting. |
| `read_index(until)` | Allows one active read round per group. On success, read local state on the owning shard. |
| `reconfigure(mask, until)` | Allows one active change per group. Success means the final configuration has committed. |
| `checkpoint(prepared, until)` | Publishes an immutable image prepared from the same replica and log base. |
| `cancel(position)` | Resolves one matching write with `unknown`. The log entry remains. |
| `campaign()` | Starts an immediate election for bootstrap or controlled tests. Normal timeouts trigger pre-voting. |
| `poll(budget)` | Processes expirations, up to `budget` device completions, one bounded application span, and timers that are due. |
| `stop()` / `close()` | Stop admission and resolve outstanding requests with `unknown`. Keep polling until `drained()`. |

### How a task owns a write

1. Calling `apply` places a copy or a moved command in the child task. Destroying the task before starting it has no effect on Raft. The deadline is checked when the task runs.
2. On the owner, the [driver](../include/ramune/detail/driver.hpp) validates and encodes the command. A synchronous `core::step` decides admission. A rejected request has no log position. For an accepted write, the driver records a reference to the suspended operation before submitting storage or network effects. A synchronous adapter failure at this point can already produce `unknown`.
3. The coroutine frame holds the result, the number of outstanding replies, and the wakeup signal. The bounded [request registry](../include/ramune/detail/pending.hpp) routes completions by term and index. Each slot is released before publication. Unwinding a task detaches its remaining references and leaves reused slots alone.
4. When the final reply arrives, one `rt::promise<void>` wakes the task through okonomiyaki's public future API. The scheduler resumes the caller on the owning shard. The [runtime TODO](../TODO.md) covers removing the separate shared state for this local signal.

Use `submit` to start several commands before awaiting any of them. The independent future owns the result even if the submitting scope has returned. Abandoning the future never retracts an admitted entry. If cancellation is needed, ask `submit` to fill a `log_position` during admission. The position contains the entry's `term_id` and `log_index`. A rejection clears the position. `cancel` returns false for an empty position, a different term, a reused slot, or a request that already completed.

```cpp
ramune::log_position position;
auto pending = orders.submit(offer, position, until);
if (client_disconnected)
    (void)orders.cancel(position);
auto reply = co_await std::move(pending);
```

### Batch and result lifetimes

For `apply_batch`, use equally sized, nonempty spans of at most `options.batch` entries. Keep the input stable and reserve exclusive access to the outputs through the await. The group admits all commands together or leaves the reply array untouched. After admission the task returns `status::ok` once every output is settled. Individual commands can have different outcomes. For example, one command can apply before a timeout resolves the remaining positions with `unknown`. If a result decoder throws, the task propagates the exception after all registrations have been released.

```cpp
std::array<book::command, 2> input{offer, bid};
std::array<ramune::application_reply<book::apply_result>, 2> replies;
const auto admission = co_await orders.apply_batch(input, replies, until);
if (admission == ramune::status::ok) {
    for (const auto& reply : replies) {
        // Check reply.result before consuming the book's apply_result.
    }
}
```

For the direct `propose_batch` API, a return value of `ok` means admission. Command bytes are consumed synchronously. Pass `std::span{sinks}` with one callable per command. Each sink must stay alive through its single invocation with `const ramune::result&`, which can occur before submission returns on adapter failure. Copy any result data needed later. Sinks must be `noexcept`, nonblocking and non-reentrant. A rejected batch calls no sinks.

A machine without a codec uses `ramune::command` and `ramune::result`. Read the framework status from `code`, the application bytes from `value`, and the position from `position()`. A typed machine uses `application_reply<T>` with a `position` and `std::expected<T, status> result`. An applied order that the book rejects still has a value. Applications handle retries and deduplication.

| Status | Meaning |
| --- | --- |
| `ok` | The requested wait condition was met, or the batch was admitted. |
| `busy` | A full window, barrier, read round, membership change, pending snapshot, or expired admission deadline prevented admission. |
| `invalid` | The format, target configuration, index, or operation preconditions were invalid. |
| `not_leader` | A non-leader rejected the request. Treat `inspect().leader` as a hint. |
| `unknown` | The request was admitted but its outcome is uncertain. It may already have committed or may commit later. |
| `failed` | The replica has stopped serving after a local failure. Fence it, investigate, and recover. |
| `closed` | Shutdown has begun. |

A replaceable `clock_source` returns an absolute `ramune::deadline`, an alias for `std::chrono::steady_clock::time_point`. The default `no_deadline` allows an indefinite wait. Polling processes expirations. A missing reply leaves open the possibility that the command executed.

### Migrating existing clients

- Use `std::chrono::steady_clock::now() + 5ms` with `std::chrono_literals` for an absolute deadline. Set `timing::heartbeat` and `timing::election` with chrono durations. Fake clocks return time points.
- Replace numeric cancellation with a `log_position`. Trade sinks now accept a `log_index` and a fill. Use `.value` at an integer boundary.
- Replace `completion` records with a span of callable objects, or omit that argument to skip replies. Use `apply` for a local coroutine and `submit` for an independently owned result.
- Use the concepts in [services.hpp](../include/ramune/services.hpp). The canonical backend headers live under `ramune/transport/`, `ramune/storage/`, and `ramune/adapters/`. The former top-level backend paths forward to them. Wire messages, WAL records, and snapshot formats retain their existing encodings.

### Driving the core directly

When using [core.hpp](../include/ramune/core.hpp), consume or copy borrowed spans before the next transition. Submit each valid `effects.io` exactly once and return `persisted` with the original `ticket{incarnation, serial, first}`. A restore from `effects.restore` must succeed before you send the associated replies. Keep input storage separate from any output container that the next transition will reset.

Apply each `effects.apply` span once, in order, and report its exact endpoint with `executed{through}`. If application is deferred across other transitions, call `core::pending_application()` to borrow that range again. It retains the original endpoint even if commitment has advanced further. The next `step` invalidates the new view too. An empty range has both `first` and `last()` equal to zero.

## Reads, membership, and recovery

**ReadIndex.** The leader must have committed an entry in its current term. It captures the commit index at invocation as the barrier and starts a fresh probe round. Confirmations are tied to the leadership term, round, and configuration. The read completes only once a quorum has confirmed the round and local application has reached the barrier. A leadership or configuration change invalidates an outstanding read. Each barrier authorizes a single read.

**Membership changes.** New nodes first join as learners and catch up to the log tip recorded when the change began. Once `joint(A,B)` enters the log, both commits and elections require separate majorities of A and B. Only after the joint entry commits may the leader append `final(B)`, at which point B governs the quorum. Each node uses the latest configuration in its local log or snapshot and recomputes it when replacing a conflicting suffix.

A removed leader steps down when the final configuration commits. After a power failure, a removed member might hold the only copy of an unconfirmed final configuration. It can request a majority of B’s votes, replicate a current-term no-op, and complete the transition. Its own vote does not count toward B, and it cannot serve client reads or writes.

**Elections.** A timeout starts a pre-vote. A healthy leader and nodes that recently received valid leader messages suppress pre-votes. Pre-voting leaves the persistent term and vote unchanged. An actual candidate persists its term and self-vote before sending RequestVote. A voter delays all sends that depend on a grant until that grant is durable. Term changes, conflict replacement, configuration changes, and snapshot publication must fence in-flight operations that could write to old locations.

## Checkpoints and capacity

A [checkpoint_job](../include/ramune/checkpoint.hpp) selects `min(applied, durable)` and records the term and membership configuration at that index. A typical caller copies the suffix incrementally, builds the image on a spare shard, and publishes it on the owner.

```cpp
ramune::checkpoint_job job(group.protocol());
while (!job.copy(group.protocol(), 64))
    co_await ramune::rt::this_shard::yield();
auto prepared = co_await std::move(job).offload(scheduler, spare_shard, make_shadow);
auto publication = co_await group.checkpoint(prepared, deadline);
```

`make_shadow` must construct an independent state machine with the same configuration, initial application state, and snapshot format. Disable external side effects on the shadow. The background job restores the previous snapshot, then replays the captured suffix. Discard the job if the log base changes during the copy.

Once publication is queued, the driver pauses ordinary writes, drains the device, and persists the image and its publication record. A snapshot already submitted to the device may take effect after the requesting task times out. For incoming snapshots, `prepare_restore` and `activate_restore` allow a two-stage restore. The mazesoba adapter constructs the replacement book before publication and swaps it in afterward, avoiding a second parse.

The application schedules periodic checkpoints. Defaults are `capacity=8192`, `window=1024`, `batch=16`, `pipeline=8`, and `apply_budget=64`. Ordinary writes reserve at least two control slots, or three while new members catch up. Leave additional space based on peak command rate and worst-case checkpoint duration.

When the ring fills, admission returns `busy`. Repeated failovers can consume the remaining control slots and prevent a new no-op. Never delete log entries or reset member identities to work around capacity exhaustion. A stable suffix retained across restart can exceed the normal window. With a free log slot, a newly elected leader can still append the no-op needed to resume progress.

## Replaceable services

- `message_transport::send` must copy any data it needs to retain before returning. A return value of `false` represents packet loss. A `shard` also requires `poll(budget, receive)`, `stop()`, and `idle()`. Both control and data messages can be retried.
- `log_storage` exposes a validated, idle `opened()` state at construction. The driver then uses `submit`, `poll`, and `idle`. A failed submission or completion stops the group from serving. See the [I/O guide](io.md) for the media contract.
- `state_machine::apply(first, entries, results)` receives a contiguous span of application commands and must fill one result per command. Commands can hold up to 256 bytes and results up to 128 bytes. No-ops and membership changes consume indices but are hidden from the application. Execution must be deterministic. Implement `save`, `validate`, and `restore`. An optional `accepts(command)` checks only state-independent format rules.
- A `typed_state_machine` additionally declares `command_type` and `result_type`, plus static `encode(const command_type&)` and `decode_result(const output&)` functions. They convert between domain values and the canonical byte representation.
- [book_machine](../include/ramune/adapters/mazesoba.hpp) uses explicit fields for `encode`, `decode_result`, and snapshots. Each nonthrowing trade sink receives a `log_index` and one fill. A command may generate several fills, and callbacks may run on every replica and during replay. Applications handle client retries, order ID reuse, trade deduplication, and durable publication to external systems.

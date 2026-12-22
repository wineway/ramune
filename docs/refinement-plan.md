# C++ implementation refinement plan

**Status** — Implemented for the deterministic core under the [published trust boundary](source-proof.md#trust-boundary). The [source job](source-proof.md#reproduction) checks a restricted translation of production C++26 against resolved TLA+ definitions. The [model job](formal.md) remains independent.

| Milestone | Reproducible evidence |
| --- | --- |
| 1. Quorum | [Contracts](../formal/source/Contracts.v) checks both equivalences. The job rejects the tie and rank mutations and checks their counterexamples. See the [library contracts](source-proof.md#trust-boundary) and [BRiCk evaluation](source-proof.md#brick-pilot). |
| 2. Correspondence | [Relation](../formal/source/Relation.v), [EverySite](../formal/source/Interface.v) and [ProposalRefinement](../formal/source/RelateProposal.v) connect initial, recovered and active state. [JointTrial](../formal/source/JointTrial.v) and [ThreeReplicas](../formal/source/ThreeReplicas.v) exercise the two boundary cases. |
| 3. Local transitions | [DefinedTransition](../formal/source/Counter.v) covers every event and its continuation. [LocalInitialization](../formal/source/Initialization.v) covers local scalar accesses. See the [proof map](source-proof.md#local-proof-entry-points) for the individual obligations. |
| 4. Composition | [ExecutionRefinement](../formal/source/RunProof.v) constructs histories. [ProposalOrder](../formal/source/OfferOrder.v) traces applied data to earlier accepted calls. [SourceSafety](../formal/source/Safety.v) checks the premises and safety conclusions. The [TLAPS bridge](../formal/SourceSafety.tla) instantiates the original protocol theorem. |
| 5. Build integration | Both `core` and `release` support `verify-source`. The [report](source-proof.md#reading-the-results) binds every claim to the run's inputs and assumptions. |

The [driver and journal](../TODO.md#discharge-the-source-proof-assumptions) still need source proofs that discharge the environment contracts.

## Proof objective

For every finite execution of a group of [Ramune cores](../include/ramune/core.hpp) under the [protocol contract](protocol.md#ownership-and-failure-model), construct a history of elections, log entries, votes, acknowledgments and direct commits that satisfies [`LocalRules`](../formal/Certificates.tla). Show that the commands observed by the application agree with that history. Derive the additional premises for successful reads and recovery before claiming those guarantees from [`ProtocolSafety`](../formal/Safety.tla).

The proof should cover arbitrary event orderings and execution lengths within the implementation's ID, capacity and counter limits. The goal is safety. Progress, latency, compilation to machine code and physical device behavior are outside this claim.

**First milestone** — Prove the quorum calculation on the production C++ source. This tests the connection between the C++ and TLA+ proof tools before we invest in the full state machine.

## 1. Prove one calculation from source to specification

Start with [`bit`, `each`, `majority` and `configuration::quorum`](../include/ramune/types.hpp), then [`replication_window::quorum_index`](../include/ramune/detail/replication.hpp). Use [`Voters.tla`](../formal/Voters.tla) and [`Replication.tla`](../formal/Replication.tla) as the specification.

Let `ids(m)` contain node `i` exactly when bit `i - 1` is set in the 64-bit mask `m`. Let `frontier(i)` be the leader's local `durable` for itself and the recorded match for every other voter. For each valid configuration, prove both equivalences for every reply mask and every representable index `k`.

```text
family = Sets(ids(config.voters), ids(config.next))

config.quorum(replies)
    ⇔ Quorum(family, ids(replies))

quorum_index(config, self, durable).value ≥ k
    ⇔ Quorum(family, {i in ids(config.all()) | frontier(i) ≥ k})
```

- [x] Prove that iteration visits each selected ID exactly once, including ID 64. Establish valid shifts, array bounds and initialization of the range passed to the selection algorithm.
- [x] Cover one voter, the three-voter median, and the general order statistic at zero-based rank `(count - 1) / 2`. Prove the joint result using the smaller threshold. Include configurations that exclude the leader.
- [x] Record the contracts used for `std::popcount`, `std::countr_zero`, `std::minmax`, `std::clamp` and `std::nth_element`. Track any unproved library contract as a trusted assumption.
- [x] Run two negative controls on disposable source copies. Accepting a tie must fail for two voters with one reply. Selecting rank `count / 2` must fail for frontiers `[4, 9]` at `k = 9`.

### Decide whether the toolchain can support the proof

Evaluate [BRiCk and its C++ frontend](https://skylabsai.github.io/BRiCk/) with Rocq on the actual functions using the project's C++26 build flags. Start with `configuration::quorum` to exercise mask conversion without the replication window or selection algorithm. Record the source revision, transitive headers, instantiated templates, target, standard library and tool versions. Check the frontend's treatment of exceptions and builtins early. Document what the proof trusts about translation and the C++ memory model.

Use a shared mathematical definition for each cross-tool result. For the pilot, translate the small `Sets`, `Majority` and `Quorum` definitions into the source prover and check the translation against the TLA+ definitions. Extend this mechanism to later contracts. A manual transcription leaves a gap. Report it explicitly until a checked translation or equivalence proof closes it.

**Exit criterion** — A clean run checks the two contracts against the current source and rejects each mutation for the intended reason. Report any unsupported construct with a minimal reproducer. A standalone SMT proof of the median is useful arithmetic evidence. Keep the source milestone open if the verifier only accepts a handwritten replica of the function.

## 2. Define the state and event correspondence

Define a relation `R(C, H, A)` between concrete state `C`, proof-only history `H` and abstract state `A`. Include the network and storage state when composing replicas. History records facts such as the original author of a compacted entry. Recovery code has no access to it.

| Concrete state | What the relation must preserve |
| --- | --- |
| [Log ring](../include/ramune/detail/log.hpp), `base_`, `last_` | The snapshot prefix and retained slots form a logical log. A wrapped view reads the same entries as the logical range. Slot reuse clears old completion metadata. |
| `hard_`, [write barrier](../include/ramune/detail/barrier.hpp), pending writes, media | Separate the pending vote, stable vote, writes that reached media and callbacks delivered to the core. Map each full ticket to a fresh abstract identity. |
| Replication window and messages | Track the term, sender, sequence and endpoint for each request. Preserve durable evidence for each match. Keep the optimistic send cursor separate. |
| `config_`, `config_index_`, `change_` | Recover the active voter family, preceding configuration and original learner catch-up goal. |
| `commit_`, `dispatched_`, `applied_`, pending read | Track committed history, the outstanding application range and the read round's term, configuration and barrier. Allow the leader's commit to exceed local durability. |

Prove initialization from the common initial configuration. For restart, derive the new state from a reachable media image while retaining historical evidence. A structurally valid recovery input alone cannot establish that history.

For each allowed event, start from related states and prove that the concrete transition is defined, preserves the representation invariants and ends in related states. Match the observable status and [effects](../include/ramune/types.hpp) to a finite sequence of abstract actions. An internal step may leave the abstract state unchanged. Account for every emitted write, message, application span, restore and read result. Justify hiding timer resets in the safety projection.

**Exit criterion** — Check the initial relation and one complete transition through `core::step`. For an accepted ordinary proposal, show that [`issue`](../src/core.cpp) describes the newly appended range and each message produced by [`broadcast`](../src/replication.cpp) agrees with the recipient's replication cursor and the leader's log. Allow a lagging peer to receive older entries or a snapshot. Neither issuing the write nor sending an RPC supplies evidence of durability.

Keep two cases in the correspondence tests. One ACK can commit a joint configuration and start the final append in the same [`advance_leader`](../src/core.cpp) call. Also, [`AsyncRaft.Apply`](../formal/AsyncRaft.tla) jumps to the commit index while C++ can finish a shorter span. Use the indexed observation in [`Application.Apply`](../formal/Application.tla) for the latter case.

## 3. Prove the local transitions

Work through the following groups in order. For each group, check a source theorem, identify the abstract action it implements and retain a regression case that exercises the boundary.

| Source | Proof obligation | Regression case |
| --- | --- | --- |
| [`issue`, `handle(persisted)`, `complete_appends`](../src/core.cpp) | Prove [ticket discipline](../formal/BarrierProof.tla) and [contiguous durability](../formal/DiskProof.tla). Only a matching successful completion releases a deferred reply. | Complete a later batch first. Deliver a stale callback after restart with a reused serial. |
| [RPC routing and voting](../src/messages.cpp) | Prove [dispatch](../formal/Dispatch.tla) for validated messages and cover invalid envelopes. Tie each grant and self-vote to a persistent ballot. | Receive a higher-term request during an ordinary append. Replay a pre-vote from another incarnation. |
| [Follower append](../src/replication.cpp) and [snapshot installation](../src/core.cpp) | Derive the [append plan](../formal/AppendPlan.tla) from the overlap scan. Prove prefix preservation, ACK bounds and [suffix retention](../formal/Transfer.tla). | Deliver a shorter duplicate, replace a conflicting suffix and install a snapshot at a matching boundary. |
| [Replication window](../include/ramune/detail/replication.hpp) and `advance_commit` | Establish [cumulative match evidence](../formal/Replication.tla) through cancellation and reordering. Combine it with milestone 1 and the current-term check. | A delayed ACK for a canceled request cannot raise the match. Two followers can commit while the leader lags. |
| [Membership, reads and application](../src/core.cpp) | Derive the [change phases](../formal/ChangePhase.tla), invalidate obsolete reads and deliver only contiguous committed entries. | Remove the leader, change configuration during a read, and advance commit while an application span is outstanding. |

**Exit criterion** — Cover every instantiation of [`core::step`](../include/ramune/core.hpp), including `pump`, cancellation, failure and early returns. Check `handle` together with `advance`. A rejected request can still be followed by independent protocol work. Prove bounds, lifetimes and arithmetic safety on each covered path, including paths that reach assertions in debug builds.

## 4. Compose replicas and derive the history

Use the [core caller contract](protocol.md#driving-the-core-directly) and [storage contract](io.md#device-and-wal-contract) as explicit premises. Assume one owner per core, authentic messages, fresh incarnations, no counter wrap and faithful application snapshots. Consume borrowed views before the next step, submit each write exactly once and restore before sending its acknowledgment. Permit packet loss, duplication, reordering, delayed callbacks and simultaneous crashes. Separate media completion from notification.

Prove that every reachable execution prefix supplies the eight premises of [`HistoryProjection`](../formal/ConfigurationHistoryProof.tla). Use [the existing history extractor](../scripts/certificates.py) as a source of test cases. Derive the witnesses in the proof from events and media.

| Premises | Evidence to construct |
| --- | --- |
| `Shape`, `Born`, `Received` | Election order, inherited prefix and original author of each log slot, including compacted slots. |
| `Endpoints`, `DurableVotes` | Each direct commit's owner, current-term position, log tip at the decision and durable quorum under the configuration at that tip. |
| `Recorded` | Each new configuration's preceding commit certificate and the predecessor information preserved by copying. |
| `Ballots`, `Media` | Unique durable votes, candidate freshness and the retained prefix or conflicting rewrite explaining each later ballot. |

Apply `HistoryProjection` to obtain `LocalRules`. Separately prove the correspondence between each author/index pair and the exact entry bytes, following [`Audit.LogContents`](../formal/Audit.tla). Compare only the occupied payload bytes and the entry's logical fields.

Establish [`Application.Spec`](../formal/Application.tla) for observations, [`Timing`, `Ready` and `Confirmed`](../formal/ReadContract.tla) for each successful read and [`PowerSpec(d)`](../formal/PowerLoss.tla) for each direct commit. Then instantiate `ProtocolSafety`. Check that the dependency graph never assumes the safety conclusion to construct its own premises.

**Exit criterion** — A machine-checked theorem connects the production core to the stated safety properties for arbitrary execution prefixes under the listed assumptions. Publish any remaining trusted translations or library contracts with the theorem. Keep the [driver](../include/ramune/detail/driver.hpp) and [journal](../include/ramune/storage/journal.hpp) as separate follow-up proofs that discharge caller and storage assumptions.

## 5. Keep the proofs tied to the build

- [x] Add a dedicated source-proof target alongside the existing [`verify` target](../CMakeLists.txt). Keep the [reproduction commands](formal.md#reproduce-the-checks) and the existing model, replay and negative-control checks working independently.
- [x] Regenerate the proof input when source, headers, flags, specification definitions or tools change. Fail the proof job on missing obligations, stale inputs, skipped functions, timeouts, unexpected assumptions or a mutation that passes.
- [x] Report each claim with its source revision, theorem, assumptions and reproduction command. Distinguish sampled executions, bounded exploration, model proofs and source proofs in the report. Mark each milestone complete only when its stated evidence is reproducible.

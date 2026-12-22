# Formal verification and implementation checks

## Reproduce the checks

Run these commands from the repository root. The installer pins the downloads and SHA-256 digests for [TLA+ Tools 1.8.0](https://github.com/tlaplus/tlaplus/releases/tag/v1.8.0) and [TLAPS 1.5.0](https://github.com/tlaplus/tlapm/releases/tag/202210041448). The tests ran on Linux x86-64 with Java 21. To reuse installed tools, point `TLA2TOOLS` to the JAR and `TLAPM` to the `tlapm` executable.

```bash
cmake --preset release
scripts/install_formal.sh
cmake --build --preset release --target verify -j 4
```

The release target builds both C++ trace programs. The `core` preset works without Okonomiyaki and runs all TLAPS proofs and bounded models plus the protocol traces. It skips the C++ driver fixture and its five negative controls.

The independent [C++ source proof](source-proof.md) uses the same CMake presets. Install its [additional prerequisites](source-proof.md#reproduction) before running these commands.

```bash
scripts/install_source.sh
cmake --build --preset release --target verify-source
python3 scripts/verify_source.py --build build/release --check-report
```

`verify-source` regenerates the source and specification inputs, checks the proofs with Rocq/Coq and `coqchk`, rejects mutations and compares sampled production calls against extracted code. Each target runs independently. The report records which evidence the source job actually produced.

You can also run each set of checks independently.

```bash
python3 scripts/verify.py --only proofs --workers 4
python3 scripts/verify.py --only models --workers 4
cmake --build --preset release --target ramune_test_sim ramune_test_driver_trace -j 4
python3 scripts/verify.py --only traces --sim build/release/tests/ramune_test_sim \
    --driver build/release/tests/ramune_test_driver_trace
```

The [verification script](../scripts/verify.py) copies sources into `build/verification/<check-name>` to isolate caches. Each check has its own `run.log`. The script runs every module that declares a theorem directly, passing `--nofp` to TLAPM. This ensures that imported theorem declarations and cached fingerprints cannot stand in for rechecking proof bodies. Each TLC invocation can use about 2.6 GiB of heap. Failures, incomplete exploration, omitted proofs, and negative controls that fail to produce the expected rejection all yield a nonzero exit status.

## What TLAPS proves

The main theorem is `ProtocolSafety` in [Safety.tla](../formal/Safety.tla). It quantifies over arbitrary terms, successful elections, direct commit points, and logical log positions. Each voter set must be finite. The proof allows arbitrary replica counts and multiple membership changes.

| Symbol | Meaning |
| --- | --- |
| `W[c][i]` | Original author of entry `i` in the log of election winner `c`. The author and index uniquely determine the application value. Snapshots change only the storage representation. |
| `Tail[c]` | Last log index when `c` campaigned |
| `Tip[c]` | Last log index including entries that `c` appended after winning |
| `Pos[d]` | Index of direct commit `d` |
| `Cap[d]` | Log tip when the leader counted acknowledgments for `d`. It may exceed `Pos[d]`. |

The theorem assumes `LocalRules` from [Certificates.tla](../formal/Certificates.tla). A winner inherits a complete prefix from an earlier term and appends only entries from its own term. Votes are unique per voter and term and require a sufficiently up-to-date candidate log. Direct commitment requires a durable quorum for a current-term entry. The preceding configuration must already have evidence of commitment.

A voter that acknowledged a durable prefix and later votes in a higher term must still have a sufficiently recent log, unless an earlier winner initiated a conflicting rewrite. The proof rules out such a rewrite losing an acknowledged command.

| Modules | Property | Implementation |
| --- | --- | --- |
| [Quorums](../formal/Quorums.tla), [Configuration](../formal/Configuration.tla) | Strict majorities intersect. Joint consensus requires two majorities. Prior commit positions identify a voter set shared by an election and a commit, even when the initial and final configurations are disjoint. | `configuration::quorum`, `core::advance_change` |
| [History](../formal/History.tla), [Transfer](../formal/Transfer.tla) | A single inherited prefix determines the origin of each entry. The proofs cover merging at a matching term, bounding ACKs for shorter requests, and retaining suffixes during snapshot installation. | `receive_append`, `install` |
| [Elections](../formal/Elections.tla), [Agreement](../formal/Agreement.tla) | Induction over terms establishes a unique winner, leader completeness, log matching at the same term and index, compatible committed prefixes, and state machine safety. | `win`, `advance_commit`, `advance` |
| [Application](../formal/Application.tla), [AbstractRSM](../formal/AbstractRSM.tla) | Commit and observation steps refine a monotonically growing history. A restart may reset a local view to a published prefix. A faithful snapshot round trip followed by identical deterministic transitions gives identical replay results. | `apply_pending`, `checkpoint_job` |
| [Round](../formal/Round.tla), [ReadIndex](../formal/ReadIndex.tla) | Durable vote grants and fresh read rounds exclude stale replies. Under the timing and confirmation conditions in [ReadContract](../formal/ReadContract.tla), the read barrier covers every direct commit made before invocation. | `read_request`, `probe`, `confirmed` |
| [Replication](../formal/Replication.tla) | Cumulative matches retain durable evidence despite cancellations, reordering, and duplicate replies. The three-replica median requires two acknowledgments. Both must come from followers if the leader is behind. A joint configuration takes the smaller quorum threshold. | `response`, `advance_commit` |
| [Retention](../formal/Retention.tla) | A single voter's persistence, conflict replacement, and voting steps establish the media condition. Combining it with leader completeness yields retention across crashes. | Hard-state and replacement barriers |
| [PowerLoss](../formal/PowerLoss.tla) | For each direct commit, the proof tracks all acknowledging replicas. They can acknowledge at different times, and the leader can be outside the quorum. After a successful reply, every signer retains the same prefix even if no new leader is elected. | Local persistence, remote ACKs, conflict replacement, and snapshot installation |
| [DiskProof](../formal/DiskProof.tla), [PublicationProof](../formal/PublicationProof.tla) | Contiguous completion, isolation of callbacks from older generations, checkpoint bounds, switching between two roots, and selecting the published image after power loss | `persisted`, `journal::open`, `journal::stage` |
| [PendingProof](../formal/PendingProof.tla) | Each live batch signals at most once, after its last reply. Detaching a scope releases its remaining registrations while preserving unrelated slots. | [pending_requests](../include/ramune/detail/pending.hpp) |
| [PrefixSafety](../formal/PrefixSafety.tla) | Supplementary proof for one term and position in a fixed voter set | Intersection of durable acknowledgments and votes |

The verification run discharged **2,124 proof obligations across 24 modules**. [SourceSafety](../formal/SourceSafety.tla) derives `LocalRules` from the eight history premises and applies `ProtocolSafety`. The [source theorem](../formal/source/Safety.v) constructs those premises, application steps, read evidence and per-commit power histories from finite executions of the translated core. It also proves the safety conclusions in Rocq. Thread scheduling, serialization, hardware behavior, progress, real-time bounds, exactly-once delivery and application business rules remain outside the claim.

## State machine refinement

The top-level theorem depends on the history of elections and commits. The local proofs explain which implementation steps change that history and which can be hidden. For example, draining an old append can leave the abstract ballot unchanged. A matching hard-state completion can release a vote. A stale completion must leave the barrier closed if a new ticket owns it.

| Decision | Machine-checked result | C++ observation |
| --- | --- | --- |
| [RPC dispatch](../formal/DispatchProof.tla) | For validated messages, a higher real term selects the follower column. Only same-term replies reach the current candidate or leader. A pre-vote reply can start a campaign only in the matching round and incarnation with a quorum. | [ElectionTrace](../formal/ElectionTrace.tla) reconstructs votes, the pre-candidate column and the self-vote callback from [message handling](../src/messages.cpp). |
| [Append plan](../formal/AppendProof.tla) | `PlanBounds` bounds the durable cut. `ApplyPreserves` uses [Transfer](../formal/Transfer.tla) to derive a matching prefix from the overlap scan. An accepted replacement preserves committed entries. A duplicate keeps the longer suffix. | [AppendTrace](../formal/AppendTrace.tla) locates the first mismatch independently, then checks [the follower's](../src/replication.cpp) write range, rejection hint or capped ACK. |
| [Write barrier](../formal/BarrierProof.tla) | `RefinesRound` maps [Barrier](../formal/Barrier.tla) to [Round](../formal/Round.tla). `TicketDiscipline` rules out release on a stale or failed completion. `BarrierSafety` imports the one-vote and fresh-reply theorems. | [WriteTrace](../formal/WriteTrace.tla) checks the [barrier](../include/ramune/detail/barrier.hpp) against submissions, disk events, full tickets and deferred replies. |
| [Membership](../formal/MembershipProof.tla) | `MembershipRefinement` maps the six [change phases](../formal/ChangePhase.tla) to [ConfigurationLog](../formal/ConfigurationLog.tla). It preserves the predecessor commit bound and permits a quorum of remote voters. Adjacent families intersect through a shared electorate. | [ChangeTrace](../formal/ChangeTrace.tla) checks [leader decisions](../src/core.cpp) against the original learner goal, durable matches, configuration positions and admission results. |
| [Configuration history](../formal/ConfigurationHistoryProof.tla) | `HistoryProjection` derives `LocalRules` given [Recorded](../formal/ConfigurationHistory.tla) and the remaining non-configuration premises. The proof establishes `Families`, `ElectionGate` and `CommitGate` for inherited and newly authored configurations. | [Audit](../formal/Audit.tla) evaluates the local publication evidence and the resulting global gates separately. |
| [Driver](../formal/DriverProof.tla) | `DriverRefinement` projects [four phases](../formal/Driver.tla) onto [Service](../formal/Service.tla) and [Pending](../formal/Pending.tla). Stop and failure are irreversible. Later completions drain without advancing the core or publishing success. Close requires an empty queue and no registered slots. | [DriverTrace](../formal/DriverTrace.tla) instantiates the driver actions over [observations](../tests/driver_trace.cpp) from the real [driver](../include/ramune/detail/driver.hpp). |

### Projection boundaries

- **Storage.** The proof uses a fresh abstract ID for each exclusive write and counts outstanding ordinary appends. A matching successful callback requires prior media completion. Trace replay uses the actual `(incarnation, serial, first)` tuple and reconstructs gaps in the completion order. The voter proof follows one arbitrary higher-term ballot and one earlier read key. The environment supplies unique keys and authentic completion events.
- **Membership.** The model follows one retained log branch. A crash can reset local commit knowledge while historical certificates survive. The leader freezes its catch-up goal at the request's log tip. It may append data while learners catch up. Once they reach the goal, the leader waits for outstanding writes to drain. `DataAdmission` excludes another command between the last required ACK and the internal drain transition. The preceding **configuration** must be committed. Intervening ordinary entries may still lack a quorum. The same ACK may commit a joint entry and trigger a final append.
- **History.** `PublicationEvidence` requires a current-term direct commit covering the preceding configuration before the author publishes the next one. [Published](../formal/Voters.tla) expresses this bound in both projections. Copies preserve the configuration position and predecessor. A leader's direct commit positions increase when the log tip at commitment increases. These local conditions let the proof recover the author's certificate in a later leader's inherited prefix. Conflict and crash reasoning also use `Transfer`, `Retention` and `PowerLoss`.
- **Driver.** One owner handles an admitted batch and one close observer. A poll may contain several completion steps. A failure during a poll changes how the remaining completions are handled. A failed or stopping driver may resolve outstanding requests as unknown. The proof models the registration sweep as individual slot resolutions.

### Request lifetime assumptions

[Pending](../formal/Pending.tla) projects the request ring onto one finite, nonempty batch with distinct slot numbers. It treats application, cancellation, expiration, leadership loss and shutdown as competing resolutions of a term/index pair. Other operations can reuse free slots before the waiting task runs. `Resolve` removes a matching registration before signaling. `Detach` models exceptional unwinding and `Consume` models returning from a completed wait.

The proof assumes serialized access by one owner and authentic, unique keys. It establishes the abstract registration and wakeup invariants. The [C++ tests](../tests/requests.cpp) separately exercise object lifetimes, early failure, partial timeout, decoder exceptions, slot reuse and shutdown with an actual suspended task. The proof excludes memory management, scheduler implementation, and progress of a queued continuation.

### Power-loss assumptions

`PowerSpec(d)` represents each durable log as a prefix of some leader's log. Any number of replicas can change simultaneously. A replica can acknowledge only after persisting the matching prefix in that term. Replacing a longer durable suffix with a shorter one requires an actual conflict.

Power loss may erase the entire group's volatile state while leaving the media intact. A write may reach the media before its completion notification arrives. The acknowledgment set and response flag in the proof record historical facts. Recovery code has no access to these variables. Losing the original media of a majority violates the storage assumption.

## Bounded state exploration with TLC

[AsyncRaft.tla](../formal/AsyncRaft.tla) models messages at the point of successful delivery. It distinguishes volatile logs, stable prefixes, acknowledgments, commitment, application, and restart. It checks election safety, log matching, committed history, durable quorums, and read barriers. Local proofs and C++ scheduling tests cover retry details.

The table gives the number of distinct states in one complete exploration of each configuration. The configurations overlap, so the sum describes the amount of work performed.

| Configuration | Scope | Distinct states |
| --- | --- | ---: |
| Small | 3 nodes, 2 terms, 1 position | 26,534 |
| TwoSlots | 3 nodes, 2 terms, 2 positions, 2 values | 1,183,091 |
| Failover | 2 terms, one commit, reads, application, snapshots, and recovery | 260,243 |
| Change | 3 voters changing to 2, 3 positions, reads, and application | 848,399 |
| JointFailover | Common committed prefix, two overlapping two-voter sets, and leader changes | 268,474 |
| ReadChange | Common prefix with joint consensus interleaved with ReadIndex | 479,568 |
| RemovedAuthor | Only the removed member holds the final configuration. Reelection, reads, and application are enabled. | 1,237 |
| [Disk](../formal/Disk.tla) | 4 records, 3 generations, arbitrary media completion order, and stale callbacks | 8,706 |
| [Publication](../formal/Publication.tla) | 2 roots, 2 banks, maximum sequence number 6, maximum snapshot index 3 | 1,766 |
| [Pending](../formal/Pending.tla) | 2 terms, 7 positions, and a batch of 3 crossing a four-slot ring boundary | 1,655 |
| [Barrier](../formal/Barrier.cfg) | 2 terms, 2 candidates, 3 exclusive tickets and up to 2 outstanding ordinary writes | 13,997 |
| [Membership](../formal/Membership.cfg) | 3 IDs, 4 possible voter sets, 6 positions, restart and leadership changes | 31,244 |
| [Driver](../formal/Driver.cfg) | 2 terms, 3 writes, 2 batch slots, cancellation, failure and shutdown | 13,130 |
| Total | 13 configurations | 3,138,044 |

The models permit stuttering and disable deadlock checking. Bounded safety checks cannot establish liveness at every scale. `Publication` assumes atomic publication of a single-block root, complete image generations, and isolated storage banks.

The [WAL tests](../tests/wal.cpp) separately check byte encoding, CRCs, and simulated power cuts. They enumerate 16 sector combinations for a four-block log body and 32 for a five-block snapshot body. A later log record can reach the media ahead of a gap. Until a snapshot is published, the complete old image and suffix must remain recoverable. Power-loss behavior on physical devices still requires hardware testing.

## C++ execution traces

The [simulator](../tests/sim.cpp) and [test scheduler](../tests/support/cluster.hpp) separate message delivery, writes reaching the media, completion notifications, and application. Each JSONL row includes the event and status, node, term, hard state, RPC contents and origin, log, media prefix, application range, configuration and read result. The recorder also exports ticket identities, the write barrier flag, pre-election state, pending configuration and peer matches. It keeps compacted entries for comparison with the full logical prefix.

1. Run each scenario twice with the same seed and compare the outputs byte for byte.
2. [Trace.tla](../formal/Trace.tla) checks message origins, durable votes, admitted command bytes, correspondence between ACKs and requests, contiguous application, snapshot bounds, restart recovery, read rounds, and the actual durable quorum at each direct commit. Every replica holding the prefix at commit time must retain it on all later steps. The script checks that the number of TLC states equals the event count plus the initial state.
3. [certificates.py](../scripts/certificates.py) reconstructs histories from accepted same-term replies and durable images. [Audit.tla](../formal/Audit.tla) evaluates `Recorded`, `LocalRules`, `Rules` and the read assumptions used by TLAPS. This adapter starts with voters 1, 2 and 3 and supports up to 5 IDs.
4. [DriverTrace](../formal/DriverTrace.tla) checks the real driver with a single voter, a two-command batch, another queued write and a frozen clock. After the initial observation, each row expands to a control step, two slot decisions and close publication. This lets one API call resolve multiple slots. The model reads future readiness and failure status at call boundaries.

The release run replayed **3,650 protocol events across eight scenarios** and **59 driver observations across eight paths**. The latter produced 233 TLC states. These replays are separate from the bounded search totals. The checker rejected **28 negative controls**. Each altered event must fail at the expected row under the expected rule. Each corrupted certificate history must fail the named invariant. The last state in `build/verification/reject-<name>/run.log` reports `pc` and `violations` for event failures.

```bash
build/release/tests/ramune_test_sim 1 2000 34 build/transitions.jsonl transitions
build/release/tests/ramune_test_sim 1 7 6197 build/churn.jsonl churn
build/release/tests/ramune_test_driver_trace > build/driver.jsonl
build/release/tests/ramune_test_sim 30000 3000 1
build/release/tests/ramune_test_sim 100000 7 1 - churn
```

Simulator arguments specify the number of seeds, event budget or membership-change rounds, first seed, output file and scenario. The replay scenarios are `remote`, `transitions`, `pipeline`, `membership`, `retire`, `compacted`, `random` and `churn`.

The `transitions` scenario reuses a serial across restart, defers a higher-term vote behind a remote-only commit, replaces a divergent entry, exercises catch-up and draining, starts a configuration after uncommitted data, and publishes a checkpoint during a pre-vote.

Random scheduling exercises packet loss, duplication, reordering, power failures, truncation, snapshots, delayed callbacks, and leader changes. Membership tests also move between disjoint voter sets. Once faults stop, the simulator uses the timeout-driven pre-vote path to check whether progress resumes. Trace replay, randomized testing, and TLAPS each provide independent coverage.

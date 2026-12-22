# C++ source proof

The main result is [`Interface.source_checked`](../formal/source/Interface.v).
For every finite execution of the deterministic Raft core from a common
configuration, it constructs a history of elections, votes, entries, direct
commits, reads, application observations and media states. The result applies
to arbitrary event orders and lengths within the [caller, storage and translation
assumptions](#trust-boundary). There is no seed, search depth, fixed three-node
topology or limit on the number of elections in the proof.

Read [`Safety.history_safety`](../formal/source/Safety.v) for the conclusions.
Two applications at the same index see the same logical entry. Each data
entry comes from an earlier accepted batch, including its exact payload
and position in that batch. A successful read covers all direct commits
before its invocation. Every signer of a direct commit retains its prefix
on the surviving media, possibly in a snapshot. The leader can apply before
its local write completes.

## Reproduction

Run from the root of a Git checkout with a valid `HEAD` so the report can
identify its source revision. Use Linux x86-64, CMake 3.30 or later, Ninja,
a C++26 compiler, libstdc++ 15,
Clang 21, Python 3.11 or later and a Java 21 JDK. The local installer also needs
Bash, curl, sha256sum and dpkg-deb. It checks package hashes and extracts Coq
8.20.1, OCaml 5.4 and Zarith under `build/deps/source` on Ubuntu 26.04 amd64.
It runs the [TLA+ installer](../scripts/install_formal.sh) for SANY and the
imported TLA+ modules. The source job does not run TLAPS or TLC.

```bash
cmake --preset core
scripts/install_source.sh
cmake --build --preset core --target verify-source -j 4
python3 scripts/verify_source.py --build build/core --check-report
```

The `core` preset works without Okonomiyaki or Mazesoba. For a full checkout,
replace `core` with `release` in those commands. The proof checks both settings
of `NDEBUG` in either build. Use `RAMUNE_CLANG` to select the extraction
compiler. An existing installation can supply `COQC`, `COQCHK`, `OCAMLC`,
`OCAMLRUN`, `TLAPM` and `TLA2TOOLS`. For that setup the OCaml library directory
must contain Zarith. Run the [model checks](formal.md#reproduce-the-checks)
separately with `cmake --build --preset release --target verify`.

### Reading the results

The [verification job](../scripts/verify_source.py) starts with a new directory,
builds the translations and proof terms, rechecks them with `coqchk`, runs
negative controls and compares extracted code to C++ executions. It publishes
`build/<preset>/source-proof/report.json` only after all checks pass. A failed
proof rerun leaves no successful report at that path. The companion `--check-report`
command recomputes the inputs and checks the report and artifact digests.
Rerun `verify-source` to check the proofs themselves.

```bash
cd build/core/source-proof
python3 - <<'PY'
import json
from pathlib import Path

r = json.loads(Path("report.json").read_text())
print(r["revision"], r["input_sha256"], r["working_tree"])
print(r["reproduce"])
for claim in ["Contracts.index_checked", "Safety.SourceSafety", "Interface.source_checked"]:
    print(r["statements"][claim])
print(*r["assumptions"], sep="\n")
PY
```

| Evidence | Where to inspect it |
| --- | --- |
| Revision, compiler commands, toolchain, ABI, headers and inputs | `revision`, `working_tree`, `compilation`, `tools`, `sha256` and `input_sha256` in the report. A dirty worktree needs the input digests in addition to the Git revision. |
| Instantiated functions, symbols, templates, callbacks and assertions | `instantiations`, `functions.txt` in [formal/source](../formal/source) and the generated `*.rocq` files |
| Resolved TLA+ formulas and Rocq definitions | `sany-*.jsonl`, `Spec.v`, `LocalSpec.v`, `TraceSpec.v` |
| Checked claims | `source_proofs` and `statements` give each theorem, location, type and global axioms. Each entry shares the run's inputs, external assumptions and reproduction command. `assumptions.txt` and `kernel.txt` contain the checker output. |
| Expected proof failures | `controls` and the per-mutation `Witness.v` and `rejection.txt` |
| Finite differential comparisons | `sampled_executions`, `samples/*.trace` and `model.ml` |
| Model proofs, bounded search, C++ trace and certificate checks | The separate `verify` job writes `build/verification/<check>/run.log`. See [formal.md](formal.md). |

### Reference run

Both `core` and `release` passed on Ubuntu x86-64 with GCC 15.2,
libstdc++ 15, Clang 21.1.8, OpenJDK 21.0.12, Coq 8.20.1 and OCaml 5.4.0.
The jobs produced identical translated definitions, checked statements,
negative-control outcomes and differential traces. The input fingerprints
differ because they include the compile commands and the build directories.

| Check | Result in each preset |
| --- | --- |
| Production extraction | 109 functions in the protocol manifest, including 12 `step` instantiations. Quorum functions and comparisons have separate translations. |
| Resolved specification | 7 calculation, 36 local and 77 history and observation definitions |
| Proof checking | 227 modules, 433 named results, no global axioms reported by the independent kernel check |
| Negative controls | All nine rejected at the expected stage with checked witnesses |
| C++ differential execution | 235 constructors and 6,179 steps covering all 12 event types. The checker also rejected a corrupted trace. |

## Source and specification inputs

[Clang](../scripts/source/clang_ast.py) parses the actual three `ramune_core`
translation units and a [template instantiation unit](../formal/source/probes/steps.cpp)
using the CMake compilation database. The extractor resolves symbols, checks
the record and enum layouts, verifies the manifest and rejects missing callees
and unsupported constructs. It emits these files from the instantiated AST.

* `Cpp.v` contains the [quorum calculations](../scripts/source/quorum.py),
  including the closure in `quorum_index` and the loop in `each`.
  [PilotSafety](../formal/source/PilotSafety.v) proves the generated `ok_`
  predicates for the evaluated branches, iterations, promotions, shift,
  initialized array reads and rank. The frontend checks the operand widths.
* `Layout.v` and `Comparisons.v` contain values, field operations and record
  comparisons, including the occupied-byte comparison.
* `Source.v` contains the [lowered functions](../scripts/source/lower.py).
  For each function, `src_` returns the result and mutated references,
  `req_` states its definedness conditions and `ticks_` checks serial increments
  on the path taken. A failed loop bound, invalid access, failed assertion,
  exception or unreachable branch has a false definedness condition. The
  generated value must agree across the two assertion modes. The extractor
  also lowers the debug AST with only side-effect-free assertions removed.
  This produces `Erased.release`, which must match `Source.release` byte
  for byte, including every remaining definedness and counter obligation.
* `Source.v` also records [accesses to local scalars](../scripts/source/initialization.py)
  declared without an initializer. The four `ci` locals can bind to the
  output reference of `config_at`. Its projection checks the write on every
  return, including a match inside the scan. The fifth local, `through`,
  receives the snapshot or append endpoint before `replication_.sent`.
  [AssignmentSound](../formal/source/Access.v) covers every prefix of
  every branch and loop path. [LocalInitialization](../formal/source/Initialization.v)
  applies it to the generated accesses. This justifies an unobserved
  placeholder in the value translation without adding stores to the C++.

[SANY](../scripts/source/SanyDefinitions.java) resolves operator bodies, parameters
and module origins. [The calculation translator](../scripts/source/tla.py) reads
the trees for quorum and local actions. [The history translator](../scripts/source/history.py)
reads the history predicates, local disk and ticket rules, observation and
power actions, and temporal formulas. The job fails on unsupported trees.
No extracted trace supplies a hypothesis of the source proof.

The [interpretation](../formal/source/TraceData.v) uses natural numbers,
one-based logical positions and finite lists. Mask carriers have no duplicate
IDs. Set membership ignores the order of elements. A repeated electorate
does not change universal quantification. An application view is a function
on the 64 possible node IDs. An election key retains both term and candidate
until election uniqueness has been proved. `W[c][i]` is the key of the author
of the occupied entry. Infinite behaviors use functions from natural time
to state. Finite observations extend by stuttering. The source job checks
the translated definitions. The [TLAPS bridge](../formal/SourceSafety.tla)
uses the original definitions to apply `HistoryProjection` and `ProtocolSafety`.

## From a call to a history

The two public premises are [`group_options` and `execution`](../formal/source/Execution.v).
Each ID has an initial core, an empty volume and a common group and voter mask.
Unused IDs can remain unscheduled. An execution adds one of three events at a
time. The network is a history of sent packets, so any packet can go undelivered
or be delivered repeatedly, in any order.

1. `invoke_core` runs a generated `step` with the actual input, arbitrary old
   output object and any implementation of the selection contract. Its result
   supplies the status, core, sends, write and application effects.
2. `arrive_at` changes the [storage channel](../formal/source/Channel.v).
   An out-of-order arrival can leave an orphan beyond a gap. Connecting the
   gap exposes consecutive writes before another call or recovery. Delivering
   a callback is a separate core event.
3. `fenced_restart` reopens the current media image in a fresh incarnation.
   It discards volatile work and detached records beyond the first gap.
   A simultaneous loss of volatile state can be represented by adjacent
   restarts with no intervening work. Recovery receives only the hard state,
   published snapshot and retained suffix.

### State relation

[`R(C,H,A)`](../formal/source/Relation.v) pairs a core and proof-only local
history with the corresponding abstract core. [`related_group`](../formal/source/GroupRelation.v)
adds the network, channels and one common world of winners, ballots, positions,
media and observations. [`SiteModels`](../formal/source/SiteModels.v) and
[`EverySite`](../formal/source/Interface.v) expose the relation for each ID.

| Concrete state | Preserved information |
| --- | --- |
| Log ring, base, last | Compacted entries and the retained suffix form one logical log. [Ring](../formal/source/Ring.v) and [Append](../formal/source/Append.v) cover wrapped views, mirrored cells, reuse and reset of metadata. |
| Hard state, barrier, writes and device | The vote in memory can precede the stable vote. Tickets encode the full incarnation, serial and first index injectively. [DiskProjection](../formal/source/DiskProjection.v) checks the mounted prefix and outstanding batches. [TicketProjection](../formal/source/TicketProjection.v) checks the barrier postcondition at release, before further protocol work. |
| Window, requests and receipts | [FlightEvidence](../formal/source/FlightEvidence.v) retains the original request and reply for a match. An optimistic cursor, a canceled request or an emitted write cannot raise the durable frontier. |
| Configuration, predecessor, pending change | [Projection](../formal/source/Projection.v) relates membership to the configuration at the logical tip and retains the original learner goal. A new configuration requires evidence for its predecessor. |
| Commit, application and reads | A committed prefix can extend beyond local durability. A live application has one endpoint. The read round retains the term, tag, configuration at invocation and barrier. |

[`ExecutionRefinement`](../formal/source/RunProof.v) is an induction over
execution prefixes. The empty case uses `InitializeGroup`. The inductive step
uses [`ComposeStep`](../formal/source/Composition.v) to construct the next
world, preserve other sites and extend the observation trace. Reopening a
volume uses its reachable image and preserves election and author evidence.
The weaker check that a recovery argument passes input validation would not
supply that evidence.

### Local proof entry points

[`LocalSource`](../formal/source/Local.v) covers all twelve `core::step`
instantiations. It distinguishes an already failed core, an excluded event,
a handler that fails and a handler followed by `advance`. A rejection can
still trigger independent work in `advance`. The reset bit is observable in
the concrete result. `ResetErasure` hides it in the safety projection because
the next event is already unconstrained by timers.

| Obligation | Representative checked results |
| --- | --- |
| Reply mask and quorum index | [`calculations_defined`, `replies_checked` and `index_checked`](../formal/source/Contracts.v) quantify over masks, leaders, matches and thresholds. [Threshold](../formal/source/Threshold.v) covers one voter, the three-way median, rank `(count - 1) / 2`, joint minima and a leader outside the voter set. |
| Ordinary proposal | [`ProposalRefinement`](../formal/source/RelateProposal.v), [`IssueSource`](../formal/source/Issue.v), [`BroadcastSource`](../formal/source/Broadcast.v) and [`AcceptedProposal`](../formal/source/ProposalStep.v) connect the new write and each recipient's cursor to the log or snapshot. |
| Completions | [`CompletionIdentity`](../formal/source/Callback.v), [`ContiguousDurability`](../formal/source/NoHole.v) and [`TicketDiscipline`](../formal/source/TicketProjection.v) cover out-of-order batches, stale successes and errors, fencing and release after a matching media event. |
| Routing and votes | [`DispatchSource`](../formal/source/Route.v), [`GrantBacking`](../formal/source/Grant.v), [`OldIncarnation`](../formal/source/Advisory.v) and [`ElectionArrival`](../formal/source/WinStep.v) check routing, stale pre-votes and the backing ballots. Invalid envelopes have their own path. |
| Follower append and installation | [`AppendPlanSource`](../formal/source/Plan.v), [`ScanPrefix`](../formal/source/IncomingLog.v) and [TransferProjection](../formal/source/TransferProjection.v) connect overlap, replacement, duplicate ACK bounds and matching snapshot suffixes to `Stored`, `Match` and `Merge`. |
| Replication and commit | [`RespondSource`](../formal/source/Cumulative.v), [`ResponseHistory`](../formal/source/Receipts.v) and [`DecisionSource`](../formal/source/Decision.v) connect cumulative evidence, cancellation and the current-term decision. |
| Membership, reads and application | [`JointDecisionSource`](../formal/source/FinalAck.v), [ReadRound](../formal/source/ReadRound.v), [Delivery](../formal/source/Delivery.v) and [`MovementReplica`](../formal/source/MovementStep.v) cover configuration changes, obsolete rounds and contiguous, budgeted spans. |
| Bounds and lifetimes | [`DefinedTransition`](../formal/source/Counter.v), [`BufferLifetimes`](../formal/source/BufferSafety.v), [`ApplicationLifetimes`](../formal/source/BorrowSafety.v) and [`QuerySafety`](../formal/source/Queries.v) check call preconditions, post-step views and reborrowing a pending application across subsequent events. |

### Group history and safety

The [registry](../formal/source/Archive.v) records local facts. A later winner
can inherit a prefix, including compacted positions, from an earlier winner.
A node that issues a write has no receipt until the corresponding device event.
The [timeline](../formal/source/Timeline.v) records media and persistent ballots.
`RegistryProjection` derives [`HistoryInputs`](../formal/ConfigurationHistory.tla),
`LogContents` and read timing from this registry.

| Premises | Witness |
| --- | --- |
| `Shape`, `Born`, `Received` | [ElectionArrival](../formal/source/WinStep.v) and [WriteBatch](../formal/source/WriteStep.v) extend the ordered winners and tapes. Inherited entries keep their creator. |
| `Endpoints`, `DurableVotes` | [DecisionStep](../formal/source/DecisionStep.v) records a current-term position, tip at decision and actual signers. The cut is after the handler and before any final append in the same call. |
| `Recorded` | [Segments](../formal/source/Segments.v) reconstructs the two adjacent electorates and the preceding configuration's commit evidence. Copies keep their predecessor information. |
| `Ballots`, `Media` | [Timeline](../formal/source/Timeline.v) derives unique votes, candidate freshness and retention or a conflicting rewrite from the media events. |

The dependence on earlier safety facts is well founded. A transition may use
agreement already proved for the preceding prefix, for example to justify
a matching boundary before changing the local image. It constructs the new
evidence from that prefix and the current input. [`HistoryProjection`](../formal/source/Segments.v)
then yields `LocalRules` and `Rules`. [`ElectionSafety`](../formal/source/Consensus.v)
uses induction on term and then on election order. [Agreement](../formal/source/Agreement.v)
derives log matching and committed-prefix agreement. No safety conclusion or
history witness occurs in `execution`. [`RawRecords`](../formal/source/CallHistory.v)
also equates the complete ordered lists of accepted read invocations and
direct commits with those computed from the input calls.

* [ApplicationProjection](../formal/source/Applications.v) and
  [AbstractRefines](../formal/source/AbstractSafety.v) establish `Application.Spec`,
  `AbstractRSM.Spec` and the abstract invariant. Each observation has an
  indexed prefix. [OutputProjection](../formal/source/ObservationSafety.v)
  covers the span, completed endpoint, restore and read labels.
  `SameApplicationBytes` compares the complete logical entries across spans
  at equal indices, including entries supplied by different replicas.
* [BatchOrigins](../formal/source/OfferHistory.v) relates each accepted batch
  to fresh slots in the leader's history. Elections inherit existing slots.
  No-op, configuration and media transitions cannot originate data.
  [InputHistory and ProposalOrder](../formal/source/OfferOrder.v) identify
  exactly one accepted call per original campaign and data position. For each
  data entry in an application span, that call occurs strictly earlier than
  the step emitting the span. The witness includes the batch offset, input
  bytes, write and outgoing packets. A proposal can cause delivery of older
  entries in the same call. The theorem permits repeated payloads and says
  nothing about whether a client retried.
* [ReadOrder](../formal/source/ReadOrder.v) identifies an actual preceding
  accepted call with the same term, node and tag. `RegistryProjection` supplies
  `Timing` and [ReadProjection](../formal/source/ReadEvidence.v) derives
  `Ready` and `Confirmed`. A readable result covers the bytes
  of every direct commit earlier than invocation. A one-voter read may open
  and finish within one call.
* [GroupSurvival](../formal/source/PowerSafety.v) constructs `PowerSpec(d)`
  for each direct decision and proves `PowerSafe(d)` at every time. The response
  flag follows the decision. Each signer still has a reachable image covering
  the decided prefix. Neither recovery nor the concrete constructor reads the
  history used to prove this fact.

## Regression evidence

[ThreeReplicas](../formal/source/ThreeReplicas.v) executes an election, a
command with bytes `[17, 0, 255]`, acknowledgments by voters 2 and 3, two
single-entry application spans, a read and three restarts. At the power cut,
voter 1 has `commit = applied = 2` and `durable = 0`. After recovery, its log
is empty and both followers retain the command. [JointTrial](../formal/source/JointTrial.v)
moves from voter 1 to voter 2. One ACK commits the joint entry, emits the final
write and invalidates the old round. A delayed confirmation cannot complete
that read. Voter 1 steps down with `applied = 1`, `dispatched = 2` and
`commit = 3`.

In [SnapshotTrial](../formal/source/SnapshotTrial.v), voter 2 stores both
entries but its replies remain in the network. Voters 1 and 3 commit.
Voter 2 then installs a checkpoint at index 1 and reopens the volume. It
restores the snapshot and applies the retained data at index 2. The proof
identifies the original request in the execution before the checkpoint.
All three scripts prove that their calls and media events satisfy the
execution premises and instantiate the general theorem.

The [protocol tests](../tests/protocol.cpp) and [simulator](../tests/sim.cpp)
provide concrete regression inputs for the same boundaries.

| Boundary | C++ checks |
| --- | --- |
| Completion order and restart | `out_of_order_persistence` tries every completion order for three batches. `transitions` reuses a serial after restart and delivers the old callback. |
| Terms and voting | `fences` receives a higher-term vote request during an append. `preliminary_votes` checks a stale incarnation. |
| Prefix and suffix preservation | `votes_and_conflicts` exercises a shorter duplicate and a conflicting rewrite. `snapshot_boundary` checks a matching boundary, a changed configuration origin and a different term. |
| Canceled replication and remote durability | `current_term_gate` delivers an ACK after cancellation. `remote_quorum` loses all volatile state with the leader behind its followers. |
| Configuration, reads and delivery | `commit_joint_and_start_final` invalidates a read. `deferred_application` retains a live span while commit advances. `indexed_application` applies a batch one entry at a time. |

The source job also runs disposable negative controls. The unchanged C++
witness returns `0 4`.

| Mutation | Expected evidence |
| --- | --- |
| Accept a tie in the production majority | One reply for two voters returns `1 4`. `Quorum.MajoritySource` fails. |
| Select rank `count / 2` | Frontiers `[4, 9]` return `0 9`. At `k = 9` there is only one responder. `Selection.rank_bounds` fails. |
| Omit the reset of `effects.readable` | A failed pump leaks an old round. `Step.StepSource` fails. |
| Accept a tie in `Voters.tla` | The unmodified C++ rejects the vote while the translated specification accepts it. `Quorum.MajoritySource` fails. |
| Shift a 32-bit integer instead of a member mask | Translation rejects the promoted width. Voter 64 requires a shift by 63. |
| Read slot 1 in the one-element branch while returning slot 0 in either arm | The value proof still passes. `PilotSafety.SelectionDefined` fails on the uninitialized read. |
| Read `sends[0]` after `clear()` only when `NDEBUG` is defined | The reset result is unchanged. The release safety condition differs from the erased debug condition, and the witness proves that the access is invalid for every input. |
| Omit `origin = i` in the configuration lookup loop | The matching entry returns without setting the output reference. `Initialization.LocalInitialization` fails. |
| Omit `through = start()` on a snapshot send | Recording the request can read an uninitialized endpoint. `Initialization.LocalInitialization` fails. |

The five potentially unsafe C++ variants are parsed only. Each has a
kernel-checked arithmetic, array or local access witness.

The [differential check](../scripts/source/replay.py) compiles production objects
and [records](../formal/source/probes/record.hpp) protocol and simulator calls.
An [OCaml checker](../formal/source/probes/compare.ml) replays the calls using
the executable Rocq definitions, compares statuses, effects, log entries and
public queries, and rejects a corrupted `match_index(64)`. It requires at least
one instance of every event. These samples test the translation independently
of the induction. The [certificate extractor](../scripts/certificates.py)
continues to supply separate regression histories to the model job.

## Trust boundary

The claim is conditional on the following interpretation and environment.

* **Frontend and semantics.** Clang's C++26 AST, the restricted Python
  translation, the SANY frontend and its typed interpretation are trusted.
  The kernel checks proofs over the generated terms. It does not certify the
  translators, an ISO C++ memory semantics, the production compiler or the
  emitted machine code. The two compilers must agree on the supported LP64
  fragment and the relevant headers. Index arithmetic uses natural numbers
  with separate bounds. Masks use binary naturals below `2^64`.
* **Memory and library.** One owner accesses each core. Inputs are initialized,
  representable and nonaliasing with mutated storage. Allocation and standard
  container operations succeed. Arrays, vectors, spans, optionals and shared
  snapshots implement the value, storage and lifetime semantics used in the
  translation. Copies and comparisons inspect logical fields and occupied
  payload bytes. The caller consumes borrowed ranges before the next call.
  The proof checks their contents and endpoints at return and the validity
  of reborrowing. It cannot protect an escaped pointer.
* **Caller.** The [protocol contract](protocol.md#driving-the-core-directly)
  supplies common initial state, one owner and voting history per ID,
  authentic accepted RPCs, nonwrapping counters, correct application and
  faithful snapshots. The caller submits each emitted write exactly once,
  restores a snapshot before publishing its ACK, and reports the completed
  application endpoint. The model orders these actions at the call boundary.
  It checks statuses even for invalid envelopes and stale callbacks.
* **Storage.** The [device contract](io.md#device-and-wal-contract) supplies
  durable notifications, atomic image changes, a recoverable consecutive
  prefix and surviving media. Old owners and DMA are fenced before reopen.
  Each new incarnation differs from all prior issued tickets on the site.
  Arbitrary structurally valid images and the destruction of acknowledged
  media are outside the execution relation.
* **Proof tools.** Rocq/Coq and its independent checker validate the source
  results. TLAPS and its backends validate the separate model theorems.
  OCaml extraction and the recorders are used for differential tests only.

The selection library uses the following [contracts](../formal/source/Machine.v).

| Operation | Assumption on the concrete library |
| --- | --- |
| `std::popcount` | Counts the set bits of the 64-bit argument. |
| `std::countr_zero` | Returns the number of trailing zeros, 64 at zero. The loop calls it only for a nonzero mask. |
| `std::min`, `std::max`, `std::minmax` | Return the ordered extrema, with the referenced array entries live until their last use. |
| `std::clamp` | Returns `max(lo, min(hi, x))` for ordered bounds. |
| `std::nth_element` | On the initialized range and a valid rank, the result admits a permutation with exactly that many elements on the left, all no greater than it, and the remaining elements no smaller. [SelectionRealizable](../formal/source/Library.v) proves that a sorted reference satisfies this contract. The source theorem covers every selection satisfying it. |

The [driver and journal proofs](../TODO.md#discharge-the-source-proof-assumptions)
are separate work. The result excludes progress, latency, task scheduling,
device implementations, application determinism, client deduplication and
exactly-once external effects.

## BRiCk pilot

The optional [probe](../scripts/probe_brick.py) evaluates
[BRiCk's cpp2v frontend](https://github.com/SkyLabsAI/BRiCk/tree/c87800b07a977a87bfa567c764103df71f855f3e/rocq-skylabs-cpp2v)
at commit `c87800b07a977a87bfa567c764103df71f855f3e`. The build script uses
the host Clang 21 and shared LLVM/Clang 21 libraries. It pins the development
headers, builds the frontend under `build/deps/source`, and leaves the
production build alone.

```bash
scripts/install_brick.sh
python3 scripts/probe_brick.py --build build/core
```

Inspect `build/core/brick-probe/probe.json`, the generated modules and
`Compare.v`. The probe passes the CMake flags to cpp2v with the Clang
resource directory, `--no-system`, `--no-sharing` and `--no-templates`.
It checks the presence of instantiated `each` and `quorum_index` bodies.
[The small quorum unit](../formal/source/probes/quorum.cpp) had zero
unsupported nodes. `FrontendsAgree` compares the `bit`, `majority` and
`configuration::quorum` expressions from cpp2v and Clang under the same
value semantics. This is an additional frontend comparison. No theorem
uses BRiCk's program logic.

[The index translation unit](../formal/source/probes/index.cpp) produced
36 unsupported nodes across its dependencies, including `CXXThrowExpr`,
`__builtin_constant_p` and x87 extended precision. The program can exit
successfully while emitting these nodes. The [exception probe](../formal/source/probes/exception.cpp)
reproduces the throw and the [type and builtin probe](../formal/source/probes/unsupported.cpp)
reproduces the other failures. [Bit builtins](../formal/source/probes/builtins.cpp)
are emitted as builtin names and still need contracts. The source job uses
the restricted Clang translation directly, including the selection algorithm.

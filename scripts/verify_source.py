#!/usr/bin/env python3
"""Fresh, fail-closed source proofs. This job does not reuse the model checker cache."""
import argparse
import fcntl
from pathlib import Path
import re
import shutil
import tempfile

from source import history, quorum, replay, report, tla
from source.layout import Layout
from source.lower import Lower
from source.program import Program, INTRINSIC
from source.build import (CLANG, JAR, PROOFS, ROOT, TLA_IMPORTS, digest, dump, ensure,
                          hashes, locate_tools, run)


MODULES = [
    "Machine", "Cpp", "Spec", "Masks", "Library", "Quorum", "Selection", "Threshold", "PilotSafety", "Contracts",
    "Memory", "Layout", "Comparisons", "Primitives", "Access", "Source", "Initialization",
    "Ring", "Bounds", "Append", "Issue",
    "Window", "Replicate", "Broadcast", "Proposal", "Step", "Commit", "Delivery",
    "Leader", "ProposalStep", "Validation", "Extension", "Replay", "Reboot", "LogBridge",
    "FlightHistory", "Relation", "RelateBoot", "Pending", "RelateProposal", "LocalSpec",
    "Gate", "Contiguous", "Callback", "NoHole", "Draining", "Release",
    "Route", "ConfigScan", "Admission", "Grant", "Solicit", "Advisory",
    "Peer", "Win", "Overlap", "Plan", "Choice", "FollowerLog",
    "FollowerWrite", "Learn", "Receive", "Checkpoint", "Install", "Restore",
    "Follow",
    "Lookup", "Respond", "Edit", "Ordered", "Cumulative", "Pipeline",
    "Response", "Receipts", "Heartbeat", "Beat", "Pulse",
    "ReadRound", "Learners", "Reconfigure", "Publish", "ChangeWrite", "ChangeAdvance",
    "Publication", "Resend", "Decision", "Advance", "FinalAck",
    "CoreState", "Handle", "Client", "Election", "ReleaseAction", "Persist",
    "Contact", "Guard", "Mail", "Messages", "Local",
    "TraceData", "TraceSpec", "DiskProjection",
    "Origins", "Segments", "Adjacent", "Electorate", "Consensus", "Agreement",
    "Medium", "Timeline", "Survival", "Growth", "Tape", "Archive",
    "Chronicle", "ExtensionStep", "DiskStep", "DecisionStep", "TapeView", "WinStep",
    "WriteStep",
    "Coverage", "ReadEvidence", "Applications",
    "Encoding", "Volume", "MediumImage", "Channel", "Spool", "Notification",
    "Reservations", "Buffered", "BallotTime", "Switch", "Journal", "Arrivals",
    "JournalLocal", "JournalWrite",
    "RootSwitch", "TransferImage",
    "World", "OfferHistory", "Packets", "Transmit", "Wire",
    "FlightEvidence", "LocalLog", "Escrow", "Authority", "Elsewhere", "Projection",
    "StartReplica",
    "OfficeFrame", "LocalFrame", "Provenance",
    "HandlerStep", "OpenRead", "ReadResult", "SendStep", "Enrollment", "SubmitStep",
    "Nomination", "TermStep", "VoteStep", "FollowStep", "Truncation", "SnapshotStep",
    "IncomingLog", "LearnStep", "Duplicate", "WriteBase", "Accepted", "TransferProjection", "NewBatch",
    "ReplaceBatch", "FollowerStep", "ContactStep",
    "PrimaryLog", "PrimaryStep", "BroadcastStep", "Elected", "Noop",
    "Messaging", "AppendCompletion", "ReleaseStep", "SnapshotRelease", "HandlerProof",
    "ScheduleStep", "Passive", "LeaderCommit",
    "MemberSlot", "MemberAdvance", "MovementStep", "Resident", "CoreRefinement",
    "Counter",
    "Notices", "Playback", "Execution", "GroupRelation", "Composition", "RunProof",
    "AbstractSafety", "ObservationSafety", "CallHistory", "ReadOrder", "OfferOrder", "PowerSafety",
    "Reborrow", "RetainedApplication", "BorrowSafety", "Queries",
    "Borrowed", "BorrowedAdvance", "BorrowedAppend", "BorrowedElection", "BorrowedMessage", "BorrowedClient",
    "BufferSafety", "TicketProjection", "SiteModels", "Safety", "Interface",
    "Trial", "ThreeReplicas", "JointTrial", "SnapshotTrial",
]
CLAIMS = {
    "Access": ["AssignmentSound"],
    "Initialization": ["LocalInitialization"],
    "Quorum": ["BitSource", "EachTransition", "EachSource", "MajoritySource", "QuorumSource"],
    "Library": ["SelectionRealizable"],
    "Selection": ["MedianSource", "SelectSource"],
    "Threshold": ["QuorumIndexSource", "ThresholdSource", "Committable"],
    "Contracts": ["calculations_defined", "replies_checked", "index_checked", "FamilyInterpretation",
                  "IntersectionInterpretation", "ExcludedLeader", "HighestVoter"],
    "Ring": ["OccupiedCopy", "RingInit", "RingStore", "RingView", "unique_offset"],
    "Bounds": ["machine_bounds", "CoreView", "ViewExact"],
    "Append": ["AppendRange", "data_fold", "delta_view"],
    "Issue": ["IssueSource", "OrdinaryTicket", "ExclusiveTicket", "TicketInjective"],
    "Window": ["WindowSent", "flight_disjoint"],
    "Replicate": ["ReplicateSource", "endpoint_bound"],
    "Broadcast": ["RecipientsSource", "packet_targets", "packet_order", "BroadcastSource"],
    "Proposal": ["proposal_criteria", "ProposalHandler"],
    "Step": ["StepSource", "StepObligations", "RunStep", "StepFailure", "StepBlocked"],
    "Commit": ["CommitSource", "RemoteOnlySource"],
    "Delivery": ["ApplicationSource", "ApplicationProgress", "ExecutionSource"],
    "Leader": ["ReadSource", "LeaderWriteSource"],
    "ProposalStep": ["ProposalStep", "AcceptedProposal"],
    "Validation": ["ComparisonBounds", "EntryEquality", "ValidateSnapshot", "ValidateOptions"],
    "Extension": ["ExtensionSource"],
    "Replay": ["AppendFrame", "ConstructorSource"],
    "Reboot": ["RestartSource", "InitialSource"],
    "LogBridge": ["full_projection", "predecessor_data", "suffix_proposed"],
    "FlightHistory": ["PacketsSource", "RequestsSource"],
    "Relation": ["LogicalLog"],
    "RelateBoot": ["RestartRelation", "Initialization"],
    "Pending": ["new_serial", "PendingWriteSource"],
    "RelateProposal": ["ProposalPreserves", "ProposalRefinement"],
    "Gate": ["MatchSource", "DrainSource", "SubmitSource", "ReplySource", "ReleaseSource"],
    "Contiguous": ["AcknowledgeSource", "CompleteAppendsSource"],
    "Callback": ["CompletionIdentity", "CallbackSource", "CallbackDefined", "StaleGeneration",
                "FailureFences"],
    "NoHole": ["ContiguousDurability", "DeferredOnlyOnSuccess"],
    "Draining": ["AbstractIdentity", "AbstractSubmit", "AbstractMatch", "AdvanceSubmitted",
                "AdvanceDraining", "PendingGrant", "StaleWhileSubmitted"],
    "Release": ["HardRelease", "AppendRelease", "PublishRelease"],
    "Route": ["EnvelopeSource", "RowSource", "CellSource", "EnterSource", "InvalidMessage",
                "DispatchSource"],
    "ConfigScan": ["ConfigurationAt", "RefreshSource"],
    "Admission": ["MembershipSource", "ReadySource", "CampaignAccess", "CampaignStatus",
                "CampaignSource", "SelfVotePending"],
    "Grant": ["FreshnessSource", "GrantSource", "GrantBacking"],
    "Solicit": ["SolicitationSource", "ConsiderPreVote"],
    "Advisory": ["CountPreVote", "OldIncarnation", "ProbeRequiresQuorum", "PreElectionSource"],
    "Peer": ["AddLearnerSource", "BeginTermSource"],
    "Win": ["WinSource", "CountVoteSource", "SelfBallotReleased"],
    "Overlap": ["conflict_hint", "OverlapSource"],
    "Plan": ["AppendPlanSource"],
    "Choice": ["replace_conflict", "AppendChoice"],
    "FollowerLog": ["follower_append", "cache_extended"],
    "FollowerWrite": ["FollowerWriteSource", "ShortDuplicate"],
    "Learn": ["DeferredAck", "Learned"],
    "Receive": ["ReceiveAppendSource"],
    "Checkpoint": ["PublishBounds", "CheckpointSource", "CheckpointRelease"],
    "Install": ["InstallSource", "InstallDeferred"],
    "Restore": ["InstallRelease", "InstallPending"],
    "Follow": ["follow_kind", "AcceptLeaderSource", "RetryAfterDrain"],
    "Lookup": ["search_result"],
    "Respond": ["respond_safe", "LateAck", "ExactEndpoint"],
    "Edit": ["shifted_slot"],
    "Ordered": ["cumulative_retained"],
    "Cumulative": ["ack_change", "reject_change", "reset_change", "RespondSource"],
    "Pipeline": ["BeginOrdered", "IssueOrder"],
    "Response": ["ResponseSource"],
    "Receipts": ["ResponseHistory"],
    "Heartbeat": ["HeartbeatSource"],
    "Beat": ["ReplicateHeartbeat"],
    "Pulse": ["PulseSource"],
    "ReadRound": ["StartReadSource", "ReadOpening", "ConfirmSource", "CancelReadSource"],
    "Learners": ["LearnerSource"],
    "Reconfigure": ["ChangeAdmission", "ReconfigureSource"],
    "Publish": ["PublishSource"],
    "ChangeWrite": ["ConfigWriteSource", "ConfigurationAppend"],
    "ChangeAdvance": ["CatchupSource", "AdvanceChangeSource"],
    "Publication": ["PublicationSource"],
    "Resend": ["ResendSource", "PublishAndRead"],
    "Decision": ["DecisionSource", "AdvanceLeaderSource"],
    "Advance": ["AdvanceSource"],
    "FinalAck": ["JointDecisionSource", "OneAckFinal", "DecisionReceipts"],
    "Handle": ["HandleExecution", "HandleCancel", "HandleRead", "HandleCheckpoint", "HandlePump"],
    "Client": ["HandlePulse", "HandleReconfigure", "HandleProposals"],
    "Election": ["HandleCampaign", "HandlePreElection", "CountAndRun"],
    "ReleaseAction": ["ReleaseAndRun"],
    "Persist": ["HandlePersisted"],
    "Contact": ["ContactSource"],
    "Guard": ["RouteGuard"],
    "Mail": ["ReplyAndRun"],
    "Messages": ["HandleMessage"],
    "Local": ["HandlerSource", "LocalSource", "ResetErasure", "RecoveredState", "InitialTransition"],
    "TraceData": ["who_keys"],
    "Origins": ["ReceivedOrigins"],
    "Segments": ["ConfigurationSegments", "RecordedFamilies", "AuthorEvidence", "RecordedGates",
                "HistoryProjection"],
    "Adjacent": ["AdjacentQuorums"],
    "Electorate": ["UniqueBallot", "FirstGapElectorate"],
    "Consensus": ["CompleteByOrder", "ElectionSafety"],
    "Agreement": ["SameTerm", "LogMatching", "NoConflictingLeader", "CommittedPrefixes",
                "StateMachineSafety", "AgreedEntryBytes", "LinearizableBarrier"],
    "Medium": ["surviving_signature", "PhysicalProjection"],
    "Timeline": ["RetentionAlternative", "BallotLedger", "DurableMedia", "ConfirmationSeparation"],
    "Survival": ["PowerProjection", "CrashSurvival"],
    "Growth": ["grow_record"],
    "Tape": ["tape_append"],
    "Archive": ["RegistryProjection", "GenesisRegistry"],
    "Chronicle": ["previous_facts"],
    "ExtensionStep": ["ExtendRegistry", "InvocationTick"],
    "DiskStep": ["MediaArrival"],
    "DecisionStep": ["DirectDecision"],
    "TapeView": ["inherited_record"],
    "WinStep": ["ElectionArrival"],
    "WriteStep": ["WriteSlot", "WriteBatch"],
    "Coverage": ["preceding_gate", "CoveredPrefixes", "TermMatchView"],
    "ReadEvidence": ["new_mark", "earlier_read", "ReadProjection"],
    "Applications": ["record_delivery", "ApplicationProjection", "ObservedBytes"],
    "Encoding": ["shown_config", "shown_term"],
    "Volume": ["ReachableVolume", "ReopenVolume"],
    "MediumImage": ["MediaRestart", "PresentSignature"],
    "Channel": ["ChannelSubmission", "ChannelArrival"],
    "Spool": ["ticket_safety"],
    "Notification": ["NotifiedPrefix", "OrdinaryNotification"],
    "Reservations": ["ReserveOrdinary"],
    "Buffered": ["ConnectOrdinary"],
    "BallotTime": ["CampaignVersion"],
    "Switch": ["ConnectExclusive", "ExclusiveNotification"],
    "Journal": ["JournalRelation", "JournalFrame"],
    "Arrivals": ["JournalArrival"],
    "JournalLocal": ["JournalLocal", "JournalDrain", "JournalCallback"],
    "JournalWrite": ["JournalAppend", "JournalExclusive", "JournalHard"],
    "RootSwitch": ["JournalTail", "JournalPublish"],
    "TransferImage": ["JournalInstall"],
    "World": ["RegisterRead"],
    "OfferHistory": ["BatchOrigins"],
    "Packets": ["RetainPacket", "PacketRange"],
    "Transmit": ["Outbound"],
    "Wire": ["PulsePackets", "LearnerPackets", "SendSignature"],
    "FlightEvidence": ["TrafficReply", "CommitByReplies"],
    "Authority": ["ReplicaBounds"],
    "Elsewhere": ["OtherReplica", "MediaReplica"],
    "Projection": ["ProjectReplica", "ProjectReceipt"],
    "StartReplica": ["BootReplica", "BootstrapReplica"],
    "HandlerStep": ["CompleteReplica", "CancelReplica"],
    "OpenRead": ["OpenReadReplica"],
    "ReadResult": ["ConfirmationWitness", "ConfirmReplica", "AnswerReplica"],
    "SendStep": ["PulseReplica", "ReplyReplica"],
    "Enrollment": ["EnrollReplica"],
    "SubmitStep": ["CheckpointReplica", "BallotSubmission"],
    "Nomination": ["CampaignReplica", "PreElectionReplica", "PreVoteReplica"],
    "TermStep": ["IncomingTerm"],
    "VoteStep": ["VoteReplica"],
    "FollowStep": ["ProbeReplica"],
    "SnapshotStep": ["InstallReplica"],
    "IncomingLog": ["ScanPrefix"],
    "LearnStep": ["LearnReplica"],
    "Duplicate": ["DuplicateReplica"],
    "FollowerStep": ["IncomingWrite", "AppendReplica"],
    "ContactStep": ["FollowReplica"],
    "PrimaryStep": ["WriteOrdinary"],
    "BroadcastStep": ["ProposalReplica"],
    "Elected": ["BecomeLeader"],
    "Noop": ["WinReplica", "CountReplica", "CountReply"],
    "Messaging": ["MessageReplica"],
    "AppendCompletion": ["AppendNotification"],
    "ReleaseStep": ["VoteNotification", "TailNotification"],
    "SnapshotRelease": ["CheckpointNotification", "RestoreNotification"],
    "HandlerProof": ["ReleaseReplica", "PersistReplica", "HandlerReplica"],
    "ScheduleStep": ["ScheduleReplica"],
    "Passive": ["DrainReplica", "FollowingReplica"],
    "LeaderCommit": ["DecisionReplica", "CommitReplica"],
    "MemberSlot": ["WriteMembership"],
    "MemberAdvance": ["MembershipReplica", "ContinueReplica"],
    "MovementStep": ["MovementReplica"],
    "Resident": ["ResidentRelation", "DeviceReplica"],
    "CoreRefinement": ["RunningTransition", "CoreRefinement"],
    "Counter": ["FollowerCounter", "TicketCounter", "ReplicationCounter", "DefinedTransition"],
    "Notices": ["StepNotices"],
    "Playback": ["RecordNotices"],
    "Execution": ["NetworkOrigin"],
    "GroupRelation": ["InitializeGroup", "ProjectGroup"],
    "Composition": ["ComposeStep"],
    "RunProof": ["ExecutionRefinement", "PrefixVerified"],
    "AbstractSafety": ["AbstractRefines", "AbstractSafe"],
    "ObservationSafety": ["OutputProjection", "SpanSafety", "SameApplicationBytes",
                "SuccessfulRead"],
    "CallHistory": ["RawRecords", "InvocationOrder", "RelatedPrefix", "RealReadAction"],
    "ReadOrder": ["ReadOrder"],
    "OfferOrder": ["AcceptedInputs", "InputHistory", "ProposalOrder"],
    "PowerSafety": ["PowerSafety", "GroupSurvival"],
    "Safety": ["ProtocolSafety", "SourceSafety"],
    "Interface": ["source_checked", "EverySite"],
    "Reborrow": ["ReborrowSource"],
    "RetainedApplication": ["AllocationInvariant", "PendingView"],
    "BorrowSafety": ["ReborrowStable", "ApplicationLifetimes"],
    "Queries": ["InspectSource", "MatchIndexSource", "IdleSource", "QuerySafety"],
    "Borrowed": ["BorrowedView"],
    "BorrowedAdvance": ["PublicationLifetimes", "MovementLifetimes"],
    "BorrowedElection": ["PersistenceLifetimes"],
    "BorrowedMessage": ["MessageLifetimes"],
    "BorrowedClient": ["ProposalLifetimes", "HandlerLifetimes"],
    "BufferSafety": ["StepLifetimes", "BufferLifetimes"],
    "Trial": ["ExecuteScript", "Realizable"],
    "ThreeReplicas": ["ScriptEnabled", "FastPath", "GroupPowerCut", "ReachableHistory"],
    "DiskProjection": ["DiskProjection"],
    "TransferProjection": ["AppendTransfer", "DuplicateTransfer", "RetainedTransfer"],
    "TicketProjection": ["TicketDiscipline"],
    "SiteModels": ["SiteModels"],
    "JointTrial": ["OneAcknowledgment", "LeaderRemoval", "RemovedHistory"],
    "PilotSafety": ["BitDefined", "MajorityDefined", "QuorumDefined", "EachDefined",
                "SelectionDefined", "IndexDefined"],
    "SnapshotTrial": ["MatchingTransfer", "RecoveredProposal"],
}
TRUST = [
    "LP64 C++26 Clang instantiation and the restricted syntax-directed translation",
    "The single-owner, nonaliasing caller and initialized, representable input values",
    "Exactly-once submission of each emitted write, consumption of views before the next step and faithful application snapshots",
    "Group setup, authentic prior sends, no serial wrap, storage events, durable notifications and "
    "fenced restart from reachable media as defined by Execution.execution",
    "Successful allocations, vector, array, span, optional, shared_ptr and occupied-byte copies",
    "popcount, countr_zero, min, max, minmax, clamp and nth_element contracts",
    "SANY resolution and translation of supported finite-set and natural-number primitives",
    "Coq 8.20.1 kernel and independent checker",
]


def say(message):
    print(message, flush=True)


def specification(out, tools):
    for path in (ROOT / "formal").glob("*.tla"):
        shutil.copy(path, out)
    for path in TLA_IMPORTS:
        shutil.copy(path, out)
    for signatures, module in [(tla.SIGNATURES, "Spec"), (tla.LOCAL, "LocalSpec"),
                               (history.HISTORY, "TraceSpec")]:
        translate_spec(out, tools, signatures, module)


def translate_spec(out, tools, signatures, module):
    requests = [f"{m}:{','.join(ops)}" for m, ops in signatures.items()]
    tree = out / ("sany-" + module + ".jsonl")
    tree.write_text(run([tools["java"], "-cp", JAR, ROOT / "scripts/source/SanyDefinitions.java",
                         *requests], out))
    if module == "TraceSpec":
        history.translate(tree, out / (module + ".v"))
    else:
        tla.translate(tree, out / (module + ".v"), signatures)


def production(out, cmds, release, *, source=ROOT / "src"):
    generated = out / "Cpp.v"
    instances = {}
    units = []
    builtins, loops = set(), {}
    for name, cmd in [*cmds.items(), (PROOFS / "probes/steps.cpp", cmds["core.cpp"])]:
        unit = dump(cmd, source / name)
        units.append(unit)
        name = Path(name).name
        path = out / (name + ".rocq")
        instances[name] = quorum.translate(unit, path)
        builtins.update(instances[name]["functions"])
        for symbol, closure in instances[name]["each"].items():
            ensure(loops.setdefault(symbol, closure) == closure, f"conflicting callback {symbol}")
        if generated.exists():
            ensure(path.read_bytes() == generated.read_bytes(), f"conflicting definitions in {name}")
        else:
            shutil.copy(path, generated)
    layout, program = Layout(units), Program(units)
    manifest = (PROOFS / "functions.txt").read_text().splitlines()
    ensure(sorted(program.functions) == manifest, "missing or unexpected source functions")
    missing = program.all_calls - set(program.functions) - INTRINSIC
    ensure(not missing, f"missing callees: {missing}")
    unresolved = {s for k, s in program.references if k in INTRINSIC} - builtins - loops.keys()
    ensure(not unresolved, f"unresolved quorum functions: {unresolved}")
    callbacks = set(loops.values()) - builtins - program.closures.keys()
    ensure(not callbacks, f"missing each callbacks: {callbacks}")
    layout_file = out / ("Layout.release" if release else "Layout.v")
    program_file = out / ("Source.release" if release else "Source.v")
    layout.emit(layout_file)
    lower = Lower(layout, program)
    lower.comparisons(out / ("Comparisons.release" if release else "Comparisons.v"))
    lower.emit(program_file)
    if not release:
        # Generate the expected release obligations from the *same* debug
        # tree. Equal values alone could conceal a release-only bad access.
        Lower(layout, program, erase_assertions=True).emit(out / "Erased.release")
    instances["protocol"] = {k: dict(symbol=f.symbol, signature=f.signature)
                             for k, f in program.functions.items()}
    instances["comparisons"] = {k: dict(symbol=f.symbol, signature=f.signature)
                                for k, f in program.comparisons.items()}
    instances["closures"] = program.closures
    instances["library"] = sorted(program.library)
    instances["initialization"] = lower.initialization
    return instances


def assertion_modes(out, instances):
    ensure(digest(out / "Layout.v") == digest(out / "Layout.release"), "layout depends on NDEBUG")
    ensure(digest(out / "Comparisons.v") == digest(out / "Comparisons.release"),
           "comparison depends on NDEBUG")

    def definitions(path):
        return dict(re.findall(r"^Definition (\w+) (.*?\.\n)", path.read_text(), re.M | re.S))

    debug = definitions(out / "Source.v")
    opt = definitions(out / "Source.release")
    expected = {p + f for p in ("src_", "req_", "ticks_") for f in instances["protocol"]}
    expected.update({"routes", "local_accesses", *instances["initialization"]})
    ensure(debug.keys() == opt.keys() == expected, "missing generated function or obligation")
    changes = [key for key in debug if debug[key] != opt[key]]
    ensure(changes and all(key.startswith("req_") for key in changes),
           f"NDEBUG affects computed values or no assertions detected: {changes}")
    ensure(digest(out / "Erased.release") == digest(out / "Source.release"),
           "NDEBUG changes obligations beyond assertion erasure")
    return changes


def extract(out, cmds):
    release = "-DNDEBUG" in cmds["core.cpp"]["flags"]
    original = production(out, cmds, release)
    alternate = {k: dict(c, flags=c["flags"] + ["-UNDEBUG" if release else "-DNDEBUG"])
                 for k, c in cmds.items()}
    production(out, alternate, not release)
    original["assertion_checks"] = assertion_modes(out, original)
    return original


def compile_proof(out, tools, module, *, reject=False):
    return run([tools["coqc"], "-q", module + ".v"], out, reject=reject,
               timeout=300 if module == "Audit" else 90)


def claim_names():
    return [f"{m}.{t}" for m, ts in CLAIMS.items() for t in ts]


def check_proofs(out, tools):
    files = list(PROOFS.glob("*.v"))
    ensure(len(set(MODULES)) == len(MODULES) and
           set(MODULES) == {p.stem for p in files} | report.GENERATED,
           "module inventory changed")
    for path in files:
        shutil.copy(path, out)
    for module in MODULES:
        text = (out / (module + ".v")).read_text()
        public = set(re.findall(r"^[ \t]*(?:Theorem|Corollary|Proposition|Fact|Example)\s+(\w+)", text, re.M))
        ensure(public <= set(CLAIMS.get(module, [])), f"unregistered results in {module}")
        ensure(not re.search(r"\b(Admitted|Abort|admit|Axiom|Conjecture|Parameter|"
                             r"Unset Guard Checking|Unset Positivity Checking)\b", text),
               f"unchecked obligation in {module}")
        compile_proof(out, tools, module)
    names = claim_names()
    ensure(len(set(names)) == len(names) and set(CLAIMS) <= set(MODULES),
           "duplicate or unknown claim")
    commands = [f"Require Import {' '.join(MODULES)}."]
    for theorem in names:
        commands += [f"Check {theorem}.", f"Print Assumptions {theorem}."]
    (out / "Audit.v").write_text("\n".join(commands) + "\n")
    audit = compile_proof(out, tools, "Audit")
    (out / "assumptions.txt").write_text(audit)
    ensure(audit.count("Closed under the global context") == len(names) and "Axioms:" not in audit,
           "unexpected assumptions")
    kernel = run([tools["coqchk"], "-silent", "-o", *MODULES], out, timeout=240, combine=True)
    (out / "kernel.txt").write_text(kernel)
    ensure("* Axioms: <none>" in kernel and kernel.count(": <none>") == 4,
           "independent kernel audit incomplete")
    return names


def control(out, cmd, flags, expected):
    exe = out / "control"
    run([cmd["compiler"], *flags, *cmd["flags"], PROOFS / "probes/control.cpp", "-o", exe],
        cmd["cwd"])
    actual = run([exe], out, timeout=10).strip()
    ensure(actual == expected, f"C++ witness expected {expected}, saw {actual}")
    exe.unlink()


MUTATIONS = {
    "tie": ("types.hpp", "* 2 > std::popcount", "* 2 >= std::popcount",
            "Quorum", "MajoritySource", "1 4",
            "cpp_quorum 3 0 1 = true /\\ Quorum (Sets (ids 3) (ids 0)) (ids 1) = false"),
    "rank": ("detail/replication.hpp", "(count - 1) / 2", "count / 2",
             "Selection", "rank_bounds", "0 9",
             "cpp_index reference (fun _ => 9) 1 4 3 0 = 9 /\\ "
             "Quorum (Sets (ids 3) (ids 0)) (ids 2) = false"),
}


def replace_once(path, before, after):
    text = path.read_text()
    ensure(text.count(before) == 1, f"mutation no longer applies uniquely in {path.name}")
    path.write_text(text.replace(before, after))


def rejection(out, tools, case, module, obligation, reason):
    proof = module + ".v"
    shutil.copy(out / proof, case)
    error = compile_proof(case, tools, module, reject=True)
    (case / "rejection.txt").write_text(error)
    location = re.search(r'File "\./' + re.escape(proof) + r'", line (\d+),', error)
    ensure(location and reason in error, error)
    source = (case / proof).read_text()
    offset = sum(map(len, source.splitlines(keepends=True)[:int(location[1]) - 1]))
    start = source.index(" " + obligation + " ")
    ensure(start < offset < source.index("Qed.", start), f"wrong failing theorem: {error}")
    say(f"Rejected {case.name} in {module}.{obligation} with a checked counterexample.")


def source_dependencies(out, case):
    # A source-only mutation must still link against the exact same
    # layout, comparison and quorum translations as the original.
    for m in ("Cpp", "Layout", "Comparisons"):
        ensure(digest(case / (m + ".v")) == digest(out / (m + ".v")), f"mutation changed {m}")
    for m in ("Machine", "Cpp", "Masks", "Quorum", "Spec", "Memory", "Layout",
              "Comparisons", "Primitives", "Access"):
        shutil.copy(out / (m + ".vo"), case)


def stale_control(out, tools, cmds):
    case = out / "stale-read"
    include = case / "include"
    shutil.copytree(ROOT / "include", include)
    replace_once(include / "ramune/types.hpp", "        readable = {};", "")
    debug = {name: dict(cmd, flags=[f"-I{include}", *cmd["flags"], "-UNDEBUG"])
             for name, cmd in cmds.items()}
    production(case, debug, False)
    ensure(digest(case / "Source.v") != digest(out / "Source.v"), "ignored effects.reset mutation")
    source_dependencies(out, case)
    for m in ("Source", "Ring", "Bounds", "Append", "Issue"):
        if m != "Source":
            shutil.copy(out / (m + ".v"), case)
        compile_proof(case, tools, m)
    witness = """forall choose c o,
  let failed := set_c_state c phase_failed in
  let old := set_out_readable o (mk_read_barrier 3 4) in
  let '(_,q,s) := src_core_step_pump choose failed tt old in
  s = status_failed /\\ out_readable q = mk_read_barrier 3 4"""
    (case / "Witness.v").write_text(f"Require Import Source.\nExample stale : {witness}.\n"
                                    "Proof. intros;split;reflexivity. Qed.\n")
    compile_proof(case, tools, "Witness")
    rejection(out, tools, case, "Step", "StepSource", "Unable to unify")
    return dict(failure="Step.StepSource", counterexample=witness)


def spec_control(out, tools):
    case = out / "spec-tie"
    case.mkdir()
    for module in out.glob("*.tla"):
        shutil.copy(module, case)
    replace_once(case / "Voters.tla", "* 2 > Cardinality(c)", "* 2 >= Cardinality(c)")
    translate_spec(case, tools, tla.SIGNATURES, "Spec")
    ensure(digest(case / "Spec.v") != digest(out / "Spec.v"), "ignored TLA+ majority mutation")
    for m in ("Machine", "Cpp", "Masks"):
        shutil.copy(out / (m + ".vo"), case)
    compile_proof(case, tools, "Spec")
    witness = "cpp_quorum 3 0 1 = false /\\ Quorum (Sets (ids 3) (ids 0)) (ids 1) = true"
    (case / "Witness.v").write_text("Require Import Machine Cpp Spec.\n"
                                    f"Example tie : {witness}.\nProof. vm_compute;auto. Qed.\n")
    compile_proof(case, tools, "Witness")
    rejection(out, tools, case, "Quorum", "MajoritySource", "Error: Tactic failure:")
    return dict(failure="Quorum.MajoritySource", counterexample=witness)


def width_control(out, tools, cmd):
    # Do not execute this version. A 32-bit left operand cannot be
    # shifted by 63 even though erasing the casts would hide the error.
    case = out / "shift-width"
    include = case / "include"
    shutil.copytree(ROOT / "include", include)
    replace_once(include / "ramune/types.hpp", "members{1} <<", "1 <<")
    unit = dump(cmd, "core.cpp", [f"-I{include}"])
    try:
        quorum.translate(unit, case / "Cpp.v")
    except ValueError as e:
        error = str(e)
        ensure("quorum shift requires a 64-bit unsigned operand" in error, error)
        (case / "rejection.txt").write_text(error + "\n")
    else:
        raise RuntimeError("accepted a narrowed shift operand")
    shutil.copy(out / "Machine.vo", case)
    witness = "node 64 /\\ 64 - 1 < 64 /\\ ~ (64 - 1 < 32)"
    (case / "Witness.v").write_text(f"Require Import Machine.\nExample width : {witness}.\n"
                                    "Proof. unfold node;lia. Qed.\n")
    compile_proof(case, tools, "Witness")
    say("Rejected shift-width during Clang translation. Checked the ID 64 witness.")
    return dict(failure=error, counterexample=witness)


def subscript_control(out, tools, cmd):
    # Both arms return precisely the original result. Only the generated
    # initialized-range obligation should detect the invalid comparison.
    case = out / "unused-read"
    include = case / "include"
    shutil.copytree(ROOT / "include", include)
    replace_once(include / "ramune/detail/replication.hpp", "return values[0];",
                 "return values[1] <= values[1] ? values[0] : values[0];")
    quorum.translate(dump(cmd, "core.cpp", [f"-I{include}"]), case / "Cpp.v")
    for module in ("Machine", "Spec", "Masks"):
        shutil.copy(out / (module + ".vo"), case)
    for module in ("Cpp", "Quorum", "Selection", "Threshold"):
        if module != "Cpp":
            shutil.copy(out / (module + ".v"), case)
        compile_proof(case, tools, module)
    witness = """forall choose n, let b := fill 64 (fun _ => n) [1] in
  cpp_select choose b = n /\\ ~ ok_select b"""
    (case / "Witness.v").write_text(f"Require Import Machine Cpp.\nExample read : {witness}.\n"
                                    "Proof. intros;split;[reflexivity|unfold ok_select,count,fill;cbn;intuition lia]. Qed.\n")
    compile_proof(case, tools, "Witness")
    rejection(out, tools, case, "PilotSafety", "SelectionDefined", "expected to have type")
    return dict(failure="PilotSafety.SelectionDefined", counterexample=witness)


def release_control(out, tools, cmds):
    # The extra read has no effect on any return value. It is invalid
    # after clear(), so the release and erased debug requirements differ.
    case = out / "release-access"
    include = case / "include"
    shutil.copytree(ROOT / "include", include)
    replace_once(include / "ramune/types.hpp", "        sends.clear();",
                 "        sends.clear();\n#ifdef NDEBUG\n        if (sends[0].seq) {}\n#endif")
    for f in ("Source.v", "Erased.release", "Layout.v", "Comparisons.v", "Cpp.v"):
        shutil.copy(out / f, case)
    release = {k: dict(c, flags=[f"-I{include}", *c["flags"], "-DNDEBUG"])
               for k, c in cmds.items()}
    instances = production(case, release, True)
    try:
        assertion_modes(case, instances)
    except RuntimeError as e:
        error = str(e)
        ensure(error == "NDEBUG changes obligations beyond assertion erasure", error)
        (case / "rejection.txt").write_text(error + "\n")
    else:
        raise RuntimeError("accepted release-only access after sends.clear()")
    source_dependencies(out, case)
    shutil.copy(case / "Source.release", case / "Mutant.v")
    compile_proof(case, tools, "Mutant")
    witness = "forall o, src_effects_reset o = empty_effects /\\ ~ req_effects_reset o"
    (case / "Witness.v").write_text(f"Require Import Mutant.\nExample invalid_read : {witness}.\n"
                                    "Proof. intros;split;[reflexivity|change (~ 0 < 0);lia]. Qed.\n")
    compile_proof(case, tools, "Witness")
    say("Rejected release-access after sends.clear() with a checked counterexample.")
    return dict(failure=error, counterexample=witness)


def initialization_control(out, tools, cmds, *, origin):
    # The unsafe C++ is parsed only. Check a path prefix ending at the
    # missing store, including the early return inside the lookup loop.
    if origin:
        case = out / "missing-origin"
        file, line = "core.cpp", "            origin = i;"
        path = "init_core_config_at_origin"
        tail = "[assign_local; read_local; read_local]"
        proof = """apply path_seq with (xs := [fresh_local])
        (ys := [read_local; assign_local; read_local; read_local]);[constructor|].
      apply path_seq with (xs := [read_local; assign_local; read_local])
        (ys := [read_local]);[|constructor].
      apply path_seq with (xs := []) (ys := [read_local; assign_local; read_local]);
        [apply path_right;constructor|].
      apply path_seq with (xs := [read_local]) (ys := [assign_local; read_local]).
      - apply path_more with (xs := [read_local]) (ys := []);
          [apply path_left;constructor|constructor].
      - apply path_seq with (xs := [assign_local]) (ys := [read_local]);constructor."""
    else:
        case = out / "missing-through"
        file, line = "replication.cpp", "            through = start();"
        path = "init_core_replicate_through"
        tail = "[]"
        proof = """apply path_left.
      apply path_seq with (xs := [fresh_local]) (ys := [read_local]);[constructor|].
      apply path_seq with (xs := []) (ys := [read_local]);[apply path_left|];constructor."""
    src = case / "src"
    shutil.copytree(ROOT / "src", src)
    replace_once(src / file, line, "")
    debug = {k: dict(c, flags=[*c["flags"], "-UNDEBUG"]) for k, c in cmds.items()}
    production(case, debug, False, source=src)
    ensure(digest(case / "Source.v") != digest(out / "Source.v"), f"ignored {case.name}")
    source_dependencies(out, case)
    compile_proof(case, tools, "Source")
    witness = f"""access_path {path} ([fresh_local; read_local] ++ {tail}) /\\
      access_run [fresh_local; read_local] false = None"""
    (case / "Witness.v").write_text(f"Require Import Source.\nExample missing : {witness}.\n"
                                    f"Proof. split;[|reflexivity]. {proof}\nQed.\n")
    compile_proof(case, tools, "Witness")
    rejection(out, tools, case, "Initialization", "LocalInitialization", "Unable to unify")
    return dict(failure="Initialization.LocalInitialization", counterexample=witness)


def controls(out, tools, cmds):
    cmd = cmds["core.cpp"]
    control(out, cmd, [], "0 4")
    result = {}
    for key, (header, before, after, module, obligation, output, witness) in MUTATIONS.items():
        case = out / key
        include = case / "include"
        shutil.copytree(ROOT / "include", include)
        target = include / "ramune" / header
        replace_once(target, before, after)
        flags = [f"-I{include}"]
        control(case, cmd, flags, output)
        quorum.translate(dump(cmd, "core.cpp", flags), case / "Cpp.v")
        ensure(digest(case / "Cpp.v") != digest(out / "Cpp.v"), f"{key} ignored")
        for dependency in ("Machine", "Masks", "Library", "Spec"):
            shutil.copy(out / (dependency + ".vo"), case)
        compile_proof(case, tools, "Cpp")
        (case / "Witness.v").write_text(
            "Require Import Machine Cpp Spec Library.\n"
            f"Example counterexample : {witness}.\nProof. vm_compute. split; reflexivity. Qed.\n")
        compile_proof(case, tools, "Witness")
        rejection(out, tools, case, module, obligation, "Error: Tactic failure:")
        result[key] = {"failure": f"{module}.{obligation}", "counterexample": witness,
                       "cpp_result": output}
    result["stale-read"] = stale_control(out, tools, cmds)
    result["spec-tie"] = spec_control(out, tools)
    result["shift-width"] = width_control(out, tools, cmd)
    result["unused-read"] = subscript_control(out, tools, cmd)
    result["release-access"] = release_control(out, tools, cmds)
    result["missing-origin"] = initialization_control(out, tools, cmds, origin=True)
    result["missing-through"] = initialization_control(out, tools, cmds, origin=False)
    return result


def verify(out, db):
    tools = locate_tools()
    inputs = report.snapshot(db, tools)
    cmds = inputs["compilation"]
    say(f"Extracting production C++ with {CLANG} and resolving TLA+ with SANY.")
    instances = extract(out, cmds)
    specification(out, tools)
    generated = hashes(out.glob("*.v"))
    say("Compiling proofs and replaying proof terms with coqchk.")
    claims = check_proofs(out, tools)
    negatives = controls(out, tools, cmds)
    say("Replaying production calls with the OCaml extraction of the current core.")
    samples = replay.compare(out, tools, cmds)
    say(f"Compared {samples['rows']} constructor and step calls, including all 12 event types.")
    report.publish(out, db, inputs, generated, instances, claims, TRUST, negatives, samples)
    report.validate(out, db, tools, claims, TRUST)
    say(f"Checked {len(claims)} named results. No global axioms.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, required=True, help="CMake build directory")
    parser.add_argument("--check-report", action="store_true",
                        help="verify report freshness without repeating the proofs")
    args = parser.parse_args()
    build = args.build.resolve()
    target = build / "source-proof"
    with (build / ".source-proof.lock").open("w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if args.check_report:
            report.validate(target, build / "compile_commands.json", locate_tools(), claim_names(), TRUST)
            say("Proof inputs, checked statements and recorded outputs match the current build.")
            return
        if target.exists():
            ensure((target / ".ramune").is_file(), f"unrecognized output directory {target}")
            shutil.rmtree(target)
        with tempfile.TemporaryDirectory(prefix="proof-", dir=build) as work:
            out = Path(work) / "result"
            out.mkdir()
            (out / ".ramune").touch()
            verify(out, build / "compile_commands.json")
            out.rename(target)
    say(f"Source proof report at {target}/report.json")


if __name__ == "__main__":
    main()

Require Export RunProof Reborrow.
Local Opaque ids Quorum tip.

Lemma preserved_room c d k q xs :
  c_opt d = c_opt c -> can_reborrow c -> application_step c d k q xs ->
  can_reborrow d.
Proof.
  intros Opt Prior [Application Span].
  destruct Span as [[Empty Idle]|[_ [_ [_ [Room _]]]]];[|exact Room].
  destruct (truth k) eqn:Done.
  - unfold can_reborrow. rewrite Idle. apply Nat.le_0_l.
  - destruct (out_restore q).
    + unfold can_reborrow;rewrite Idle,(proj1 (proj2 Application)). apply Nat.le_0_l.
    + unfold can_reborrow,contiguous_room in *. rewrite Idle,Application,Opt. exact Prior.
Qed.

Definition allocated cluster :=
  forall n, node n -> can_reborrow (engine (machines cluster n)).

Lemma still_allocated cluster n site messages :
  allocated cluster -> can_reborrow (engine site) ->
  allocated (new_site cluster n site messages).
Proof.
  intros Prior Here m N. cbn [new_site machines]. unfold update.
  destruct (Nat.eqb_spec m n);[exact Here|now apply Prior].
Qed.
Lemma no_pending_span o r c :
  restored o r c -> can_reborrow c.
Proof.
  intro Boot. unfold can_reborrow. rewrite (restart_frame _ _ _ Boot). apply Nat.le_0_l.
Qed.

Theorem AllocationInvariant setup gid g actions cluster s events :
  simulates setup gid g actions cluster s events -> allocated cluster.
Proof.
  intro Sim. induction Sim as [Boot|actions before s events action next z trace Old IH Step Move Prefix Play].
  - intros n N. exact (no_pending_span _ _ _ (proj1 (proj2 (InitialSource _ (configured _ _ _ Boot n N))))).
  - pose proof (verified_action _ _ _ _ _ Move) as Action.
    destruct Step as [n c v prior choose e old d q status N Site Law Room Origin Ready Allowed Call|
      n c v prior u N Site Device|n c v prior o N Site Ready Options Same Fresh].
    all: pose proof (IH n N) as Valid;rewrite Site in Valid;apply still_allocated;[exact IH|].
    + destruct Action as [_ [_ [_ [_ [_ [Opt [_ [xs [_ App]]]]]]]]].
      exact (preserved_room _ _ _ _ _ Opt Valid App).
    + exact Valid.
    + pose proof (proj1 (now_related _ _ _ _ _ _ _ Old)) as Group.
      pose proof (group_sites _ _ _ Group n N) as State;rewrite Site in State.
      destruct (present_core _ _ _ _ _ State) as [goals [xs Prev]].
      destruct (resident_media _ _ _ _ _ _ Prev) as [Image [_ [Genesis _]]].
      pose proof (open_again _ _ _ _ Same Image) as Disk.
      pose proof (eq_trans (volume_initial _ _ Same) Genesis) as Shared.
      exact (no_pending_span _ _ _ (proj1 (proj2 (MediaRestart _ _ _
        (archive_ok _ (group_world _ _ _ Group)) Options Shared Disk)))).
Qed.
Definition pending_span c xs :=
  mk_application (c_applied c + 1) (interval xs (c_applied c) (c_dispatched c)).
Definition outstanding c := stopped c = false /\ c_dispatched c <> 0.
Definition pending_contract (s : scene) c :=
  let a := src_core_pending_application c in
  req_core_pending_application c /\ req_application_last a /\
  src_application_last a = (if stopped c then 0 else c_dispatched c) /\
  (outstanding c -> c_applied c < c_dispatched c <= c_commit c /\
    exists xs, covered s xs (c_dispatched c) /\ a = pending_span c xs) /\
  (~outstanding c -> a = empty_application).

Lemma pending_value c xs :
  displays c xs -> cursors c -> can_reborrow c -> outstanding c ->
  src_core_pending_application c = pending_span c xs.
Proof.
  intros Log Position Room [Live Busy].
  rewrite (proj1 (proj2 (ReborrowSource _ (display_log _ _ Log) Position Room))).
  unfold reborrowed. rewrite Live,(proj2 (truth_spec _) Busy).
  destruct Position as [Base Applied Commit [Zero|Bounds]];[contradiction|].
  unfold pending_span. rewrite <-(segment_exact _ _ _ _ Log Base
    (conj (Nat.lt_le_incl _ _ (proj1 Bounds)) (Nat.le_trans _ _ _ (proj2 Bounds) Commit))).
  reflexivity.
Qed.

Lemma no_active_span c xs :
  displays c xs -> cursors c -> can_reborrow c ->
  ~ outstanding c -> src_core_pending_application c = empty_application.
Proof.
  intros Log Position Room NoneOpen.
  rewrite (proj1 (proj2 (ReborrowSource _ (display_log _ _ Log) Position Room))).
  unfold reborrowed. unfold outstanding in NoneOpen.
  destruct (stopped c);rewrite ?orb_true_r;try reflexivity.
  destruct (truth (c_dispatched c)) eqn:K;[|reflexivity].
  apply truth_spec in K;exfalso;apply NoneOpen;now split.
Qed.

Theorem PendingView setup gid g actions cluster s events n :
  simulates setup gid g actions cluster s events -> node n ->
  pending_contract s (engine (machines cluster n)).
Proof.
  intros Sim N. pose proof (AllocationInvariant _ _ _ _ _ _ _ Sim n N) as Room.
  pose proof (proj1 (now_related _ _ _ _ _ _ _ Sim)) as Group.
  destruct (present_core _ _ _ _ _ (group_sites _ _ _ Group _ N)) as [goals [xs State]].
  pose proof (site_log _ _ _ (resident_log _ _ _ _ _ _ State)) as Log.
  pose proof (proj2 (proj2 (proj2 (resident_media _ _ _ _ _ _ State)))) as P.
  pose proof (site_application _ _ _ P) as Pos.
  destruct (ReborrowSource _ (display_log _ _ Log) Pos Room) as [Def [_ [Safe End]]].
  split;[exact Def|]. split;[exact Safe|]. split;[exact End|].
  split;[|exact (no_active_span _ _ Log Pos Room)].
  intro Open. destruct (cursor_busy _ Pos) as [Zero|Bound];[exact (False_rect _ (proj2 Open Zero))|].
  split;[exact Bound|]. exists xs;split;[exact (covered_down _ _ _ _ (site_committed _ _ _ P) (proj2 Bound))|].
  exact (pending_value _ _ Log Pos Room Open).
Qed.

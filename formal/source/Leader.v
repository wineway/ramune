Require Export Commit Delivery Proposal.
Require Import Cpp Spec Quorum.

Definition read_ready r n cfg :=
  truth (pending_round r) && (pending_barrier r <=? n) &&
  cpp_quorum (cfg_voters cfg) (cfg_next cfg) (pending_replies r).

Definition grants_read r n cfg :=
  pending_round r <> 0 /\ pending_barrier r <= n /\
  Quorum (family cfg) (ids (pending_replies r)) = true.

Theorem ReadSource r n cfg o : quorum_ok cfg -> word (pending_replies r) ->
  req_pending_read_advance r n cfg o /\
  (read_ready r n cfg = true <-> grants_read r n cfg) /\
  src_pending_read_advance r n cfg o =
    if read_ready r n cfg then
      (empty_pending_read,set_out_readable o (mk_read_barrier (pending_round r) (pending_barrier r)))
    else (r,o).
Proof.
  intros [V [_ Next]] Replies. split; [exact I|]. split; [|reflexivity].
  unfold read_ready, grants_read, family.
  rewrite !andb_true_iff, truth_spec, Nat.leb_le, QuorumSource by auto. tauto.
Qed.

Definition at_commit choose c :=
  if decides choose c then set_c_commit c (candidate choose c) else c.
Definition read_pass c := read_ready (c_read c) (c_applied c) (c_config c).
Definition answer_read c o :=
  if read_pass c then
    set_out_readable o (mk_read_barrier (pending_round (c_read c)) (pending_barrier (c_read c)))
  else o.
Definition after_read c :=
  if read_pass c then set_c_read c empty_pending_read else c.

Lemma no_resend c : c_resend c = false -> set_c_resend c false = c.
Proof. intro H. rewrite <- H. destruct c. reflexivity. Qed.

Lemma read_update c o :
  (let '(r,q) := src_pending_read_advance (c_read c) (c_applied c) (c_config c) o in
   (set_c_read c r,q)) = (after_read c, answer_read c o).
Proof.
  unfold src_pending_read_advance, after_read, answer_read.
  fold (read_ready (c_read c) (c_applied c) (c_config c)). fold (read_pass c).
  destruct (read_pass c); [reflexivity|]. destruct c. reflexivity.
Qed.

Lemma leader_write choose c o :
  req_core_advance_commit choose c ->
  src_core_advance_commit choose c =
    (if decides choose c then (set_c_commit c (candidate choose c),true) else (c,false)) ->
  c_resend c = false -> member c = true -> ~fresh_io o ->
  req_core_advance_leader choose c o /\
  src_core_advance_leader choose c o =
    (after_read (at_commit choose c),answer_read c o).
Proof.
  intros Def Commit Resend Member Busy.
  unfold fresh_io in Busy. apply truth_spec in Busy.
  unfold req_core_advance_leader, src_core_advance_leader, at_commit. rewrite Commit.
  unfold member in Member.
  destruct (decides choose c); cbn beta iota zeta delta [c_config c_opt c_resend set_c_commit];
    rewrite ?Member, Resend, ?Busy; cbn [andb negb].
  - split; [split; [auto|exact I]|].
    rewrite no_resend by exact Resend. exact (read_update (set_c_commit c (candidate choose c)) o).
  - split; [split; [auto|exact I]|].
    rewrite no_resend by exact Resend. apply read_update.
Qed.

Record leader_bounds c upper : Prop := {
  leader_last : upper <= c_last c;
  leader_log : retained c;
  leader_window : rep_ok (c_replication c);
  leader_self : node (opt_self (c_opt c));
  leader_quorum : quorum_ok (c_config c);
  leader_frontier : frontier_bound c upper;
  leader_applies : cursors c;
  leader_commit : c_commit c <= upper;
  leader_budget : 0 < opt_apply_budget (c_opt c)
}.

Lemma after_read_delivers c : retained c -> cursors c ->
  retained (after_read c) /\ cursors (after_read c).
Proof.
  intros R C. unfold after_read. destruct (read_pass c); [|auto].
  destruct R, C. split; constructor; auto.
Qed.

Theorem LeaderWriteSource choose c o upper :
  nth_element choose -> leader_bounds c upper -> open_gate c -> c_state c = phase_leader ->
  c_resend c = false -> member c = true -> ~fresh_io o ->
  let a := at_commit choose c in let b := after_read a in let u := answer_read c o in
  req_core_advance choose c o /\
  (decides choose c = true -> direct c (candidate choose c)) /\
  c_commit b <= upper /\ retained b /\ cursors b /\
  let '(d,q) := src_core_advance choose c o in scheduled b u d q.
Proof.
  intros Law [Bound Log Window Self Voters Frontiers Positions End Budget]
    Gate Leader Resend Member Busy.
  destruct (CommitSource _ _ _ Law Log Window Self Voters Frontiers Bound)
    as [Def [Commit Decision]].
  destruct (leader_write _ _ _ Def Commit Resend Member Busy) as [Safe Result].
  intros a b u.
  assert (Validity : retained a /\ cursors a /\ c_commit a <= upper).
  { unfold a, at_commit. destruct (decides choose c) eqn:D; [|auto].
    specialize (Decision eq_refl). destruct Decision as [[G _ L _] T].
    split; [destruct Log;constructor;auto|].
    split; [|exact T]. destruct Positions.
    constructor; cbn [c_commit c_dispatched c_applied set_c_commit]; auto;lia. }
  destruct Validity as [LogA [CursA Tip]].
  destruct (after_read_delivers a LogA CursA) as [LogB CursB].
  assert (Limit : c_commit b <= upper) by
    (unfold b,after_read; destruct (read_pass a); exact Tip).
  assert (BudgetB : 0 < opt_apply_budget (c_opt b)).
  { unfold b, after_read, a, at_commit. destruct (decides choose c); destruct (read_pass _); exact Budget. }
  destruct (ApplicationSource b u LogB CursB BudgetB) as [Schedule Output].
  unfold req_core_advance, src_core_advance, src_write_barrier_state.
  unfold open_gate in Gate. rewrite Gate, Leader. cbn [gate_phase_open phase_leader].
  rewrite Result. fold a. fold b. fold u.
  split; [split; [exact I|now split]|].
  split; [intro E;exact (proj1 (Decision E))|]. split; auto. split; auto. split; auto.
  destruct (src_core_schedule_application b u); exact Output.
Qed.

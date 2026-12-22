Require Export Decision.
Require Import Cpp Contracts Threshold.

Record deliverable c : Prop := {
  deliver_log : retained c;
  deliver_cursors : cursors c;
  deliver_budget : 0 < opt_apply_budget (c_opt c)
}.
Lemma leader_delivery c : leader_state c -> deliverable c.
Proof. intro L. exact (Build_deliverable c (primary_log _ L) (primary_cursors _ L)
  (budget_ok _ (primary_options _ L))). Qed.
Lemma reset_delivery c : deliverable c -> deliverable (reset c phase_follower).
Proof.
  intros [R [A B L Busy] Size]. constructor;[now apply (same_storage c)| |exact Size].
  constructor;[exact A|exact B|exact L|exact Busy].
Qed.

Definition learn_commit c :=
  set_c_commit c (Nat.max (c_commit c) (Nat.min (c_learned c) (c_durable c))).
Lemma learn_delivery c : deliverable c -> c_durable c <= c_last c -> deliverable (learn_commit c).
Proof.
  intros [R [A B L Busy] Size] D. constructor;[now apply (same_storage c)| |exact Size].
  unfold learn_commit. constructor;[exact A| | |];
    cbn [c_applied c_commit c_last c_dispatched set_c_commit];lia.
Qed.

Inductive driveable c : Prop :=
| is_waiting : closed_gate c -> driveable c
| is_draining : draining c -> driveable c
| is_following : open_gate c -> (c_state c = phase_follower \/ c_state c = phase_pre_candidate) ->
    deliverable c -> c_durable c <= c_last c -> driveable c
| is_running : open_gate c -> c_state c = phase_candidate -> deliverable c -> driveable c
| is_leading : open_gate c -> c_state c = phase_leader ->
    leader_state c -> driveable c.

Definition elects_commit choose c a advanced :=
  (a,advanced) = commit_motion choose c /\ leader_state a /\
  (advanced = true -> direct c (c_commit a)).
Inductive movement choose c o : core_t -> effects_t -> Prop :=
| await_write : closed_gate c -> movement choose c o c o
| drain_ordinary : draining c -> c_last c <> c_durable c -> movement choose c o c o
| issue_ballot : draining c -> c_last c = c_durable c ->
    movement choose c o (submit_write c (hard_write c)) (set_out_io o (hard_write c))
| learn_commitment d q : open_gate c ->
    (c_state c = phase_follower \/ c_state c = phase_pre_candidate) ->
    scheduled (learn_commit c) o d q -> movement choose c o d q
| await_votes d q : open_gate c -> c_state c = phase_candidate ->
    scheduled c o d q -> movement choose c o d q
| relinquish a growth d q : open_gate c -> c_state c = phase_leader ->
    elects_commit choose c a growth -> removed a growth = true ->
    scheduled (reset a phase_follower) o d q -> movement choose c o d q
| govern a growth z r d q : open_gate c -> c_state c = phase_leader ->
    elects_commit choose c a growth -> removed a growth = false ->
    continuation a o z r -> scheduled z r d q -> movement choose c o d q.

Lemma lead_and_schedule choose c o :
  nth_element choose -> open_gate c -> c_state c = phase_leader ->
  leader_state c ->
  req_core_advance choose c o /\
  let '(d,q) := src_core_advance choose c o in movement choose c o d q.
Proof.
  intros Law Open Leader L.
  destruct (AdvanceLeaderSource choose _ o Law L) as [Def [E Post]].
  unfold req_core_advance,src_core_advance,src_write_barrier_state.
  unfold open_gate in Open. rewrite Open,Leader.
  cbn [gate_phase_open phase_leader]. rewrite E.
  destruct (leader_result choose c o) as [z r].
  destruct (commit_motion choose c) as [a growth] eqn:Commit.
  destruct Post as [Primary [Cert Action]].
  assert (Direct : elects_commit choose c a growth) by (split;[auto|auto]).
  assert (Ready : deliverable z).
  { destruct (removed a growth).
    - destruct Action as [-> _]. now apply reset_delivery,leader_delivery.
    - destruct Action as [b [w [e [u [_ [_ [_ [_ [_ [Z _]]]]]]]]]]. now apply leader_delivery. }
  destruct Ready as [R K Budget].
  destruct (ApplicationSource z r R K Budget) as [Safe Scheduled].
  destruct (src_core_schedule_application z r) as [d q].
  split;[split;[exact I|now split]|].
  destruct (removed a growth) eqn:Removed.
  - destruct Action as [-> ->]. exact (relinquish _ _ _ _ _ _ _ Open Leader Direct Removed Scheduled).
  - exact (govern _ _ _ _ _ _ _ _ _ Open Leader Direct Removed Action Scheduled).
Qed.

Theorem AdvanceSource choose c o :
  nth_element choose -> driveable c ->
  req_core_advance choose c o /\
  let '(d,q) := src_core_advance choose c o in movement choose c o d q.
Proof.
  intros Law Bounds. destruct Bounds as [Closed|Drain|Open Role Ready D|Open Role Ready|Open Role L].
  - destruct (AdvanceSubmitted choose c o Closed) as [Def E].
    rewrite E. split;[auto|now apply await_write].
  - destruct (AdvanceDraining choose c o Drain) as [Def E]. rewrite E.
    split;[auto|]. destruct (Nat.eqb_spec (c_last c) (c_durable c)).
    + now apply issue_ballot.
    + now apply drain_ordinary.
  - destruct (learn_delivery _ Ready D) as [Log C Budget].
    destruct (ApplicationSource _ o Log C Budget) as [Def Post].
    unfold req_core_advance,src_core_advance,src_write_barrier_state.
    unfold open_gate in Open. rewrite Open.
    destruct Role as [F|F];rewrite F;cbn [gate_phase_open phase_follower phase_pre_candidate];
      fold (learn_commit c);destruct (src_core_schedule_application (learn_commit c) o) as [d q];
      split;[split;[exact I|exact Def]|apply learn_commitment;auto|split;[exact I|exact Def]|apply learn_commitment;auto].
  - destruct Ready as [Log C Budget].
    destruct (ApplicationSource _ o Log C Budget) as [Def Post].
    unfold req_core_advance,src_core_advance,src_write_barrier_state.
    unfold open_gate in Open. rewrite Open,Role. cbn [gate_phase_open phase_candidate].
    destruct (src_core_schedule_application c o) as [d q]. split;[split;[exact I|auto]|].
    now apply await_votes.
  - now apply lead_and_schedule.
Qed.

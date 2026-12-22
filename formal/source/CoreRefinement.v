Require Export Resident.
Require Import Contracts Threshold.
Local Opaque ids Quorum.

Definition delivered_io c v e q :=
  if stopped c then v else emit_io (receive_completion c v e) q.

Definition record_changes s z query vote :=
  decision_change s z vote /\ mark_change s z query.

Lemma record_steps s z query vote :
  record_changes s z query vote -> decision_step s z.
Proof.
  destruct vote;intros [Change _];[destruct Change as [d [Dec _]];right;now exists d|now left].
Qed.
Lemma recorded_between (s z w:world) query vote :
  onward s z -> decisions z = decisions s -> mark_change s z query ->
  movement_record z w vote -> record_changes s w query vote.
Proof.
  intros P Dec Q [Votes [Inv _]]. split.
  - destruct vote;[|exact (eq_trans Votes Dec)].
    destruct Votes as [d [D [Eq Time]]]. exists d;split;[now rewrite D,Dec|].
    split;[exact Eq|]. pose proof (later _ _ P);lia.
  - destruct query;unfold mark_change in *;now rewrite Inv.
Qed.

Definition advanced_state choose s pool goals c v e d q status :=
  (stopped d = true -> q = empty_effects) /\ c_opt d = c_opt c /\
  exists z ys, coherent z /\ changes_at (here c) s z /\
    (record_changes s z (source_query c e status) (source_commit choose c e) /\
      records_data s z (source_offer c e status)) /\
    resident z (stream pool q) (goals_after goals c e status) d ys (delivered_io c v e q) /\
    authentic z (stream pool q) /\ reported_read z d q /\
    application_step c d (completed_at e status) q ys.

Lemma silent_step choose s pool goals c d xs v e status :
  coherent s -> authentic s pool -> resident s pool goals d xs v ->
  same_application c d -> status <> status_ok -> source_commit choose c e = None ->
  delivered_io c v e empty_effects = v ->
  advanced_state choose s pool goals c v e d empty_effects status.
Proof.
  intros C Sent R [Opt [App Disp]] Bad Idle Device.
  assert (No : (status =? status_ok) = false) by now apply Nat.eqb_neq.
  assert (Goals : goals_after goals c e status = goals)
    by (destruct e;cbn [goals_after];now rewrite ?No).
  assert (K : completed_at e status = 0) by (destruct e;cbn [completed_at];now rewrite ?No).
  split;[reflexivity|]. split;[exact Opt|]. exists s,xs;split;[exact C|].
  split;[apply change_self|]. split.
  { rewrite Idle,(no_query _ _ _ Bad),(no_offer _ _ _ Bad).
    split;[now split|apply no_offers,no_data_change]. }
  rewrite Goals,K,Device.
  split;[exact R|]. split;[exact Sent|]. split;[now left|].
  split;[exact App|left;now split].
Qed.
Lemma successful_step s pool goals c v e b r choose d q status :
  coherent s -> authentic s pool -> startable c e ->
  handle c e empty_effects = (b,r,status) -> stopped b = false ->
  success_event s pool goals c v e b r status -> movement choose b r d q ->
  advanced_state choose s pool goals c v e d q status.
Proof.
  intros C Valid [_ [Running [Gate _]]] Call Good [Pre [z [xs [Z [By [[Dec [Q Data]] State]]]]]] Move.
  pose proof (retain_all _ _ _ C (changed _ _ _ By) Valid) as Old.
  destruct (MovementReplica _ _ _ _ _ _ _ _ _ _ Z Old State (pre_apply _ _ _ _ Pre)
    (pre_read _ _ _ _ Pre) Move) as [w [ys [W [After [Votes [[[New Sent] Read Idle] [Frame Output]]]]]]].
  pose proof (pre_options _ _ _ _ Pre) as Opt.
  split;[rewrite (site_running _ _ _ _ _ _ New);discriminate|].
  split;[rewrite (advanced_options _ _ _ _ Frame);exact Opt|].
  assert (Id : here b = here c) by (unfold here;now rewrite Opt).
  rewrite Id in After. exists w,ys;split;[exact W|].
  pose proof (change_trans _ _ _ _ By After) as All. split;[exact All|].
  split.
  { split.
    - unfold source_commit;rewrite Running,Gate,Call,Good.
      exact (recorded_between _ _ _ _ _ (future_stage _ _ (changed _ _ _ By)) Dec Q Votes).
    - exact (records_later _ _ _ _ Data (proj2 (proj2 Votes)) (persists _ _ (changed _ _ _ After))). }
  unfold delivered_io;rewrite Running.
  split;[exact (online _ _ _ _ _ _ New Idle)|].
  split;[exact (authentic_stream _ _ _ (retain_all _ _ _ C (changed _ _ _ All) Valid) Sent)|].
  split;[exact Read|exact (application_frame _ _ _ _ _ _ _ Pre Frame Output)].
Qed.
Lemma handler_running s pool goals c v e b r status :
  success_event s pool goals c v e b r status -> stopped b = false.
Proof.
  intros [_ [z [xs [_ [_ [_ [New _]]]]]]].
  exact (site_running _ _ _ _ _ _ New).
Qed.

Theorem RunningTransition s pool goals c xs v e choose d q status :
  coherent s -> authentic s pool -> replica s pool goals c xs v -> quiescent c ->
  settled v -> callback_allowed c v e -> supplied c pool e ->
  local_transition choose c e d q status -> advanced_state choose s pool goals c v e d q status.
Proof.
  intros C Sent R Idle Ready Allowed Source Step.
  pose proof (site_running _ _ _ _ _ _ R) as Live.
  destruct Step as [Bad|Live' Blocked|d q status Start Call Act Failed|
    b r d q status Start Call Act Good Advance Move].
  - congruence.
  - apply (silent_step _ _ _ _ _ _ _ _ _ _ C Sent (online _ _ _ _ _ _ R Idle));
      [repeat split|discriminate|unfold source_commit;now rewrite Live,Blocked|].
    unfold delivered_io;rewrite Live;destruct e;try reflexivity;discriminate.
  - destruct (HandlerReplica _ _ _ _ _ _ _ _ _ _ C R Ready Allowed Sent Source Start Act)
      as [OK|[-> [-> [-> [w [-> [IO Kind]]]]]]].
    + pose proof (handler_running _ _ _ _ _ _ _ _ _ OK);congruence.
    + apply (silent_step _ _ _ _ _ _ _ _ _ _ C Sent (offline _ _ _ _ _ _ R Idle));
        [repeat split|discriminate| |].
      * unfold source_commit;rewrite Live,Call,Failed;now destruct (excluded c _).
      * unfold delivered_io,receive_completion;now rewrite Live,IO.
  - destruct (HandlerReplica _ _ _ _ _ _ _ _ _ _ C R Ready Allowed Sent Source Start Act)
      as [OK|[-> _]];[exact (successful_step _ _ _ _ _ _ _ _ _ _ _ _ C Sent Start Call Good OK Move)|discriminate].
Qed.

Theorem CoreRefinement s pool goals c xs v e old choose :
  nth_element choose -> coherent s -> authentic s pool -> resident s pool goals c xs v ->
  settled v -> callback_allowed c v e -> supplied c pool e ->
  step_ok choose c e old /\
  let '(d,q,status) := step choose c e old in
  local_transition choose c e d q status /\ advanced_state choose s pool goals c v e d q status.
Proof.
  intros Law C Sent State Ready Allowed Origin.
  destruct State as [c xs v R Idle|c xs v R Idle].
  - destruct (LocalSource choose _ _ old Law (ReplicaBounds _ _ _ _ _ _ C R)
      (supplied_range _ _ _ _ Sent Origin)) as [Safe Post].
    split;[exact Safe|]. destruct (step choose c e old) as [[d q] status].
    split;[exact Post|exact (RunningTransition _ _ _ _ _ _ _ _ _ _ _ C Sent R Idle Ready Allowed Origin Post)].
  - destruct (StepFailure choose (set_c_state c phase_failed) e old eq_refl) as [Safe Fail].
    split;[exact Safe|]. rewrite Fail. split;[now apply failed_before|].
    apply (silent_step _ _ _ _ _ _ _ _ _ _ C Sent (offline _ _ _ _ _ _ R Idle));
      [repeat split|discriminate|reflexivity|reflexivity].
Qed.

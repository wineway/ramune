Require Export MemberAdvance.
Local Opaque ids Quorum.

Lemma authentic_stream s pool o :
  authentic s pool -> authentic s (out_sends o) -> authentic s (stream pool o).
Proof. intros A B. apply Forall_app;auto. Qed.
Lemma propagate_decision (s z w : world) vote :
  movement_record s z vote -> movement_record z w None -> movement_record s w vote.
Proof.
  intros [Dec [Read First]] [Same [Keep Second]]. change (decisions w = decisions z) in Same.
  split;[destruct vote;unfold decision_change in *;now rewrite Same|].
  split;[now rewrite Keep|exact (no_data_trans _ _ _ First Second)].
Qed.

Theorem MovementReplica s pool goals v c o xs choose d q :
  coherent s -> authentic s pool -> effects_state s pool goals v c o xs ->
  out_apply o = empty_application -> out_readable o = empty_read_barrier ->
  movement choose c o d q -> moved s pool goals v c o d q (source_decision choose c).
Proof.
  intros C Valid State Empty Read Next.
  destruct Next as [Closed|Drain Longer|Drain Full|d q O F Step|d q O K Step|
    a growth d q O Role Commit Removed Step|a growth b r d q O Role Commit NotRemoved Act Step].
  - rewrite (not_deciding choose c ltac:(left;unfold open_gate;rewrite Closed;discriminate)).
    exact (scheduled_identity _ _ _ _ _ _ _ C State Empty Read (active_gate _ (or_intror Closed))).
  - rewrite (not_deciding choose c ltac:(left;unfold open_gate;rewrite Drain;discriminate)).
    exact (scheduled_identity _ _ _ _ _ _ _ C State Empty Read (active_gate _ (or_introl Drain))).
  - rewrite (not_deciding choose c ltac:(left;unfold open_gate;rewrite Drain;discriminate)).
    exact (DrainReplica _ _ _ _ _ _ _ C State Empty Read Drain Full).
  - rewrite (not_deciding choose c ltac:(right;destruct F as [->| ->];discriminate)).
    exact (FollowingReplica _ _ _ _ _ _ _ _ _ C State Empty Read F Step).
  - rewrite (not_deciding choose c ltac:(right;rewrite K;discriminate)).
    exact (ScheduleReplica _ _ _ _ _ _ _ _ _ _ _ _ None C (change_self _ _) (stationary_records _) Empty
      (prior_identity _ _) (passive_ready _ _ _ _ _ _ _ State Read ltac:(rewrite K;discriminate)) Step).
  - destruct State as [R Sent].
    destruct (CommitReplica _ _ _ _ _ _ _ _ _ C (authentic_stream _ _ _ Valid Sent) R O Role Commit)
      as [z [Z [By [Dec [New [Leadership [Open Prior]]]]]]].
    refine (ScheduleReplica _ _ _ _ _ _ _ _ _ xs _ _ _ Z By Dec Empty _ _ Step).
    + apply (prior_add _ _ _ _ _ _ (Prior o));repeat split;reflexivity.
    + apply passive_ready;[split;[exact (reset_replica _ _ _ _ _ _ New (or_introl Open))|
        exact (retain_all _ _ _ C (changed _ _ _ By) Sent)]|exact Read|discriminate].
  - destruct State as [R Sent].
    destruct (CommitReplica _ _ _ _ _ _ _ _ _ C (authentic_stream _ _ _ Valid Sent) R O Role Commit)
      as [z [Z [By [Dec [New [Leadership [Open Prior]]]]]]].
    destruct (ContinueReplica _ pool goals v _ _ _ _ _ Z
      (conj New (retain_all _ _ _ C (changed _ _ _ By) Sent))
      Leadership (proj1 (proj2 Commit)) Read Act)
      as [w [ys [W [After [Same [Final Frame]]]]]].
    assert (Id : here a = here c) by (unfold here;rewrite (advanced_options _ _ _ _ (ready_frame_of _ _ _ _ (Prior o)));reflexivity).
    rewrite Id in After.
    exact (ScheduleReplica _ _ _ _ _ _ _ _ _ _ _ _ _ W (change_trans _ _ _ _ By After)
      (propagate_decision _ _ _ _ Dec Same) Empty (prior_add _ _ _ _ _ _ (Prior o) Frame) Final Step).
Qed.

Definition application_step c d k q ys :=
  (match out_restore q with
   | Some snap => k = 0 /\ c_dispatched c = 0 /\ c_base d = Some snap /\
       c_applied d = snap_index snap /\ snap_index snap <= c_commit d
   | None => if truth k then c_dispatched c = k /\ c_applied d = k /\ c_applied c < k
             else c_applied d = c_applied c
   end) /\
  let prior := if truth k then 0 else c_dispatched c in
  ((out_apply q = empty_application /\ c_dispatched d = prior) \/
    (prior = 0 /\ c_applied d < c_dispatched d <= c_commit d /\
     c_dispatched d - c_applied d <= opt_apply_budget (c_opt d) /\ can_reborrow d /\
     out_apply q = mk_application (c_applied d + 1) (interval ys (c_applied d) (c_dispatched d)))).

Lemma application_frame c b d k r q ys :
  before_advance c b k r -> advance_frame b r d q ->
  no_span b d q \/ new_span b d q ys -> application_step c d k q ys.
Proof.
  intros [_ _ _ Apply] [_ App Base Commit Restore] Spans.
  unfold application_step;cbn zeta. unfold application_update in Apply.
  rewrite Restore.
  assert (Old : c_dispatched b = (if truth k then 0 else c_dispatched c)).
  { destruct (out_restore r).
    - destruct Apply as [-> [Idle [Busy _]]]. now rewrite Idle,Busy.
    - destruct (truth k);tauto. }
  split.
  - rewrite App,Base. destruct (out_restore r).
    + destruct Apply as [K [Idle [_ [Snap [Through End]]]]].
      rewrite End in Commit. tauto.
    + destruct (truth k);tauto.
  - rewrite <-Old;exact Spans.
Qed.

Require Export SendStep.
Local Opaque ids Quorum.

Definition save_goal goals c target :=
  catching (term c) target (c_last c) :: goals.

Lemma learner_authority s pool goals c xs target :
  authority s pool goals c xs -> c_state c = phase_leader -> target_ok (catch_up c target) ->
  word target -> 0 < c_last c ->
  authority s pool (save_goal goals c target) (catch_up c target) xs.
Proof.
  intros A Role Policy Width Positive.
  pose proof (phase_serving _ _ _ _ _ A Role) as L.
  apply leader_authority;[exact Role|exact (phase_window _ _ _ _ _ A)|exact (phase_mask _ _ _ _ _ A)|].
  constructor.
  - exact (leads_log _ _ _ _ _ L).
  - exact (leads_cut _ _ _ _ _ L).
  - exact (leads_decision _ _ _ _ _ L).
  - exact (leads_order _ _ _ _ _ L).
  - apply (traffic_frame c _ _ _ (leads_packets _ _ _ _ _ L) (incl_refl _));reflexivity.
  - exact Policy.
  - exact Width.
  - intro Active;exists (c_last c). split;[now left|].
    split;[split;[exact Positive|apply le_n]|now right].
  - exact (leads_tags _ _ _ _ _ L).
  - exact (leads_mask _ _ _ _ _ L).
  - exact (leads_read _ _ _ _ _ L).
Qed.

Theorem EnrollReplica s pool goals c xs v change d q status :
  coherent s -> replica s pool goals c xs v -> word (change_voters change) ->
  reconfigured c (change_voters change) d q status ->
  success_event s pool goals c v (OnReconfigure change) d q status.
Proof.
  intros C R Width [Result Action].
  unfold success_event;cbn [goals_after receive_completion completed_at].
  destruct (Nat.eqb_spec status status_ok) as [Ok|Other];[|destruct Action as [-> ->];exact (no_action _ _ _ _ _ _ C R)].
  rewrite Result in Ok. destruct Action as [Enrolled _].
  pose proof (ReplicaBounds _ _ _ _ _ _ C R) as B.
  destruct (proj1 (ChangeAdmission _ _ (state_log _ B)) Ok) as [Role [_ [_ [Positive _]]]].
  pose proof (cursor_tip _ (state_cursors _ B)) as Tip.
  pose proof (new_target _ _ (state_log _ B) (state_quorum _ B) (state_target _ B) Ok) as Policy.
  set (target := change_voters change) in *.
  set (b := catch_up c target) in *.
  set (next := save_goal goals c target).
  assert (Base : replica s pool next b xs v).
  { apply (same_replica _ _ _ _ _ _ _ _ _ R);try reflexivity;[constructor;auto|now left|].
    exact (learner_authority _ _ _ _ _ _ (replica_office _ _ _ _ _ _ R) Role Policy Width ltac:(lia)). }
  pose proof (replica_office _ _ _ _ _ _ Base) as A.
  pose proof (phase_serving _ _ _ _ _ A Role) as L.
  pose proof (proj1 (proj2 (proj2 (learner_set c target Width)))) as Nodes.
  apply (handler_shift s pool next c b _ _ _ _ ltac:(repeat split)).
  apply (sent_handler _ _ _ _ _ _ _ _ C Base Role
    (learner_frame _ _ _ _ _ Enrolled) (proj1 (learner_serial _ _ _ _ _ Enrolled))
    (learner_window _ _ _ _ _ Enrolled) (learner_pipe _ _ _ _ _ Enrolled)
    (traffic_learn b pool empty_effects _ _ _ (leads_packets _ _ _ _ _ L) Enrolled)
    (learner_effect _ _ _ _ _ Enrolled)).
  exact (LearnerPackets _ _ _ empty_effects _ _ _ (replica_sender _ _ _ _ _ _ Base Role)
    (phase_window _ _ _ _ _ A) (leads_order _ _ _ _ _ L) Nodes (Forall_nil _)
    (learner_trace _ _ _ _ _ Enrolled)).
Qed.

Require Export ScheduleStep.
Local Opaque ids Quorum.

Lemma idle_emit s c xs v o :
  registry s -> journal s c xs (emit_io v o) ->
  open_gate c \/ draining c -> length xs = c_last c -> c_last c = c_durable c ->
  emit_io v o = v.
Proof.
  intros R J Mode Size Full.
  pose proof (proj1 (proj2 (journal_idle _ _ _ _ R J Mode Size Full))) as Empty.
  unfold emit_io in *. destruct (truth _) eqn:Has;[|reflexivity].
  change (waiting v ++ [out_io o] = []) in Empty. apply app_eq_nil in Empty;intuition discriminate.
Qed.

Lemma active_gate c : draining c \/ closed_gate c -> quiescent c.
Proof.
  unfold quiescent. intros [D|G] O.
  - unfold draining,open_gate in *;rewrite D in O;discriminate.
  - exfalso;exact (no_queue _ G (or_introl O)).
Qed.

Theorem DrainReplica s pool goals v c o xs :
  coherent s -> effects_state s pool goals v c o xs -> out_apply o = empty_application ->
  out_readable o = empty_read_barrier -> draining c -> c_last c = c_durable c ->
  moved s pool goals v c o (submit_write c (hard_write c)) (set_out_io o (hard_write c)) None.
Proof.
  intros C [R Sent] Span Read Drain Full.
  rewrite (idle_emit _ _ _ _ _ (archive_ok _ C) (replica_journal _ _ _ _ _ _ R)
    (or_intror Drain) (local_length _ _ _ (replica_log _ _ _ _ _ _ R)) Full) in R.
  exists s,xs. split;[exact C|]. split;[apply change_self|]. split;[apply stationary_records|].
  split.
  - constructor.
    + split;[|exact Sent]. rewrite emit_active by discriminate.
      exact (BallotSubmission _ _ _ _ _ _ C R Drain Full).
    + left;exact Read.
    + apply active_gate;right;reflexivity.
  - split;[constructor;reflexivity|left;now split].
Qed.

Lemma follower_learns s pool goals c xs v :
  replica s pool goals c xs v ->
  (c_state c = phase_follower \/ c_state c = phase_pre_candidate) ->
  replica s pool goals (learn_commit c) xs v.
Proof.
  intros R Role.
  apply (frame_replica _ _ _ _ _ _ _ _ _ R);[constructor;auto| |].
  - destruct (replica_positions _ _ _ _ _ _ R) as [D K Com Learn Ack].
    constructor;[exact D| | |exact Learn|exact Ack].
    + pose proof (cursor_tip _ K). apply (monotone_cursors _ _ K);try reflexivity;
        unfold learn_commit;cbn [set_c_commit c_commit c_last];lia.
    + exact (covered_max _ _ _ _ Com (covered_down _ _ _ _ Learn (Nat.le_min_l _ _))).
  - pose proof (replica_office _ _ _ _ _ _ R) as A.
    apply follower_authority;[exact Role|exact (phase_window _ _ _ _ _ A)|
      exact (phase_mask _ _ _ _ _ A)|].
    exact (phase_idle _ _ _ _ _ A ltac:(destruct Role as [->| ->];discriminate)).
Qed.
Lemma passive_ready s pool goals c xs v o :
  effects_state s pool goals v c o xs -> out_readable o = empty_read_barrier ->
  c_state c <> phase_leader -> scheduled_state s pool goals v c o xs.
Proof.
  intros State Read Idle. constructor;[exact State|now left|].
  intro. exact (proj2 (proj2 (phase_idle _ _ _ _ _ (replica_office _ _ _ _ _ _ (proj1 State)) Idle))).
Qed.
Theorem FollowingReplica s pool goals v c o xs d q :
  coherent s -> effects_state s pool goals v c o xs -> out_apply o = empty_application ->
  out_readable o = empty_read_barrier ->
  (c_state c = phase_follower \/ c_state c = phase_pre_candidate) ->
  scheduled (learn_commit c) o d q -> moved s pool goals v c o d q None.
Proof.
  intros C [R Sent] Span Read Role Step.
  refine (ScheduleReplica _ _ _ _ _ _ _ _ _ xs _ _ None C (change_self _ _) (stationary_records _) Span _ _ Step).
  - constructor;try reflexivity. constructor;try reflexivity;apply Nat.le_max_l.
  - apply passive_ready;[split;[exact (follower_learns _ _ _ _ _ _ R Role)|exact Sent]|exact Read|].
    change (c_state c <> phase_leader). destruct Role as [->| ->];discriminate.
Qed.

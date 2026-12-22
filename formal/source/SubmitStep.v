Require Export Enrollment.
Local Opaque ids Quorum.

Lemma submitted_authority s pool goals c xs w :
  authority s pool goals c xs ->
  (io_type w = operation_hard \/ open_gate c) ->
  authority s pool goals (submit_write c w) xs.
Proof.
  intros A Kind. apply (copy_authority _ _ _ _ _ _ _ A (incl_refl _));try reflexivity.
  - apply Nat.le_succ_diag_r.
  - now left.
  - intros _ K. apply (standing_frame _ _ _ _ K);try reflexivity.
    + unfold draining;discriminate.
    + intros [O|[_ Pub]];[unfold open_gate in O;discriminate|].
      destruct Kind as [Hard|O];[|now left].
      change (io_type w = operation_publish) in Pub. rewrite Hard in Pub;discriminate.
Qed.
Lemma submitted_replica s pool goals c xs v w :
  replica s pool goals c xs v -> (io_type w = operation_hard \/ open_gate c) ->
  journal s (submit_write c w) xs (enqueue v w) ->
  escrow s (submit_write c w) xs ->
  replica s pool goals (submit_write c w) xs (enqueue v w).
Proof.
  intros [L P _ _ H A] Kind J E.
  constructor;try assumption.
  - apply (log_frame _ _ _ _ L);reflexivity.
  - apply (positions_frame _ _ _ _ P);try reflexivity;now left.
  - exact (submitted_authority _ _ _ _ _ _ A Kind).
Qed.

Theorem CheckpointReplica s pool goals c xs v ev d q status :
  coherent s -> replica s pool goals c xs v -> checkpointed c ev d q status ->
  handler_post s pool goals c v 0 d q.
Proof.
  intros C R A. unfold checkpointed,checkpoint_result in A.
  destruct (checkpoint_value ev) as [snap|].
  2: { injection A as -> -> ->. exact (no_action _ _ _ _ _ _ C R). }
  destruct (checked_image c snap) eqn:Checked.
  { injection A as -> -> ->. exact (no_action _ _ _ _ _ _ C R). }
  destruct (src_core_writing c) eqn:Writing.
  { injection A as -> -> ->. exact (no_action _ _ _ _ _ _ C R). }
  injection A as -> -> ->.
  apply (plain_handler _ _ _ _ _ _ _ xs);try reflexivity;[repeat split|exact C| |constructor].
  pose proof (idle_gate _ Writing) as O.
  apply (submitted_replica _ _ _ _ _ _ _ R (or_intror O)).
  - pose proof (replica_positions _ _ _ _ _ _ R) as P.
    exact (JournalPublish _ _ _ _ _ (archive_ok _ C) (replica_journal _ _ _ _ _ _ R)
      (site_log _ _ _ (replica_log _ _ _ _ _ _ R)) Writing Checked
      (covered_down _ _ _ _ (site_committed _ _ _ P) (cursor_commit _ (site_application _ _ _ P)))).
  - apply (checkpoint_gate _ _ _ snap);try reflexivity.
    + exact Checked.
    + exact (escrow_blank _ _ _ (replica_escrow _ _ _ _ _ _ R) O).
Qed.

Theorem BallotSubmission s pool goals c xs v :
  coherent s -> replica s pool goals c xs v -> draining c -> c_last c = c_durable c ->
  replica s pool goals (submit_write c (hard_write c)) xs (enqueue v (hard_write c)).
Proof.
  intros C R Drain Full.
  apply (submitted_replica _ _ _ _ _ _ (hard_write c) R (or_introl eq_refl)).
  - destruct R as [L P J E H A].
    apply (JournalHard _ _ _ _ (archive_ok _ C) J Drain Full (site_log _ _ _ L)
      (local_shape _ _ _ L) (local_cut _ _ _ P)).
    intro K. exact (wants_drain _ _ _ (phase_campaign _ _ _ _ _ A K) Drain).
  - apply vote_gate;try reflexivity.
    exact (escrow_drain _ _ _ (replica_escrow _ _ _ _ _ _ R) Drain).
Qed.

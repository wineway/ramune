Require Export LearnStep.
Local Opaque ids Quorum.

Lemma no_append s pool goals c xs v m k hint :
  coherent s -> replica s pool goals c xs v ->
  handler_post s pool goals c v 0 c (reject_append c m k hint (tick_reset empty_effects)).
Proof.
  intros C R. unfold reject_append;destruct (truth _);
    apply (keep_handler _ _ _ _ _ _ _ C R);try reflexivity;repeat constructor.
Qed.

Theorem DuplicateReplica s pool goals c xs v m k ys :
  coherent s -> replica s pool goals c xs v -> c_state c = phase_follower -> open_gate c ->
  append_packet s m ys -> msg_term m = term c -> shares c m ->
  overlap c m (msg_index m+1) k -> batch_end m < k ->
  handler_post s pool goals c v 0 (after_learn c m) (ack_effect c m (tick_reset empty_effects)).
Proof.
  intros C R F O Packet T Shares Scan End.
  pose proof (replica_log _ _ _ _ _ _ R) as L.
  destruct (prefix_on_duplicate _ _ _ _ _ _ (archive_ok _ C) L Packet Shares Scan End)
    as [Evidence Limit].
  pose proof (ShortDuplicate _ _ _ (local_retained _ _ _ L)
    (display_cache _ _ (site_log _ _ _ L)) Shares Scan End) as M.
  pose proof (LearnReplica _ _ _ _ _ _ _ _ R F M (or_introl O) Evidence Limit) as New.
  assert (Same : same_application c (after_learn c m)) by
    (unfold after_learn;destruct (andb _ _);repeat split).
  unfold ack_effect.
  destruct ((batch_end m <=? c_durable c) && truth (msg_seq m)) eqn:Sent.
  - apply (plain_handler _ _ _ _ _ _ _ xs);try reflexivity;try assumption.
    + exact (extra_packets _ _ _ _ _ _ _ New (stream_contains _ _)).
    + apply andb_true_iff in Sent as [Bound _]. apply Nat.leb_le in Bound.
      constructor;[|constructor]. exact (SendSignature _ _ _ _ (source_key m) _ _
        C (replica_journal _ _ _ _ _ _ R) O T Evidence Bound).
  - apply (plain_handler _ _ _ _ _ _ _ xs);try reflexivity;try assumption;constructor.
Qed.

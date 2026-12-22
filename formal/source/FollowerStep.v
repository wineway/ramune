Require Export ReplaceBatch.
Local Opaque ids Quorum.

Lemma write_backing s pool goals c xs v m k ys b op :
  coherent s -> replica s pool goals c xs v -> c_state c = phase_follower ->
  open_gate c -> append_packet s m ys -> msg_term m = term c ->
  append_allowed c m k -> edit_base c k b op ->
  let d := follower_write b m k op in let zs := delivered_prefix m ys in
  replica s pool goals d zs (enqueue v (new_write c op k (remaining m k))) /\ log_gate d.
Proof.
  intros C [L P J E H A] F O Packet Epoch W B d zs.
  pose proof (archive_ok _ C) as R.
  destruct (FollowerWriteSource _ _ _ _ op W (edit_ready _ _ _ _ B)
    (sent_bound _ _ _ Packet)) as [M [_ [_ [Last _]]]]. fold d in M,Last.
  pose proof (accepted_log _ _ _ _ _ _ _ R L Packet Epoch W M Last) as Log. fold zs in Log.
  destruct (control_base _ _ _ _ _ (local_retained _ _ _ L) F (site_application _ _ _ P) W B)
    as [_ [State [_ [Window [Votes [Change [Resend [Read Reply]]]]]]]].
  pose proof (follow_authority _ _ _ _ _ d zs A F State Window Votes Change Resend Read) as Office.
  assert (Past : earlier_wins s (here d)) by (unfold here;rewrite (matched_opt _ _ _ M);exact H).
  pose proof (accepted_positions _ _ _ _ _ _ _ _ R L P F Packet W B) as Indices.
  destruct (exclusive (extend_from b m k) op k (length (remaining m k))) eqn:Ex.
  - destruct (issued_replacement _ _ _ _ _ _ _ _ R L P F Packet W B Ex) as [Cut [Tail Pending]].
    fold d zs in Cut,Tail,Pending,Reply.
    pose proof (write_position _ _ _ W) as K.
    destruct (retained_escrow _ _ _ _ _ _ _ E Tail ltac:(lia) Reply) as [Gate Mode].
    split;[|exact Mode]. constructor;try assumption.
    + apply Indices;[|exact Pending]. pose proof (write_position _ _ _ W).
      pose proof (cursors_limit _ (site_application _ _ _ P)). fold d. lia.
    + pose proof (local_cut _ _ _ P) as Cover;rewrite start_index in Cover.
      pose proof (JournalTail _ _ _ _ _ _ _ _ _ R J (local_length _ _ _ L) Tail
        (local_shape _ _ _ Log) Cover (delivered_origin _ _ _ Packet) Epoch) as Next.
      replace (S (c_durable d)) with k in Next by (pose proof (write_position _ _ _ W);lia).
      exact Next.
  - destruct (edit_path _ _ _ _ B) as [[-> [End ->]]|[_ [_ ->]]].
    2: { discriminate. }
    destruct (ordinary_extension _ _ _ _ _ _ _ R L P J O Packet Epoch W End Ex)
      as [Open [Bound [Pending Next]]].
    split;[|now left]. constructor;try assumption.
    + exact (Indices Bound Pending).
    + apply clear_gate;[exact Open|]. fold d in Reply.
      rewrite Reply;exact (escrow_blank _ _ _ E O).
Qed.

Theorem IncomingWrite s pool goals c xs v m k ys b op :
  coherent s -> replica s pool goals c xs v -> c_state c = phase_follower ->
  open_gate c -> append_packet s m ys -> msg_term m = term c ->
  append_allowed c m k -> edit_base c k b op ->
  handler_post s pool goals c v 0 (after_learn (follower_write b m k op) m)
    (request_io c m k op (tick_reset empty_effects)).
Proof.
  intros C R F O A Epoch W B. set (d := follower_write b m k op).
  destruct (write_backing _ _ _ _ _ _ _ _ _ _ _ C R F O A Epoch W B) as [Write Mode].
  destruct (control_base _ _ _ _ _ (local_retained _ _ _ (replica_log _ _ _ _ _ _ R)) F
    (site_application _ _ _ (replica_positions _ _ _ _ _ _ R)) W B) as [Same [State _]].
  pose proof (proj1 (FollowerWriteSource _ _ _ _ op W (edit_ready _ _ _ _ B) (sent_bound _ _ _ A))) as M.
  pose proof (anchor_only _ _ _ _ (delivered_origin _ _ _ A)
    (Nat.eq_le_incl _ _ (eq_sym (delivered_size _ _ _ A)))) as Evidence.
  pose proof (LearnReplica _ _ _ _ _ _ _ _ Write (eq_trans State F) M Mode Evidence
    (position_learned _ _ _ A)) as Final.
  apply (plain_handler _ _ _ _ _ _ _ (delivered_prefix m ys));try reflexivity;
    [|exact C|exact Final|constructor].
  unfold after_learn;destruct (andb _ _);exact Same.
Qed.

Theorem AppendReplica s pool goals c xs v m k a d q :
  coherent s -> replica s pool goals c xs v -> c_state c = phase_follower -> open_gate c ->
  certified s m -> msg_type m = rpc_append -> msg_term m = term c ->
  choice c m k a -> received c m (tick_reset empty_effects) k a d q ->
  handler_post s pool goals c v 0 d q.
Proof.
  intros C R F O Sent Kind Epoch Path Result.
  destruct (certify_append _ _ Sent Kind) as [ys A].
  pose proof (site_log _ _ _ (replica_log _ _ _ _ _ _ R)) as D.
  destruct Path as [Old| |Shared Scan End|Allow First|Allow First].
  1,2: destruct Result as [-> ->];exact (no_append _ _ _ _ _ _ _ _ _ C R).
  - destruct Result as [_ [_ [_ [_ [-> ->]]]]].
    exact (DuplicateReplica _ _ _ _ _ _ _ _ _ C R F O A Epoch Shared Scan End).
  - destruct Result as [_ [_ [_ [_ [-> ->]]]]].
    exact (IncomingWrite _ _ _ _ _ _ _ _ _ _ _ C R F O A Epoch Allow
      (extend_base _ _ (display_log _ _ D) (display_cache _ _ D) O First)).
  - destruct Result as [_ [_ [_ [_ [-> ->]]]]].
    pose proof (write_position _ _ _ Allow).
    pose proof (cursors_limit _ (site_application _ _ _ (replica_positions _ _ _ _ _ _ R))).
    exact (IncomingWrite _ _ _ _ _ _ _ _ _ _ _ C R F O A Epoch Allow
      (replace_base _ k (display_log _ _ D) O ltac:(lia))).
Qed.

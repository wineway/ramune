Require Export NewBatch.
Local Opaque ids Quorum.

Lemma edit_operation c k b op : edit_base c k b op ->
  op = operation_append \/ op = operation_replace.
Proof. intros [_ H];tauto. Qed.

Lemma issued_replacement s c xs m k ys b op :
  registry s -> local_log s c xs -> positions s c xs -> c_state c = phase_follower ->
  append_packet s m ys -> append_allowed c m k -> edit_base c k b op ->
  exclusive (extend_from b m k) op k (length (remaining m k)) = true ->
  let d := follower_write b m k op in let zs := delivered_prefix m ys in
  c_durable d = k-1 /\ switched_tail c d xs zs op (remaining m k) /\ pending_acks s d zs.
Proof.
  intros R L P F A W B Ex d zs.
  pose proof (write_exclusive _ _ _ _ _ W B (local_index _ _ _ L) Ex) as Idle.
  pose proof (edit_ready _ _ _ _ B) as Base.
  pose proof (local_retained _ _ _ L) as Log.
  pose proof (sent_bound _ _ _ A) as Limit.
  pose proof (site_durable _ _ _ P) as Dur.
  pose proof (site_application _ _ _ P) as Cursor.
  pose proof (write_position _ _ _ W) as Top.
  pose proof (delivered_size _ _ _ A) as Size. fold zs in Size.
  pose proof (proj1 (overlap_range _ _ _ _ (write_overlap _ _ _ W))) as Low.
  pose proof (proj1 (write_shared _ _ _ W)) as Bound.
  destruct (follower_append _ _ _ _ W Base Limit) as [_ [Delta _]].
  destruct (FollowerWriteSource _ _ _ _ op W Base Limit) as [M [Stable [_ [Last Serial]]]].
  destruct (base_control _ _ _ _ _ Log Cursor (proj2 Dur) W B)
    as [Seq [Hard [Opt [Gate [Full _]]]]].
  pose proof (proj1 (proj2 (control_base _ _ _ _ _ Log F Cursor W B))) as State.
  fold d in Stable,M,Serial,State,Last.
  assert (Cut : c_durable d = k-1) by (rewrite Stable;now apply Full).
  assert (Shape : d = submit_write (extend_from b m k)
      (new_write (extend_from b m k) op k (remaining m k))).
  { unfold d,follower_write,pending_io;now rewrite Ex. }
  assert (Quiet : forall i, c_durable d < i <= c_last d -> metadata d i = empty_log_slot).
  { intros i I. rewrite Shape. apply (unmarked_tail _ _ _ Delta).
    rewrite (base_position _ _ _ Base). rewrite Shape in I, Cut. change (k-1 < i <= c_last (extend_from b m k)). rewrite Cut in I;exact I. }
  split;[exact Cut|]. split.
  - constructor.
    + exact Idle.
    + exact (edit_operation _ _ _ _ B).
    + exact (matched_opt _ _ _ M).
    + exact (matched_hard _ _ _ M).
    + exact (matched_base _ _ _ M).
    + exact Serial.
    + rewrite State,F;discriminate.
    + lia.
    + rewrite <-start_index;lia.
    + rewrite Cut;exact (agreed_write _ _ _ _ _ _ R L A W).
    + rewrite Cut;apply (remaining_bytes _ _ _ _ A);lia.
    + rewrite Shape;reflexivity.
    + replace (S (c_durable d)) with k by lia.
      rewrite Shape. change (set_io_batch (new_write (extend_from b m k) op k (remaining m k)) [] =
        set_io_batch (new_write c op k (remaining m k)) []).
      unfold new_write,fresh_ticket;now rewrite Seq,Hard,Opt.
    + intros i I;rewrite (Quiet _ I);now split.
    + exact (truncation_conflict _ _ _ _ _ _ L A W).
  - intros i I;rewrite (Quiet _ I);contradiction.
Qed.

Lemma retained_escrow s c xs d ys op es :
  escrow s c xs -> switched_tail c d xs ys op es -> c_durable d < c_last d ->
  gate_reply (c_barrier d) = gate_reply (c_barrier c) ->
  escrow s d ys /\ log_gate d.
Proof.
  intros E W Bound Old.
  pose proof (suffix_gate _ _ _ _ _ _ W) as Gate.
  pose proof (idle_gate _ (suffix_idle _ _ _ _ _ _ W)) as O.
  assert (Empty : gate_reply (c_barrier d) = empty_message)
    by (rewrite Old;exact (escrow_blank _ _ _ E O)).
  assert (K : io_type (active_write d) = operation_append \/
              io_type (active_write d) = operation_replace).
  { rewrite (suffix_request _ _ _ _ _ _ W);exact (suffix_kind _ _ _ _ _ _ W). }
  (* A submitted suffix always has a non-empty resulting log. *)
  split;[apply batch_gate;auto;lia|right;split;[exact Gate|split;[exact K|split;[lia|exact Empty]]]].
Qed.

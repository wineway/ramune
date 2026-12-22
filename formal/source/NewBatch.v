Require Export Accepted.
Local Opaque ids Quorum.

Lemma unmarked_tail c d es :
  log_delta c es d -> forall i, c_last c < i <= c_last d -> metadata d i = empty_log_slot.
Proof.
  intros D i I. pose proof (delta_last _ _ _ D).
  set (k := i - (c_last c+1)).
  pose proof (proj2 (delta_after _ _ _ D _ _ (nth_error_nth' es empty_entry (n:=k)
    ltac:(unfold k;lia)))) as Empty.
  replace (c_last c + 1 + k) with i in Empty by (unfold k;lia). exact Empty.
Qed.

Lemma new_tail s c d xs ys w :
  pending_acks s c xs -> src_core_start c <= c_durable c ->
  prefix_of xs ys -> length xs = c_last c -> appended_ticket c d w ->
  pending_acks s d ys.
Proof.
  intros Pending L P Size T i I NZ.
  rewrite (append_durable _ _ _ T) in I.
  destruct (le_dec i (c_last c)).
  - rewrite (append_existing _ _ _ T i ltac:(lia)) in NZ|- *.
    exact (same_anchor _ _ _ _ _ (Pending i ltac:(lia) NZ) (share_prefix _ _ i P ltac:(lia))).
  - destruct (Nat.eq_dec i (S (c_last c))) as [->|After].
    + rewrite (append_descriptor _ _ _ T) in NZ;contradiction.
    + rewrite (append_others _ _ _ T i ltac:(lia)) in NZ;contradiction.
Qed.

Lemma batch_block c (xs ys : list item) es :
  length xs = c_last c -> length xs < length ys ->
  es = erase (skipn (length xs) ys) ->
  block (c_hard c) ys (length xs) (length ys)
    (new_write c operation_append (S (c_last c)) es).
Proof.
  intros Len L B. constructor;try reflexivity.
  - rewrite Len;reflexivity.
  - exact L.
  - unfold interval;rewrite firstn_all;exact B.
Qed.
Lemma as_prefix {A} (xs ys : list A) k :
  shares_to xs ys k -> length xs = k -> prefix_of xs ys.
Proof. intros [_ [Bound Copy]] <-. rewrite firstn_all in Copy;now split. Qed.

Lemma ordinary_extension s c xs v m k ys :
  registry s -> local_log s c xs -> positions s c xs -> journal s c xs v ->
  open_gate c -> append_packet s m ys -> msg_term m = term c ->
  append_allowed c m k -> k = c_last c + 1 ->
  exclusive (extend_from c m k) operation_append k (length (remaining m k)) = false ->
  let d := follower_write c m k operation_append in let zs := delivered_prefix m ys in
  open_gate d /\ src_core_start c <= c_durable d <= batch_end m /\
  pending_acks s d zs /\
  journal s d zs (enqueue v (new_write c operation_append k (remaining m k))).
Proof.
  intros R L P J O A T W Next Ordinary d zs.
  pose proof (site_log _ _ _ L) as D. pose proof (display_log _ _ D) as Log.
  pose proof (extend_base _ _ Log (display_cache _ _ D) O Next) as B.
  pose proof (edit_ready _ _ _ _ B) as Base.
  pose proof (sent_bound _ _ _ A) as Limit.
  pose proof (site_durable _ _ _ P) as Dur.
  pose proof (write_position _ _ _ W) as Top.
  pose proof (display_length _ _ D) as Len.
  pose proof (delivered_size _ _ _ A) as Size. fold zs in Size.
  pose proof (proj1 (overlap_range _ _ _ _ (write_overlap _ _ _ W))) as Low.
  pose proof (as_prefix _ _ _ (agreed_write _ _ _ _ _ _ R L A W) ltac:(lia)) as Pref.
  destruct (follower_append _ _ _ _ W Base Limit) as [_ [Delta _]].
  destruct (FollowerWriteSource _ _ _ _ operation_append W Base Limit) as [M [Stable _]].
  destruct (base_control _ _ _ _ _ Log (site_application _ _ _ P) (proj2 Dur) W B)
    as [Seq [_ [_ [Gate [_ [_ Full]]]]]].
  assert (First : k = S (c_last c)) by lia.
  pose proof (proj1 (proj1 (remaining_size m k ltac:(lia)))) as Pos.
  assert (Tag : appended_ticket c d (new_write c operation_append k (remaining m k))).
  { unfold d,follower_write,pending_io;rewrite Ordinary.
    rewrite First at 2 4. exact (delta_ticket _ _ _ Log Delta Full Seq Pos). }
  assert (Open : open_gate d).
  { unfold d,follower_write,pending_io;rewrite Ordinary. unfold open_gate in *.
    change (gate_state (c_barrier (extend_from c m k)) = gate_phase_open);now rewrite Gate. }
  split;[exact Open|]. split;[fold d in Stable;lia|]. split.
  - exact (new_tail _ _ _ _ _ _ (site_acks _ _ _ P) (proj1 Dur) Pref Len Tag).
  - apply (JournalAppend _ _ _ _ _ _ _ _ J O Open (proj1 Dur) Tag (matched_hard _ _ _ M)
      (matched_base _ _ _ M) Pref (delivered_origin _ _ _ A) T).
    pose proof (remaining_bytes _ _ _ k A ltac:(lia)) as Bytes.
    replace (k-1) with (length xs) in Bytes by lia.
    rewrite First at 1. exact (batch_block c xs zs _ Len ltac:(lia) Bytes).
Qed.

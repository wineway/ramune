Require Export SnapshotStep.
Local Opaque ids Quorum.

Definition delivered_prefix m (ys : list item) := firstn (batch_end m) ys.
Lemma delivered_size s m ys :
  append_packet s m ys -> length (delivered_prefix m ys) = batch_end m.
Proof.
  intro A. unfold delivered_prefix;rewrite length_firstn;apply Nat.min_l;exact (append_point _ _ _ A).
Qed.
Lemma delivered_origin s m ys :
  append_packet s m ys -> anchored s (source_key m) (delivered_prefix m ys).
Proof.
  intros [[A Copy] _ _ _ _ _]. split;[exact A|exact (prefix_extend _ _ _ (prefix_cut _ _) Copy)].
Qed.
Lemma packet_epoch s m ys :
  append_packet s m ys -> sourced s (msg_term m) ys.
Proof. intro A;right;exists (source_key m);split;[exact (append_sender _ _ _ A)|apply le_n]. Qed.

Lemma agreed_boundary s c xs m ys :
  registry s -> local_log s c xs -> append_packet s m ys ->
  shares c m -> shares_to xs ys (msg_index m).
Proof.
  intros R L A [Bound Match].
  pose proof (append_point _ _ _ A) as P. unfold batch_end in P.
  pose proof (local_length _ _ _ L) as Len.
  destruct (Nat.eq_dec (msg_index m) 0) as [->|Positive].
  { split;[lia|split;[lia|reflexivity]]. }
  unfold at_previous in Match. apply Nat.eqb_eq in Match.
  rewrite (shown_term _ _ _ (site_log _ _ _ L) Bound),(append_previous _ _ _ A) in Match.
  rewrite !term_position,(proj2 (Nat.eqb_neq _ _) Positive) in Match by lia.
  apply (TermMatchView _ _ _ _ _ _ R (site_source _ _ _ L) (packet_epoch _ _ _ A));auto;lia.
Qed.

(* The overlap scan can end at an old term below the leader's term. Its
   last equal entry still pins down the whole prefix including the base. *)
Theorem ScanPrefix s c xs m ys k :
  registry s -> local_log s c xs -> append_packet s m ys ->
  shares c m -> overlap c m (msg_index m+1) k ->
  shares_to xs (delivered_prefix m ys) (k-1).
Proof.
  intros R L A Shared [[Low High] Same Stop]. unfold Overlap.common in High.
  assert (Through : shares_to xs ys (k-1)).
  { destruct (Nat.eq_dec (k-1) (msg_index m)) as [->|More].
    - exact (agreed_boundary _ _ _ _ _ R L A Shared).
    - pose proof (proj1 Shared) as Bound.
      pose proof (append_point _ _ _ A) as P.
      pose proof (local_length _ _ _ L) as Len.
      pose proof (Same (k-1) ltac:(lia)) as At.
      rewrite (body_item _ _ _ (k-1) A ltac:(lia)),
        (display_contents _ _ (site_log _ _ _ L) (k-1) ltac:(lia)) in At.
      apply (TermMatchView _ _ _ _ _ _ R (site_source _ _ _ L) (packet_epoch _ _ _ A));try lia.
      exact (f_equal entry_term At). }
  exact (share_trans _ _ _ _ Through (take_share ys (batch_end m) (k-1) ltac:(lia) (proj1 (proj2 Through)))).
Qed.

Lemma prefix_on_duplicate s c xs m ys k :
  registry s -> local_log s c xs -> append_packet s m ys ->
  shares c m -> overlap c m (msg_index m+1) k -> batch_end m < k ->
  anchored_at s (source_key m) xs (batch_end m) /\ covered s xs (Nat.min (msg_commit m) (batch_end m)).
Proof.
  intros R L A Share Scan End.
  pose proof (short_share _ _ _ (batch_end m) (ScanPrefix _ _ _ _ _ _ R L A Share Scan) ltac:(lia)) as B.
  pose proof (share_prefix _ _ _ (prefix_cut ys (batch_end m)) (proj1 (proj2 B))) as Full.
  pose proof (share_trans _ _ _ _ B Full) as Sent.
  split.
  - exact (same_anchor _ _ _ _ _ (anchor_only _ _ _ _ (append_sender _ _ _ A)
      (append_point _ _ _ A)) (share_sym _ _ _ Sent)).
  - exact (covered_copy _ _ _ _
      (covered_down _ _ _ _ (append_covered _ _ _ A) (Nat.le_min_l _ _))
      (short_share _ _ _ _ (share_sym _ _ _ Sent) (Nat.le_min_r _ _))).
Qed.

Lemma truncation_conflict s c xs m ys k :
  local_log s c xs -> append_packet s m ys -> append_allowed c m k ->
  length (delivered_prefix m ys) < length xs -> ~prefix_of (delivered_prefix m ys) xs.
Proof.
  intros L A W Less Copy. pose proof (write_position _ _ _ W) as End.
  pose proof (delivered_size _ _ _ A) as E.
  pose proof (local_length _ _ _ L) as Len.
  pose proof (proj1 (write_shared _ _ _ W)) as B.
  pose proof (proj1 (overlap_range _ _ _ _ (write_overlap _ _ _ W))) as Low.
  apply (replace_conflict _ _ _ W ltac:(lia)).
  rewrite (display_contents _ _ (site_log _ _ _ L) k ltac:(lia)),(body_item _ _ _ k A ltac:(lia)).
  rewrite (prefix_at _ _ k Copy ltac:(lia)). unfold delivered_prefix;rewrite slot_view by lia;reflexivity.
Qed.
Lemma remaining_bytes s m ys k : append_packet s m ys -> msg_index m < k ->
  remaining m k = erase (skipn (k-1) (delivered_prefix m ys)).
Proof.
  intros A Low. unfold remaining,delivered_prefix. rewrite (append_body _ _ _ A).
  unfold interval,erase. rewrite skipn_map,skipn_skipn.
  replace (k-1-msg_index m + msg_index m) with (k-1) by lia;reflexivity.
Qed.

Lemma position_learned s m ys : append_packet s m ys ->
  covered s (delivered_prefix m ys) (Nat.min (msg_commit m) (batch_end m)).
Proof.
  intro A. apply take_covered;[|apply Nat.le_min_r].
  exact (covered_down _ _ _ _ (append_covered _ _ _ A) (Nat.le_min_l _ _)).
Qed.

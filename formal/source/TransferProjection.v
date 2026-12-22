Require Export Accepted.
Local Opaque ids Quorum.

Definition authors := map key_of.
Definition sourced_prefix h xs := xs = [] \/
  exists a, In a (elections h) /\ TStored h (authors xs) (length xs) a.

Lemma stored_keys h a xs i :
  anchored_at h a xs i -> TStored h (authors xs) i a.
Proof.
  intros [_ Same]. split;[exact (proj1 (proj2 Same))|].
  intros j J. unfold log_keys,authors. rewrite !map_nth.
  exact (f_equal key_of (share_slot _ _ _ _ Same J)).
Qed.

Lemma stored_source h t xs : sourced h t xs -> sourced_prefix h xs.
Proof.
  intros [E|[a [Anchor T]]];[now left|right].
  exists a;split;[exact (proj1 Anchor)|].
  apply stored_keys. exact (anchor_only _ _ _ _ Anchor (le_n _)).
Qed.

Lemma transfer_match h xs a i :
  TStored h (authors xs) i a -> TMatch h (authors xs) i a.
Proof.
  intros [_ Equal]. destruct (Nat.eq_dec i 0) as [->|N];[now left|].
  right;rewrite Equal by lia;reflexivity.
Qed.

(* At the actual overlap cut, the inherited range includes the compacted
   part and the matching entries skipped by the scan. The rest comes
   from the sender at this term, even for a conflicting replacement. *)
Theorem AppendTransfer s c xs d m k ys :
  registry s -> local_log s c xs -> append_packet s m ys ->
  msg_term m = term c -> append_allowed c m k ->
  matches_request c m d -> c_last d = batch_end m ->
  let tail := delivered_prefix m ys in let a := source_key m in
  displays d tail /\ TMatch s (authors xs) (k-1) a /\
  TMerge s (authors xs) (authors tail) (k-1) (batch_end m) a /\
  TStored s (authors tail) (batch_end m) a.
Proof.
  intros R L A Epoch Allow Match Last tail a.
  pose proof (agreed_write _ _ _ _ _ _ R L A Allow) as Shared.
  pose proof (delivered_size _ _ _ A) as End.
  pose proof (anchor_only _ _ _ (batch_end m) (delivered_origin _ _ _ A) ltac:(lia)) as Anchor.
  pose proof (stored_keys _ _ _ _ Anchor) as Stored.
  split;[exact (site_log _ _ _ (accepted_log _ _ _ _ _ _ _ R L A Epoch Allow Match Last))|].
  split.
  - apply transfer_match,stored_keys. apply (same_anchor _ _ (delivered_prefix m ys)).
    + apply anchor_only;[exact (delivered_origin _ _ _ A)|exact (proj1 (proj2 Shared))].
    + exact (share_sym _ _ _ Shared).
  - split;[split|exact Stored].
    + intros i I. unfold authors. rewrite !map_nth.
      exact (f_equal key_of (eq_sym (share_slot _ _ _ _ Shared I))).
    + intros i I. exact (proj2 Stored i ltac:(lia)).
Qed.

Theorem DuplicateTransfer s c xs m ys k durable :
  registry s -> local_log s c xs -> append_packet s m ys ->
  shares c m -> overlap c m (msg_index m+1) k -> batch_end m < k ->
  durable <= length xs ->
  TMatch s (authors xs) (batch_end m) (source_key m) /\
  TStored s (authors xs) (Nat.min durable (batch_end m)) (source_key m) /\
  sourced_prefix s xs.
Proof.
  intros R L A Shared Scan End Size.
  destruct (prefix_on_duplicate _ _ _ _ _ _ R L A Shared Scan End) as [Origin _].
  split;[exact (transfer_match _ _ _ _ (stored_keys _ _ _ _ Origin))|].
  split;[|exact (stored_source _ _ _ (site_source _ _ _ L))].
  apply stored_keys. split;[exact (proj1 Origin)|].
  exact (short_share _ _ _ _ (proj2 Origin) (Nat.le_min_r _ _)).
Qed.

(* Release actually returns this restore effect. Equal boundary terms
   give agreement of the full snapshot prefix, including entry bytes,
   and leave every retained slot after it under its old author. *)
Theorem RetainedTransfer s c xs snap ys o :
  registry s -> local_log s c xs -> snapshot_copy s c snap ys ->
  closed_gate c -> pending_or_empty (c_barrier c) ->
  io_type (active_write c) = operation_install -> io_checkpoint (active_write c) = Some snap ->
  io_retain_suffix (active_write c) = true -> restorable c snap true ->
  let '(d,q) := src_core_release_barrier c o in
  out_restore q = Some snap /\ c_last d = c_last c /\
  suffix d = segment c (snap_index snap) (c_last c) /\
  TMatch s (authors xs) (snap_index snap) (leader_at c) /\
  TStored s (authors xs) (snap_index snap) (leader_at c) /\
  firstn (snap_index snap) xs = ys /\
  exists a, In a (elections s) /\ TStored s (authors xs) (c_last d) a.
Proof.
  intros R L Copy Gate Reply Op Image Keep B.
  destruct (InstallRelease _ _ o true Gate Reply Op Image Keep B) as [_ [Release Props]].
  rewrite Release. cbn zeta in Props.
  destruct Props as [_ [_ [_ [_ [_ [Last [_ [_ [_ [_ [_ Slots]]]]]]]]]]].
  destruct (restore_keep _ _ _ B eq_refl) as [High [Match _]].
  pose proof (restore_above _ _ _ B) as Low.
  assert (Preserved : keep_suffix c snap = true).
  { unfold keep_suffix. rewrite andb_true_iff,Nat.leb_le,Nat.eqb_eq. now split. }
  pose proof (equal_boundary _ _ _ _ _ R (site_log _ _ _ L) (site_source _ _ _ L)
    Copy ltac:(lia) Preserved) as Share.
  destruct Copy as [Size [A _]].
  pose proof (stored_keys _ _ _ _ (same_anchor _ _ _ _ _
    (anchor_only _ _ _ _ A (proj1 (proj2 Share))) (share_sym _ _ _ Share))) as Stored.
  split;[reflexivity|]. split;[exact Last|]. split;[exact Slots|].
  split;[now apply transfer_match|]. split;[exact Stored|].
  split;[rewrite (proj2 (proj2 Share)),<-Size,firstn_all;reflexivity|].
  rewrite Last,<-(local_length _ _ _ L).
  destruct (stored_source _ _ _ (site_source _ _ _ L)) as [Empty|Origin];[|exact Origin].
  rewrite Empty in Share. pose proof (proj1 Share) as Bad;cbn in Bad;lia.
Qed.

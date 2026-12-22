Require Export TraceSpec.
Local Opaque ids Quorum.

(* The connected prefix is authenticated by the mounted image. A reported
   position above it must come from the matching ticket of a live batch.
   During an exclusive switch the new image can be longer than the old
   logical tail, so expose only its certified common prefix. *)
Definition outstanding_positions c tickets :=
  flat_map (fun i =>
    if existsb (ticket_eq (active_id c i)) tickets
    then seq i (slot_length (metadata c i)) else [])
    (seq (S (c_durable c)) (c_last c - c_durable c)).

Lemma outstanding_at c ts k :
  In k (outstanding_positions c ts) <->
  exists i, live_slot c i /\ i <= k < i + slot_length (metadata c i) /\
    In (active_id c i) ts.
Proof.
  unfold outstanding_positions,live_slot. rewrite in_flat_map. split.
  - intros [i [Slot Hit]]. apply in_seq in Slot.
    destruct (existsb _ ts) eqn:Test;[|contradiction].
    apply in_seq in Hit. apply existsb_exists in Test as [t [Member Same]].
    apply ticket_equal in Same. exists i. subst t. repeat split;auto;lia.
  - intros [i [[Slot Nonempty] [Hit T]]]. exists i. split;[apply in_seq;lia|].
    assert (E : existsb (ticket_eq (active_id c i)) ts = true).
    { apply existsb_exists. exists (active_id c i);split;[exact T|now apply ticket_equal]. }
    rewrite E. now apply in_seq.
Qed.

Definition disk_projection c h :=
  let w := storage_state h in
  let common := Nat.min (c_durable c) (length (on_disk (media w))) in
  stream_state (opt_incarnation (c_opt c)) (c_last c)
    (seq 1 common ++ outstanding_positions c (stable_tickets w))
    (seq 1 (c_durable c) ++ outstanding_positions c (completed w))
    (c_durable c) (c_applied c) (src_core_start c) (c_commit c).

Lemma mounted_facts c h : representation c h ->
  let v := disk_projection c h in
  disk_stable v = seq 1 (c_durable c) ++ outstanding_positions c (stable_tickets (storage_state h)) /\
  forall k, In k (disk_done v) -> In k (disk_stable v).
Proof.
  intros R v. pose proof (local_wal _ _ R) as W.
  destruct (wal_prefix _ _ _ W) as [Bound Bytes].
  unfold v,disk_projection. cbn [disk_stable disk_done].
  rewrite Nat.min_l by exact Bound. split;[reflexivity|].
  intros k K. rewrite in_app_iff,outstanding_at in K |- *.
  destruct K as [K|[i [I [Hit Receipt]]]];[now left|].
  right. exists i. split;[exact I|split;[exact Hit|]].
  exact (wal_completed _ _ _ W _ Receipt).
Qed.

Theorem DiskProjection s c h : representation c h ->
  let v := disk_projection c h in
  TDiskInv s v /\ TDiskNoHole s v /\
  firstn (disk_durable v) (book h) =
    firstn (disk_durable v) (on_disk (media (storage_state h))) /\
  forall k, c_durable c < k -> In k (disk_stable v) -> backed c h k.
Proof.
  intros R v. destruct (mounted_facts _ _ R) as [Mounted Done]. fold v in Mounted, Done.
  pose proof (local_wal _ _ R) as W.
  destruct (local_durable _ _ R) as [Image Bound].
  destruct (local_cursors _ _ R) as [Root A C _].
  split.
  - unfold TDiskInv. repeat split;try apply Nat.le_0_l;try assumption.
    + change (incl (seq 1 (S (c_durable c) - 1))
        (seq 1 (c_durable c) ++ outstanding_positions c (completed (storage_state h)))).
      replace (S (c_durable c) - 1) with (c_durable c) by lia. apply incl_appl,incl_refl.
    + intros k Stable. rewrite Mounted,in_app_iff,outstanding_at in Stable.
      apply in_seq. change (1 <= k < 1 + (S (c_last c) - 1)).
      destruct Stable as [Head|[i [Live [Inside _]]]].
      * apply in_seq in Head;lia.
      * pose proof (proj1 (wal_batches _ _ _ W i Live)). unfold live_slot in Live;lia.
  - split.
    + intros k K. rewrite Mounted,in_app_iff. left. apply in_seq.
      change (1 <= k <= c_durable c) in K. lia.
    + split;[exact (proj2 (wal_prefix _ _ _ W))|].
      intros k K. rewrite Mounted,in_app_iff,outstanding_at.
      intros [E|E];[apply in_seq in E;lia|exact E].
Qed.

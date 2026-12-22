Require Export Callback.

Lemma notify_status c i k :
  retained c -> src_core_start c < i <= c_last c -> src_core_start c < k <= c_last c ->
  slot_length (metadata (notified c i) k) = slot_length (metadata c k) /\
  slot_complete (metadata (notified c i) k) = true ->
  (slot_complete (metadata c k) = true \/ k = i).
Proof.
  intros Log I K [_ Done]. destruct (Nat.eq_dec k i); auto.
  rewrite notify_other in Done by auto. auto.
Qed.

Lemma notify_length c i k :
  retained c -> src_core_start c < i <= c_last c -> src_core_start c < k <= c_last c ->
  slot_length (metadata (notified c i) k) = slot_length (metadata c k).
Proof.
  intros Log I K. destruct (Nat.eq_dec k i) as [->|Diff].
  - rewrite notify_at;reflexivity.
  - now rewrite notify_other.
Qed.

Definition backed c h k :=
  exists i, live_slot c i /\ i <= k < i + slot_length (metadata c i) /\
    In (active_id c i) (stable_tickets (storage_state h)).

Theorem ContiguousDurability c h t o : representation c h -> well_formed_heads c ->
  classify c t = Ordinary -> In t (stable_tickets (storage_state h)) ->
  let '(d,q,s) := src_core_handle_persisted c (mk_persisted t true) o in
  s = status_ok /\ c_durable c <= c_durable d <= c_last c /\
  d = set_c_durable (notified c (tkt_first t)) (c_durable d) /\
  (forall k, c_durable c < k <= c_durable d -> backed c h k) /\
  (tkt_first t > c_durable c + 1 ->
     slot_complete (metadata c (c_durable c + 1)) = false -> c_durable d = c_durable c) /\
  cumulative d (c_durable c) o q.
Proof.
  intros Rel Heads Ord Stable.
  pose proof (local_ring _ _ Rel) as R.
  pose proof (local_durable _ _ Rel) as Limit.
  pose proof (local_wal _ _ Rel) as Wal.
  destruct (ordinary_guard _ _ Ord) as [[Range Len] [Key Clear]].
  pose proof (notify_heads _ _ _ Rel Heads Ord) as H.
  set (n := notified c (tkt_first t)) in H.
  assert (Ring : retained n) by (apply meta_retained;auto).
  destruct (CompleteAppendsSource n o Ring H (proj2 Limit)) as [_ Next].
  rewrite CallbackSource. unfold callback,finish_io. rewrite Ord. cbn [negb].
  fold n. destruct (src_core_complete_appends n o) as [d q].
  destruct Next as [Frame [Bounds [Path Ack]]].
  change (c_durable c <= c_durable d <= c_last c) in Bounds.
  change (chain n (c_durable c) (c_durable d)) in Path.
  split; [reflexivity|]. split;auto. split; auto. split.
  - intros k K. destruct (chain_covers _ _ _ Path _ K) as [i [P [Cover Done]]].
    pose proof (notify_length c (tkt_first t) i R ltac:(lia) ltac:(lia)) as L.
    fold n in L. rewrite L in Cover.
    assert (Live : live_slot c i) by (unfold live_slot;lia).
    exists i. split;auto. split;auto.
    destruct (notify_status c (tkt_first t) i R ltac:(lia) ltac:(lia) (conj L Done)) as [Old|Same].
    + apply (wal_completed _ _ _ Wal).
      exact (proj1 (proj2 (proj2 (wal_batches _ _ _ Wal _ Live))) Old).
    + now rewrite Same, Key.
  - split;[|exact Ack]. intros Later Gap.
    destruct (Nat.eq_dec (c_durable d) (c_durable c));auto.
    pose proof (chain_progress _ _ _ Path ltac:(lia)) as Bad.
    unfold n in Bad. rewrite notify_other in Bad by (auto;lia). congruence.
Qed.

Theorem DeferredOnlyOnSuccess c t ok o :
  (src_core_handle_persisted c (mk_persisted t ok) o <> (c,o,status_invalid)) ->
  (src_core_handle_persisted c (mk_persisted t ok) o <>
     (set_c_state c phase_failed,o,status_failed)) ->
  ok = true /\ (classify c t = Exclusive \/ classify c t = Ordinary) /\
  (classify c t = Exclusive ->
    gate_state (c_barrier c) = WriteGate_Submitted /\
    identity (io_id (gate_request (c_barrier c))) = identity t).
Proof.
  rewrite CallbackSource. unfold callback. destruct (classify c t) eqn:Kind; [tauto| |];
    destruct ok; try solve [intros;exfalso;auto].
  - intros. split;auto. split;auto. intros.
    apply current_exclusive in Kind as [_ Match]. apply exclusive_guard in Match as [Submitted Id].
    split; [exact Submitted|congruence].
  - intros. split;auto. split;auto. discriminate.
Qed.

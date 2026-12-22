Require Export Spool.
Local Opaque ids Quorum.

Lemma notification_slot c t i :
  retained c -> src_core_start c <= c_durable c -> classify c t = Ordinary ->
  c_durable c < i <= c_last c ->
  let b := notified c (tkt_first t) in
  active_id b i = active_id c i /\ slot_length (metadata b i) = slot_length (metadata c i) /\
  (slot_complete (metadata b i) = true <->
   slot_complete (metadata c i) = true \/ active_id c i = t).
Proof.
  intros R L A I b. destruct (ordinary_guard _ _ A) as [[T Len] [Tag Clear]].
  destruct (Nat.eq_dec i (tkt_first t)) as [->|Diff].
  - unfold active_id at 1. unfold b. rewrite notify_at,Tag.
    split;[rewrite <-Tag at 1;reflexivity|]. split;[reflexivity|tauto].
  - assert (Other : active_id c i <> t) by (intro E;apply (f_equal tkt_first) in E;auto).
    assert (Eq : metadata b i = metadata c i) by (apply notify_other;auto;lia).
    split;[unfold active_id;rewrite Eq;reflexivity|]. rewrite Eq;tauto.
Qed.

Lemma notify_tickets c v t r :
  retained c -> src_core_start c <= c_durable c -> classify c t = Ordinary ->
  tickets c v r -> tickets (notified c (tkt_first t)) (notify v t) r.
Proof.
  intros R L A [Pos Head W]. pose proof (notification_slot c t) as Slot.
  constructor.
  - intros i I. destruct (Slot _ R L A I) as [_ [Size Complete]].
    rewrite Size,Complete. intros [B|Tag];[apply Pos;auto|].
    apply (f_equal tkt_first) in Tag. change (i=tkt_first t) in Tag.
    rewrite Tag. exact (proj2 (proj1 (ordinary_guard c t A))).
  - intros i [I K]. destruct (Slot _ R L A I) as [Tag [Size Complete]].
    rewrite Size in K. destruct (Head _ (conj I K)) as [U [D T]].
    unfold through. rewrite Tag,Size,Complete. split;[exact U|]. split;[exact D|].
    rewrite T. cbn [callbacks notify In]. intuition congruence.
  - intros i [I K]. destruct (Slot _ R L A I) as [Tag [Size Complete]].
    rewrite Size in K. unfold through,reservation. rewrite Tag,Size.
    exact (W _ (conj I K)).
Qed.

Lemma tickets_after c v r k :
  tickets c v r -> c_durable c <= k -> tickets (set_c_durable c k) v r.
Proof.
  intros [Pos Head Pending] L. constructor.
  - intros i I. change (k < i <= c_last c) in I. apply Pos;lia.
  - intros i [I Length]. change (k < i <= c_last c) in I. apply Head;split;[lia|exact Length].
  - intros i [I Length]. change (k < i <= c_last c) in I. apply Pending;split;[lia|exact Length].
Qed.

(* When the core retires several tickets at once, the first interval not
   connected to the WAL cannot be covered by this chain of callbacks. *)
Theorem NotifiedPrefix c v h xs i j :
  tickets c v i -> channel_bound (c_opt c) (c_serial c) v -> settled v ->
  spool h xs i (waiting v) -> c_durable c <= i ->
  chain c (c_durable c) j -> j <= c_last c -> j <= i.
Proof.
  intros Ledger Valid Clear Queue D Chain Limit.
  destruct (le_dec j i);[auto|].
  destruct (chain_covers _ _ _ Chain (S i) ltac:(lia)) as [k [Range [[K End] Complete]]].
  assert (Active : live_slot c k) by (unfold live_slot;lia).
  destruct (ticket_waiting _ _ _ Ledger k Active ltac:(unfold through;lia)) as [a [A [Tag Len]]].
  pose proof (spool_front _ _ _ _ _ Queue A) as Lower.
  assert (F : first_slot a = S i).
  { unfold first_slot in *. rewrite Tag in *. change (i < k) in Lower.
    change (k = S i). lia. }
  destruct (waiting v) as [|w rest] eqn:Q;[contradiction|].
  destruct (first_in_queue _ _ _ _ _ _ Queue A F).
  exfalso. apply (Clear _ _ Q). apply (stored_callback _ _ _ Valid).
  rewrite Tag. exact (proj1 (proj2 (proj2 (ticket_head _ _ _ Ledger _ Active))) Complete).
Qed.

Theorem OrdinaryNotification c v h xs i t o d q :
  retained c -> src_core_start c <= c_durable c -> c_durable c <= i ->
  channel_bound (c_opt c) (c_serial c) v -> settled v ->
  tickets c v i -> spool h xs i (waiting v) ->
  classify c t = Ordinary -> In t (reached v) ->
  ordinary_action c t o d q ->
  c_durable d <= i /\ tickets d (notify v t) i /\
  channel_bound (c_opt d) (c_serial d) (notify v t).
Proof.
  intros R L B V Stable Ledger Queue Ordinary Stored [Frame [Range [Chain Ack]]].
  pose proof (channel_notification _ _ _ _ V Stored) as New.
  pose proof (notify_tickets _ _ _ _ R L Ordinary Ledger) as After.
  split;[exact (NotifiedPrefix _ _ _ _ _ _ After New Stable Queue B Chain (proj2 Range))|].
  split;rewrite Frame;[apply (tickets_after _ _ _ _ After (proj1 Range))|exact New].
Qed.

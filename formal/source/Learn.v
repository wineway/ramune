Require Export FollowerWrite.

Definition learn c m := set_c_learned c (Nat.max (c_learned c) (Nat.min (msg_commit m) (batch_end m))).
Definition save_ack c m :=
  let k := batch_end m in
  let d := set_meta c k (set_slot_ack (metadata c k) (msg_seq m)) in
  let z := set_meta d k (set_slot_ack_term (metadata d k) (msg_term m)) in
  set_meta z k (set_slot_sender (metadata z k) (msg_from m)).

Definition learn_result c m o :=
  let d := learn c m in
  if batch_end m <=? c_durable c then
    let '(z,q) := src_core_acknowledge d (msg_from m) (msg_seq m) (batch_end m) o in (z,q)
  else if truth (msg_seq m) then (save_ack d m,o) else (d,o).

Fixpoint uses (n : nat) (P : Prop) := match n with O => P | S n => P /\ uses n P end.

Definition learn_check c m o :=
  batch_end m <= max_serial /\
  if batch_end m <=? c_durable c then
    req_core_acknowledge (learn c m) (msg_from m) (msg_seq m) (batch_end m) o
  else if truth (msg_seq m) then
    req_log_ring_offset (c_log c) (mk_log_index (batch_end m)) /\
    uses 9 (offset (c_log c) (batch_end m) < extent (ring_slots (c_log c)))
  else True.

Definition after_learn c m :=
  if (c_durable c <? batch_end m) && truth (msg_seq m)
  then save_ack (learn c m) m else learn c m.
Definition ack_effect c m o :=
  if (batch_end m <=? c_durable c) && truth (msg_seq m)
  then send o (ack c (msg_from m) (msg_seq m) (batch_end m)) else o.

Lemma uses_hold n P : P -> uses n P.
Proof. intro H;induction n;cbn;auto. Qed.

Lemma learn_end c m o : retained c -> batch_end m <= c_last c ->
  learn_check c m o /\ learn_result c m o = (after_learn c m,ack_effect c m o).
Proof.
  intros R K. pose proof (top_range _ R). pose proof machine_bounds.
  unfold learn_check,learn_result,after_learn,ack_effect.
  destruct (Nat.leb_spec (batch_end m) (c_durable c)).
  - rewrite (proj2 (Nat.ltb_ge _ _) H1).
    destruct (AcknowledgeSource (learn c m) (msg_from m) (msg_seq m) (batch_end m) o H1)
      as [Safe E]. rewrite E. split; [split;[lia|exact Safe]|reflexivity].
  - rewrite (proj2 (Nat.ltb_lt _ _) H1). destruct (truth (msg_seq m)).
    + split; [|reflexivity]. split; [lia|]. split.
      * apply offset_defined;[exact (valid_ring _ R)|lia].
      * apply uses_hold. rewrite (slots_size _ (valid_ring _ R)). apply offset_lt,valid_ring;auto.
    + split;[split;[lia|exact I]|reflexivity].
Qed.

Definition with_ack s m :=
  mk_log_slot (slot_serial s) (slot_length s) (slot_complete s)
    (msg_seq m) (msg_term m) (msg_from m).

Theorem DeferredAck c m :
  retained c -> src_core_start c <= c_durable c -> c_durable c < batch_end m <= c_last c ->
  truth (msg_seq m) = true ->
  metadata (after_learn c m) (batch_end m) = with_ack (metadata c (batch_end m)) m /\
  forall i, src_core_start c < i <= c_last c -> i <> batch_end m ->
    metadata (after_learn c m) i = metadata c i.
Proof.
  intros R A [B L] S. unfold after_learn. rewrite (proj2 (Nat.ltb_lt _ _) B),S.
  cbn [andb]. unfold save_ack. split.
  - rewrite !set_meta_same. reflexivity.
  - intros i I D. pose proof (slot_distinct c (batch_end m) i R ltac:(lia) I D) as Ne.
    rewrite !set_meta_other by exact Ne. reflexivity.
Qed.

Theorem Learned c m d : matches_request c m d ->
  let z := after_learn d m in
  matches_request c m z /\ c_last z = c_last d /\ c_durable z = c_durable d /\
  c_learned z = Nat.max (c_learned d) (Nat.min (msg_commit m) (batch_end m)) /\
  c_serial z = c_serial d /\ c_barrier z = c_barrier d.
Proof.
  intros [R Cache A O C T L P Inherited New Old] z.
  assert (Ret : retained z).
  { unfold z,after_learn. destruct (andb _ _).
    - apply meta_retained,meta_retained,meta_retained. now apply (same_storage d).
    - now apply (same_storage d). }
  unfold z,after_learn in *. destruct (andb _ _);
    split;[constructor|repeat split;reflexivity|constructor|repeat split;reflexivity].
  all: first [exact Ret|exact A|exact O|exact C|exact T|exact L|exact P|exact Inherited|exact New|exact Old|
       apply (same_configuration d);[reflexivity|reflexivity|reflexivity|intro;reflexivity|reflexivity|exact Cache]].
Qed.

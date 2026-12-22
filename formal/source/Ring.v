Require Export Source.

Definition bounded e := length (entry_value e) <= 256.
Definition payload_bounds data := forall i, i < extent data -> bounded (cell data i).

Record ring_ok (r : log_ring_t) : Prop := {
  ring_dimensions : 0 < ring_mirror r <= ring_capacity r;
  ring_bound : ring_capacity r + ring_mirror r <= max_serial;
  data_size : extent (ring_data r) = ring_capacity r + ring_mirror r;
  slots_size : extent (ring_slots r) = ring_capacity r;
  mirrored : forall j, j < ring_mirror r ->
    cell (ring_data r) (ring_capacity r + j) = cell (ring_data r) j;
  ring_payloads : payload_bounds (ring_data r)
}.

Definition offset r i := src_log_ring_offset r (mk_log_index i).
Definition at_index r i := src_log_ring_at r (mk_log_index i).
Definition meta r i := src_log_ring_metadata r (mk_log_index i).
Definition position t i := mk_log_position (mk_term_id t) (mk_log_index i).
Definition write_slot r i e :=
  src_log_ring_store r (position (entry_term e) i) (entry_type e) (entry_config e) (entry_value e).

Theorem RingInit cap batch : 0 < batch <= cap -> cap + batch <= max_serial ->
  req_log_ring_log_ring cap batch /\ ring_ok (src_log_ring_log_ring cap batch) /\
  forall i, meta (src_log_ring_log_ring cap batch) i = empty_log_slot.
Proof.
  intros D B. split; [exact B|]. split;[|intros;reflexivity].
  constructor;auto;try (intros;reflexivity).
  intros i I;apply Nat.le_0_l.
Qed.

Lemma offset_lt r i : ring_ok r -> offset r i < ring_capacity r.
Proof.
  intros [D B L S M P]. unfold offset, src_log_ring_offset. apply Nat.mod_upper_bound. lia.
Qed.

Lemma offset_defined r i : ring_ok r -> 0 < i ->
  req_log_ring_offset r (mk_log_index i).
Proof.
  intros [D B L S M P] I. unfold req_log_ring_offset, truth. cbn [idx_value].
  rewrite negb_true_iff, Nat.eqb_neq. lia.
Qed.

Lemma access_defined r i : ring_ok r -> 0 < i ->
  req_log_ring_at r (mk_log_index i) /\ req_log_ring_metadata r (mk_log_index i).
Proof.
  intros R I. pose proof (offset_defined r i R I).
  pose proof (offset_lt r i R) as L. unfold offset in L.
  unfold req_log_ring_at, req_log_ring_metadata.
  rewrite (slots_size r R), (data_size r R). intuition lia.
Qed.

Lemma offset_add r i k : 0 < i ->
  offset r (i + k) = (offset r i + k) mod ring_capacity r.
Proof.
  intro I. unfold offset, src_log_ring_offset. cbn [idx_value].
  rewrite Nat.Div0.add_mod_idemp_l. f_equal. lia.
Qed.

Lemma wrap n i : 0 < n -> i < 2 * n ->
  i mod n = if i <? n then i else i - n.
Proof.
  intros N H. destruct (Nat.ltb_spec i n); [now apply Nat.mod_small|].
  replace i with (i - n + 1 * n) at 1 by lia.
  rewrite Nat.Div0.mod_add. apply Nat.mod_small. lia.
Qed.

Lemma unique_offset r i j : ring_ok r -> 0 < i -> i < j -> j - i < ring_capacity r ->
  offset r i <> offset r j.
Proof.
  intros R I J Sep. pose proof (offset_lt r i R) as B.
  replace j with (i + (j - i)) by lia. rewrite offset_add by auto.
  rewrite wrap by lia. destruct (Nat.ltb_spec (offset r i + (j-i)) (ring_capacity r)); lia.
Qed.

Theorem OccupiedCopy old e : bounded e ->
  req_entry_assign_entry old e /\ src_entry_assign_entry old e = e.
Proof.
  intro H. unfold bounded in H. unfold req_entry_assign_entry, src_entry_assign_entry,
    req_entry_assign, src_entry_assign.
  rewrite (proj2 (Nat.ltb_ge _ _) H). split; [exact H|]. destruct e; reflexivity.
Qed.

Lemma ring_write_safe r i e : ring_ok r -> 0 < i -> bounded e ->
  req_log_ring_store r (position (entry_term e) i) (entry_type e) (entry_config e) (entry_value e).
Proof.
  intros R I B. unfold req_log_ring_store, position. cbn [pos_term pos_index term_value].
  split; [apply offset_defined; auto|]. fold (offset r i). cbn zeta.
  pose proof (offset_lt r i R) as L.
  change (req_entry_assign _ _ _ _ _) with (req_entry_assign_entry (cell (ring_data r) (offset r i)) e).
  fold (src_entry_assign_entry (cell (ring_data r) (offset r i)) e).
  rewrite (proj2 (OccupiedCopy _ e B)).
  split; [rewrite (data_size r R); lia|].
  split; [apply (proj1 (OccupiedCopy _ e B))|].
  cbn [set_ring_data set_ring_slots ring_data ring_slots ring_capacity ring_mirror].
  destruct (Nat.ltb_spec (offset r i) (ring_mirror r)).
  - rewrite get_put. pose proof (ring_bound r R). rewrite !extent_put, (data_size r R), (slots_size r R).
    repeat split; try lia. apply (proj1 (OccupiedCopy _ e B)).
  - rewrite !extent_put, (data_size r R), (slots_size r R). lia.
Qed.

(* A logical store has a primary location, possibly one mirrored location,
   and a fresh completion record even on the second and later revolutions. *)
Definition updated_data r j e :=
  let v := put (ring_data r) j e in
  if j <? ring_mirror r then put v (ring_capacity r + j) e else v.

Lemma ring_write_value r i e : bounded e ->
  write_slot r i e =
    mk_log_ring (ring_capacity r) (ring_mirror r) (updated_data r (offset r i) e)
      (put (ring_slots r) (offset r i) empty_log_slot).
Proof.
  intro B. unfold write_slot, position, src_log_ring_store, updated_data.
  cbn [pos_term pos_index term_value]. fold (offset r i).
  fold (src_entry_assign_entry (cell (ring_data r) (offset r i)) e).
  rewrite (proj2 (OccupiedCopy _ e B)).
  cbn [set_ring_data set_ring_slots ring_data ring_slots ring_capacity ring_mirror].
  destruct (offset r i <? ring_mirror r); [|reflexivity].
  rewrite get_put, (proj2 (OccupiedCopy _ e B)). reflexivity.
Qed.

Lemma put_bounded data i e :
  payload_bounds data -> bounded e -> payload_bounds (put data i e).
Proof.
  intros Bound E j J. destruct (Nat.eq_dec j i) as [->|Ne].
  - rewrite get_put;exact E.
  - rewrite get_other by exact Ne. apply Bound;exact J.
Qed.

Lemma ring_write_ok r i e : ring_ok r -> bounded e -> ring_ok (write_slot r i e).
Proof.
  intros R B. rewrite ring_write_value by auto. destruct R as [D L Size Slots Mirror Payload].
  constructor; cbn [ring_mirror ring_capacity ring_slots ring_data]; auto.
  - unfold updated_data. destruct (offset r i <? ring_mirror r); now rewrite !extent_put.
  - intros j J. unfold updated_data. pose proof (offset_lt r i ltac:(constructor;auto)).
    destruct (Nat.ltb_spec (offset r i) (ring_mirror r)).
    + destruct (Nat.eq_dec j (offset r i)) as [-> | Other].
      * rewrite get_put, get_other by lia. now rewrite get_put.
      * rewrite !get_other by lia. apply Mirror; auto.
    + rewrite !get_other by lia. apply Mirror; auto.
  - unfold updated_data. destruct (offset r i <? ring_mirror r);auto using put_bounded.
Qed.

Lemma written_cells r i e j : ring_ok r -> bounded e -> j < ring_capacity r ->
  cell (ring_data (write_slot r i e)) j =
    (if j =? offset r i then e else cell (ring_data r) j).
Proof.
  intros R B J. rewrite ring_write_value by auto. cbn [ring_data]. unfold updated_data.
  destruct (offset r i <? ring_mirror r); [rewrite get_other by lia|]; reflexivity.
Qed.

Lemma offset_write r i e j : bounded e -> offset (write_slot r i e) j = offset r j.
Proof. intro B. rewrite ring_write_value by auto. reflexivity. Qed.

Theorem RingStore r i e : ring_ok r -> 0 < i -> bounded e ->
  let r' := write_slot r i e in
  req_log_ring_store r (position (entry_term e) i) (entry_type e) (entry_config e) (entry_value e) /\
  ring_ok r' /\ ring_capacity r' = ring_capacity r /\ ring_mirror r' = ring_mirror r /\
  at_index r' i = e /\ meta r' i = empty_log_slot /\
  forall j, 0 < j -> j < i -> i - j < ring_capacity r ->
    at_index r' j = at_index r j /\ meta r' j = meta r j.
Proof.
  intros R I B. cbn zeta. split; [now apply ring_write_safe|].
  split; [now apply ring_write_ok|]. split; [now rewrite ring_write_value|].
  split; [now rewrite ring_write_value|].
  unfold at_index at 1, src_log_ring_at at 1. fold (offset (write_slot r i e) i).
  rewrite offset_write by auto. rewrite written_cells by (auto using offset_lt). rewrite Nat.eqb_refl.
  split; [reflexivity|]. split.
  - rewrite ring_write_value by auto. apply get_put.
  - intros j J H L. pose proof (unique_offset _ _ _ R J H L) as U.
    unfold at_index at 1, src_log_ring_at at 1. fold (offset (write_slot r i e) j).
    rewrite offset_write by auto. rewrite written_cells by (auto using offset_lt).
    rewrite (proj2 (Nat.eqb_neq _ _) U). split; [reflexivity|].
    rewrite ring_write_value by auto. apply get_other. exact U.
Qed.

Lemma mirrored_read r j : ring_ok r -> j < extent (ring_data r) ->
  cell (ring_data r) j = cell (ring_data r) (j mod ring_capacity r).
Proof.
  intros [D B Size Slots Mirror P] J. rewrite wrap by lia.
  destruct (Nat.ltb_spec j (ring_capacity r)); [reflexivity|].
  replace j with (ring_capacity r + (j - ring_capacity r)) at 1 by lia.
  apply Mirror. lia.
Qed.

Theorem RingView r first count : ring_ok r -> 0 < first ->
  let batch := src_log_ring_view r (mk_log_index first) count in
  req_log_ring_view r (mk_log_index first) count /\
  length batch = Nat.min count (extent (ring_data r) - offset r first) /\
  (count <= ring_mirror r -> length batch = count) /\
  (0 < count -> 0 < length batch) /\
  forall j, j < length batch -> nth_error batch j = Some (at_index r (first + j)).
Proof.
  intros R F. pose proof (offset_lt r first R). pose proof (data_size r R).
  pose proof (ring_dimensions r R). unfold req_log_ring_view, src_log_ring_view.
  fold (offset r first). cbn zeta. rewrite borrow_size.
  split; [split; [now apply offset_defined|lia]|].
  split; [reflexivity|]. split; [lia|]. split; [lia|].
  intros j J. rewrite borrow_at by auto. f_equal.
  rewrite mirrored_read by (auto || lia).
  unfold at_index, src_log_ring_at. fold (offset r (first + j)).
  now rewrite offset_add.
Qed.

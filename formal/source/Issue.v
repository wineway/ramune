Require Export Append.

Definition open_gate c := gate_state (c_barrier c) = gate_phase_open.
Definition fresh_io o := tkt_serial (io_id (out_io o)) = 0.
Definition fresh_ticket c i := mk_ticket (opt_incarnation (c_opt c)) (S (c_serial c)) i.
Definition new_write c op first xs :=
  mk_write (fresh_ticket c first) op (c_hard c) xs None false.

Definition set_meta c i s :=
  let r := c_log c in
  set_c_log c (set_ring_slots r (put (ring_slots r) (offset r i) s)).

Definition mark c i n :=
  let d := set_c_serial c (S (c_serial c)) in
  let d' := set_meta d i (set_slot_serial (metadata d i) (c_serial d)) in
  set_meta d' i (set_slot_length (metadata d' i) n).

Definition exclusive c op first n :=
  (op =? operation_replace) ||
  ((first <=? c_config_index c) && (c_config_index c <? first + n)).

Definition submit_write c w :=
  set_c_barrier (set_c_serial c (S (c_serial c)))
    (src_write_barrier_submit (c_barrier c) w).

Theorem IssueSource c op first n o :
  retained c -> open_gate c -> fresh_io o ->
  (op = operation_append \/ op = operation_replace) ->
  src_core_start c < first -> 0 < n -> first + n = c_last c + 1 ->
  n <= opt_batch (c_opt c) ->
  let xs := map (contents c) (seq first n) in
  let w := new_write c op first xs in
  req_core_issue c op first n o /\
  src_core_issue c op first n o =
    ((if exclusive c op first n then submit_write c w else mark c first n), set_out_io o w).
Proof.
  intros R Open Free Op F N End B.
  pose proof (ViewExact _ _ _ R F N ltac:(lia) B) as V.
  pose proof (valid_ring _ R) as Ring.
  split.
  - unfold req_core_issue, src_write_barrier_blocked, open_gate, fresh_io in *.
    cbn zeta. rewrite Free, Open, V, length_map, length_seq.
    split; [intros; exact I|]. split; [reflexivity|]. split; [apply view_defined; auto|].
    split; [rewrite andb_true_iff, Nat.eqb_eq, truth_spec;lia|].
    split; [pose proof (proj2 machine_bounds); pose proof (top_range _ R);lia|].
    destruct (orb _ _).
    + unfold req_write_barrier_submit.
      cbn [set_c_serial set_out_io c_barrier c_serial out_io io_id tkt_serial io_type].
      rewrite Open. destruct Op as [-> | ->]; split; reflexivity.
    + split; [apply offset_defined; auto;lia|].
      pose proof (offset_lt _ first Ring). unfold offset in *.
      cbn [set_c_log c_log set_ring_slots ring_slots set_c_serial].
      rewrite !extent_put, (slots_size _ Ring). tauto.
  - cbn zeta. unfold src_core_issue. rewrite V. cbn zeta.
    unfold exclusive. cbn [set_c_serial c_config_index].
    destruct (orb _ _); reflexivity.
Qed.

Lemma set_meta_same c i s : metadata (set_meta c i s) i = s.
Proof. apply get_put. Qed.

Lemma set_meta_other c i j s : offset (c_log c) j <> offset (c_log c) i ->
  metadata (set_meta c i s) j = metadata c j.
Proof. intro H. apply get_other. exact H. Qed.

Lemma slot_distinct c i j : retained c ->
  src_core_start c < i <= c_last c -> src_core_start c < j <= c_last c ->
  j <> i -> offset (c_log c) j <> offset (c_log c) i.
Proof.
  intros [R S L Size C M] I J H. destruct (lt_dec j i).
  - apply unique_offset; auto;lia.
  - apply not_eq_sym, unique_offset; auto;lia.
Qed.

Lemma meta_retained c i s : retained c -> retained (set_meta c i s).
Proof.
  intros [R S L Size C M]. constructor; auto.
  destruct R as [RD RB RS RL RM RP].
  exact (Build_ring_ok (c_log (set_meta c i s)) RD RB RS RL RM RP).
Qed.

Theorem OrdinaryTicket c i n : retained c ->
  src_core_start c < i <= c_last c -> metadata c i = empty_log_slot ->
  let d := mark c i n in
  retained d /\ c_durable d = c_durable c /\ c_commit d = c_commit c /\
  c_serial d = S (c_serial c) /\ c_barrier d = c_barrier c /\
  metadata d i = mk_log_slot (S (c_serial c)) n false 0 0 0 /\
  (forall j, contents d j = contents c j) /\
  forall j, src_core_start c < j <= c_last c -> j <> i -> metadata d j = metadata c j.
Proof.
  intros R I Empty. unfold mark. cbn zeta.
  split.
  - apply meta_retained, meta_retained. destruct R. constructor; auto.
  - do 4 (split; [reflexivity|]).
    split.
    + rewrite !set_meta_same. change (metadata (set_c_serial c (S (c_serial c))) i) with (metadata c i).
      rewrite Empty. reflexivity.
    + split; [intros; reflexivity|].
      intros j J D. pose proof (slot_distinct c i j R I J D) as L.
      rewrite !set_meta_other by exact L. reflexivity.
Qed.

Theorem ExclusiveTicket c op i xs :
  let w := new_write c op i xs in
  let d := submit_write c w in
  gate_state (c_barrier d) = gate_phase_submitted /\
  gate_request (c_barrier d) = set_io_batch w [] /\
  c_durable d = c_durable c /\ c_serial d = S (c_serial c).
Proof. repeat split; reflexivity. Qed.

Theorem TicketInjective a b i j : fresh_ticket a i = fresh_ticket b j ->
  opt_incarnation (c_opt a) = opt_incarnation (c_opt b) /\ c_serial a = c_serial b /\ i=j.
Proof. unfold fresh_ticket. intro H. inversion H. auto. Qed.

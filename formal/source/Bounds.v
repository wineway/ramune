Require Export Ring.
Require Import Quorum Masks Cpp.

Local Transparent log_limit max_capacity max_serial.

Lemma machine_bounds :
  1024 * 64 + 65 < max_capacity /\ 2 * max_capacity + 1 < log_limit /\
  2 * log_limit + 1 = max_serial.
Proof.
  unfold log_limit, max_capacity, max_serial.
  split; [|split]; [rewrite <- Nat.compare_lt_iff, Nat2N.inj_compare
                |rewrite <- Nat.compare_lt_iff, Nat2N.inj_compare |apply Nat2N.inj];
    rewrite !Nat2N.inj_add, ?Nat2N.inj_mul, !Nat2N.inj_pred, !Nat2N.inj_pow; vm_compute; reflexivity.
Qed.

Local Opaque log_limit max_capacity max_serial.

Lemma truth_spec i : truth i = true <-> i <> 0.
Proof. unfold truth. rewrite negb_true_iff, Nat.eqb_neq. tauto. Qed.

Lemma nonzero_spec i : nonzero i = true <-> i <> 0%N.
Proof. unfold nonzero. rewrite negb_true_iff, N.eqb_neq. tauto. Qed.

Lemma bit_live i : nonzero (cpp_bit i) = true <-> node i.
Proof.
  rewrite nonzero_spec. destruct (BitSource i) as [A [B C]]. split.
  - intro H. unfold node in *. destruct (le_dec 1 i), (le_dec i 64); auto;
      exfalso; apply H, B; lia.
  - intro H. rewrite (proj2 (proj2 (A H))). apply N.pow_nonzero. discriminate.
Qed.

Record options_ok (o : options_t) : Prop := {
  identity_ok : node (opt_self o);
  group_ok : 0 < opt_group o;
  incarnation_ok : 0 < opt_incarnation o;
  genesis_ok : word (opt_initial o) /\ opt_initial o <> 0%N;
  capacity_ok : 4 <= opt_capacity o <= max_capacity;
  batch_ok : 0 < opt_batch o <= opt_window o;
  window_ok : opt_window o <= opt_capacity o;
  pipeline_ok : 0 < opt_pipeline o <= 1024;
  budget_ok : 0 < opt_apply_budget o;
  image_ok : 0 < opt_snapshot_limit o
}.

Lemma start_defined c : req_core_start c.
Proof. unfold req_core_start. destruct (present (c_base c)); auto. Qed.

Record retained (c : core_t) : Prop := {
  valid_ring : ring_ok (c_log c);
  live_range : src_core_start c <= c_last c;
  top_range : c_last c < log_limit;
  retained_size : c_last c - src_core_start c <= ring_capacity (c_log c);
  capacity_agrees : ring_capacity (c_log c) = opt_capacity (c_opt c);
  mirror_agrees : ring_mirror (c_log c) = opt_batch (c_opt c)
}.

Definition contents c i := at_index (c_log c) i.
Definition metadata c i := meta (c_log c) i.

Lemma term_defined c i : retained c -> req_core_term_at c i.
Proof.
  intros [R S L Size C M]. unfold req_core_term_at.
  pose proof (start_defined c). split; [auto|].
  destruct (orb _ _) eqn:Outside; [exact I|].
  rewrite orb_false_iff, !Nat.ltb_ge in Outside.
  split; [auto|]. destruct (Nat.eqb_spec i (src_core_start c)).
  - destruct (present (c_base c)); auto.
  - exact (proj1 (access_defined _ i R ltac:(lia))).
Qed.

Lemma view_defined c i n : retained c -> req_core_view c i n.
Proof.
  intros [R S L Size C M]. unfold req_core_view. split; [apply start_defined|].
  destruct (orb _ _) eqn:Outside; [exact I|].
  rewrite orb_false_iff, Nat.leb_gt, Nat.ltb_ge in Outside.
  pose proof machine_bounds. split; [lia|]. split; [lia|].
  exact (proj1 (RingView _ i _ R ltac:(lia))).
Qed.

Definition reflects (c : core_t) (first : nat) (xs : list entry_t) :=
  forall j, j < length xs -> nth_error xs j = Some (contents c (first + j)).

Theorem CoreView c first n : retained c -> src_core_start c < first -> first <= c_last c ->
  let batch := src_core_view c first n in
  req_core_view c first n /\ length batch <= n /\ length batch <= c_last c - first + 1 /\
  (n <= opt_batch (c_opt c) -> length batch = Nat.min n (c_last c - first + 1)) /\
  (0 < n -> 0 < length batch) /\ reflects c first batch.
Proof.
  intros R F L. split; [now apply view_defined|].
  unfold src_core_view.
  rewrite (proj2 (Nat.leb_gt _ _) F), (proj2 (Nat.ltb_ge _ _) L). cbn [orb].
  destruct R as [Ring S Top Size C M].
  destruct (RingView _ first (Nat.min n (c_last c - first + 1)) Ring ltac:(lia))
    as [_ [Len [Full [Live Values]]]].
  split; [lia|]. split; [lia|]. split; [intros; apply Full; lia|].
  split; [intros; apply Live; lia|]. exact Values.
Qed.

Lemma reflects_exact c first xs : reflects c first xs ->
  xs = map (contents c) (seq first (length xs)).
Proof.
  intro H. apply nth_ext with (d := empty_entry) (d' := contents c 0).
  - rewrite length_map, length_seq. reflexivity.
  - intros i I.
    specialize (H i I). rewrite (nth_error_nth' _ empty_entry I) in H.
    rewrite map_nth, seq_nth by auto. congruence.
Qed.

Corollary ViewExact c first n : retained c -> src_core_start c < first ->
  0 < n -> first + n <= c_last c + 1 -> n <= opt_batch (c_opt c) ->
  src_core_view c first n = map (contents c) (seq first n).
Proof.
  intros R F N Bound B. destruct (CoreView c first n R F ltac:(lia))
    as [_ [_ [_ [Full [_ Values]]]]].
  rewrite (reflects_exact _ _ _ Values), Full, Nat.min_l by lia. reflexivity.
Qed.

Require Export Append.
Require Import Cpp Masks.

Lemma config_equal a b : configuration_eq a b = true <-> a = b.
Proof.
  destruct a,b. unfold configuration_eq. cbn.
  rewrite andb_true_iff, !N.eqb_eq. intuition congruence.
Qed.

Lemma ticket_equal a b : ticket_eq a b = true <-> a = b.
Proof.
  destruct a,b. unfold ticket_eq. cbn.
  rewrite !andb_true_iff, !Nat.eqb_eq. intuition congruence.
Qed.

Lemma command_equal a b : command_eq a b = true <-> a = b.
Proof.
  unfold command_eq. rewrite andb_true_iff,Nat.eqb_eq.
  destruct (list_eq_dec _ a b);intuition congruence.
Qed.

(* The stored operand bounds the memcmp length even before the incoming
   suffix has passed validation. A different length short-circuits it. *)
Theorem ComparisonBounds c i other :
  retained c -> req_entry_eq (contents c i) other.
Proof.
  intro R. pose proof (valid_ring _ R) as Log.
  assert (Bytes : bounded (contents c i)).
  { apply (ring_payloads _ Log).
    rewrite (data_size _ Log). pose proof (offset_lt _ i Log).
    change (offset (c_log c) i < ring_capacity (c_log c) + ring_mirror (c_log c));lia. }
  unfold req_entry_eq,req_command_eq,bounded in *.
  intros _ _ _ Eq. apply Nat.eqb_eq in Eq. lia.
Qed.

Theorem EntryEquality a b : entry_eq a b = true <-> a = b.
Proof.
  destruct a,b. unfold entry_eq. cbn.
  rewrite !andb_true_iff, !Nat.eqb_eq, config_equal, command_equal. intuition congruence.
Qed.

Definition initial_config (o : options_t) := mk_configuration (opt_initial o) 0%N.

Record snapshot_ok s o t : Prop := {
  snapshot_position : 0 < snap_index s < log_limit;
  snapshot_term_ok : 0 < snap_term s <= t;
  snapshot_live : cfg_voters (snap_config s) <> 0%N;
  snapshot_origin : snap_config_index s <= snap_index s;
  snapshot_genesis : snap_config_index s = 0 -> snap_config s = initial_config o;
  snapshot_bytes : length (snap_data s) <= opt_snapshot_limit o
}.

Theorem ValidateSnapshot s o t :
  req_valid_snapshot s o t /\ (src_valid_snapshot s o t = true <-> snapshot_ok s o t).
Proof.
  split; [exact I|]. unfold src_valid_snapshot.
  rewrite !andb_true_iff, orb_true_iff, !truth_spec, nonzero_spec, Nat.ltb_lt,
    !Nat.leb_le, config_equal. fold (initial_config o).
  split.
  - intros [[[[[[[I L] T] B] V] P] G] D]. constructor; intuition lia.
  - intros [I T V P G D]. destruct (Nat.eq_dec (snap_config_index s) 0); intuition lia.
Qed.

Definition hard_ok h :=
  hard_term h < log_limit /\ hard_vote h <= 64 /\ (hard_term h = 0 -> hard_vote h = 0).
Definition base_ok b o t :=
  match b with None => True | Some s => snapshot_ok s o t end.
Definition image_metadata o r :=
  hard_ok (recov_state r) /\ base_ok (recov_base r) o (hard_term (recov_state r)) /\
  length (recov_suffix r) <= opt_capacity o.

Lemma truth_false t : truth t = false <-> t = 0.
Proof. unfold truth. now rewrite negb_false_iff, Nat.eqb_eq. Qed.

Lemma nonzero_false t : nonzero t = false <-> t = 0%N.
Proof. unfold nonzero. now rewrite negb_false_iff, N.eqb_eq. Qed.

Theorem ValidateOptions o r : options_ok o -> image_metadata o r ->
  req_validate o r /\ src_validate o r = o.
Proof.
  intros [Self Group Inc [Word Genesis] Cap Batch Win Pipe Budget Img]
    [[HT [HV Grant]] [Snapshot Limit]].
  unfold req_validate, src_validate. cbn zeta.
  match goal with |- (if ?test then _ else _) /\ _ => assert (Options : test = false) end.
  { rewrite !orb_false_iff, !negb_false_iff, bit_live, nonzero_spec, !truth_spec,
        !Nat.ltb_ge. intuition lia. }
  rewrite Options.
  match goal with |- (_ /\ (if ?test then _ else _)) /\ _ => assert (Image : test = false) end.
  { rewrite !orb_false_iff, !andb_false_iff, !negb_false_iff, truth_spec, truth_false,
      Nat.leb_gt, !Nat.ltb_ge. split; [|assumption]. split.
    - destruct (Nat.eq_dec (hard_term (recov_state r)) 0); intuition lia.
    - destruct (recov_base r) as [s|]; [right|now left].
      now apply (proj2 (ValidateSnapshot _ _ _)). }
  rewrite Image. split; [split; [intros;split;[auto|exact I]|exact I]|reflexivity].
Qed.

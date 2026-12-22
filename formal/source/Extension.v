Require Export Validation.

Definition effective cfg e := if src_entry_membership e then entry_config e else cfg.
Definition legal_config cfg e :=
  match entry_type e with
  | 0 | 1 => entry_config e = empty_configuration
  | 2 => cfg_next cfg = 0%N /\
         cfg_voters (entry_config e) = cfg_voters cfg /\
         cfg_next (entry_config e) <> 0%N /\
         cfg_next (entry_config e) <> cfg_voters cfg
  | 3 => cfg_next cfg <> 0%N /\
         cfg_voters (entry_config e) = cfg_next cfg /\
         cfg_next (entry_config e) = 0%N
  | _ => False
  end.
Definition legal_entry cfg low high e :=
  entry_term e <> 0 /\ low <= entry_term e /\ entry_term e <= high /\ bounded e /\
  (entry_type e = kind_data \/ length (entry_value e) = 0) /\ legal_config cfg e.

Fixpoint extension cfg low high xs :=
  match xs with
  | [] => True
  | e::tail => legal_entry cfg low high e /\ extension (effective cfg e) (entry_term e) high tail
  end.

Lemma scan_total {A B} (step : A -> B -> option A) valid xs z :
  (forall a x, valid a x) -> scan_safe step valid xs z.
Proof.
  intro V. revert z. induction xs; intro z; [exact I|]. cbn [scan_safe].
  split; [apply V|]. destruct (step z a); auto.
Qed.

Lemma extension_defined c cfg xs low high : req_core_valid_extension c cfg xs low high.
Proof.
  unfold req_core_valid_extension. apply scan_total. intros [g t] e.
  cbn beta iota zeta. repeat match goal with |- if ?b then _ else _ => destruct b; [exact I|] end.
  destruct (entry_type e) as [|[|[|[|x]]]]; exact I.
Qed.

Lemma scan_guard {A B} (step : A -> B -> option A) xs (b : bool) (x : option A) :
  (match (if b then None else x) with None => false | Some s => scan step xs s end) = true
  <-> b = false /\ (match x with None => false | Some s => scan step xs s end) = true.
Proof. destruct b;intuition discriminate. Qed.

Lemma extension_cons c cfg low high e xs :
  src_core_valid_extension c cfg (e::xs) low high = true <->
  legal_entry cfg low high e /\
  src_core_valid_extension c (effective cfg e) xs (entry_term e) high = true.
Proof.
  unfold src_core_valid_extension, legal_entry, legal_config, bounded, effective, src_entry_membership.
  cbn beta iota zeta delta [scan].
  rewrite !scan_guard, !orb_false_iff, andb_false_iff, !negb_false_iff,
    !Nat.ltb_ge, truth_spec, truth_false, Nat.eqb_eq.
  destruct (entry_type e) as [|[|[|[|k]]]]; cbn [kind_joint kind_final Nat.eqb orb];
    try rewrite scan_guard; rewrite ?orb_false_iff, ?orb_false_iff, ?negb_false_iff,
      ?N.eqb_neq, ?N.eqb_eq, ?nonzero_spec, ?nonzero_false, ?config_equal;
    cbn beta iota; intuition discriminate.
Qed.

Theorem ExtensionSource c cfg xs low high :
  req_core_valid_extension c cfg xs low high /\
  (src_core_valid_extension c cfg xs low high = true <-> extension cfg low high xs).
Proof.
  split; [apply extension_defined|].
  revert cfg low. induction xs; intros cfg low; [split;intro; [exact I|reflexivity]|].
  cbn [extension]. now rewrite extension_cons, IHxs.
Qed.

Lemma extension_data cfg low high xs : extension cfg low high xs -> Forall bounded xs.
Proof.
  revert cfg low. induction xs; intros cfg low H; [constructor|].
  destruct H as [Check Tail]. constructor; [unfold legal_entry in Check; tauto|eapply IHxs; eauto].
Qed.

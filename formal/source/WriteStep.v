Require Export WinStep.
Local Opaque ids Quorum family_eq set_eq.

Definition extend_tape (s : scene) c xs :=
  amend s (archive (genesis_mask s) (elections s) (decisions s) (winners s)
    (key_update (tapes s) c (tapes s c ++ xs)) (grants s)).

Lemma tape_now s c xs : tapes (extend_tape s c xs) c = tapes s c ++ xs.
Proof. unfold extend_tape,amend;cbn [catalog tapes];apply key_now. Qed.
Lemma tape_other s c xs a : a <> c -> tapes (extend_tape s c xs) a = tapes s a.
Proof. unfold extend_tape,amend;cbn [catalog tapes];apply key_other. Qed.

Lemma tape_progress s c xs : by_owner (nominee c) s (extend_tape s c xs).
Proof.
  constructor;[|reflexivity|auto|intros;apply tape_other;congruence|auto].
  constructor;[|apply le_n|reflexivity|auto|auto].
  constructor;[reflexivity|apply incl_refl|apply incl_refl|reflexivity|].
  intros a A. destruct (key_eq_dec a c) as [->|Other].
  - rewrite tape_now. apply prefix_app.
  - rewrite tape_other by auto. apply prefix_self.
Qed.

Lemma tape_registry s c xs : registry s ->
  extension_facts s (extend_tape s c xs) c -> registry (extend_tape s c xs).
Proof.
  intros R More. pose proof (progress _ _ _ (tape_progress s c xs)) as P.
  pose proof (extended _ _ P) as G.
  apply (ExtendRegistry _ _ R P (same_chronology _ _ R G eq_refl)).
  - intros a A. left. split;[exact A|]. destruct (key_eq_dec a c) as [->|Other];[exact More|].
    exact (untouched_tape _ _ _ R G A (tape_other s c xs a Other)).
  - intros;now left.
  - exact (append_only _ R).
Qed.

Definition addition s c e := extend_tape s c [authored (nominee c) e].
Definition source_publish h c e :=
  src_entry_membership e = true ->
  exists d, In d (decisions h) /\ custodian d = c /\
    Voters_Published (cfg_position h c (tip h c)) (S (tip h c)) (successor_at h c (tip h c))
      (destination (entry_config e)) (position d) (family (entry_config e)) = true.

Lemma newest_slot s c e :
  entry_term e = period c ->
  let z := addition s c e in
  tip z c = S (tip s c) /\ who z c (S (tip s c)) = c /\
  at_position z c (S (tip s c)) =
    if src_entry_membership e then (entry_config e,S (tip s c)) else at_position s c (tip s c).
Proof.
  intro T. unfold addition,tip,who,written_by,occupied,at_position.
  rewrite tape_now,length_app. cbn [length]. rewrite Nat.add_1_r,Nat.sub_1_r. cbn [Nat.pred].
  split;[reflexivity|]. split.
  - rewrite app_nth2 by lia. rewrite Nat.sub_diag. change (campaign_id (entry_term e) (nominee c) = c).
    rewrite T. destruct c;reflexivity.
  - replace (S (length (tapes s c))) with (length (tapes s c ++ [authored (nominee c) e])) at 1
      by (rewrite length_app;cbn [length];lia).
    rewrite !latest_at_end,latest_add. reflexivity.
Qed.
Lemma prior_configuration s c :
  cfg_position s c (tip s c) = snd (latest (genesis_mask s) (tapes s c)) /\
  successor_at s c (tip s c) = destination (fst (latest (genesis_mask s) (tapes s c))) /\
  electorate s c (tip s c) = family (fst (latest (genesis_mask s) (tapes s c))).
Proof. unfold tip,cfg_position,successor_at,electorate,at_position. now rewrite latest_at_end. Qed.

Lemma publication_family i j source dest k f :
  Voters_Published i j source dest k f = true -> family_eq f [source;dest] = true.
Proof.
  unfold Voters_Published. cbn [forallb]. rewrite !andb_true_iff. tauto.
Qed.
Lemma newest_record s c e :
  registry s -> In c (elections s) -> entry_term e = period c -> source_publish s c e ->
  TRecord (addition s c e) c (S (tip s c)).
Proof.
  intros R C Epoch Proof. set (z := addition s c e).
  pose proof (extended s z (progress _ _ _ (tape_progress s c [authored (nominee c) e]))) as G.
  destruct (newest_slot s c e Epoch) as [Size [Owner Step]]. fold z in Size,Owner,Step.
  pose proof (cfg_before s c (tip s c)) as Bound.
  destruct (config_stable s z c _ G C (le_n _)) as [Pos [Previous [Family _]]].
  pose proof (grow_destination _ _ _ _ (provenance _ R) G C (le_n _)) as Dest.
  rewrite (destination_of_index _ _ _ R C (le_n _)) in Dest.
  assert (After : TDest z c (S (tip s c)) = destination (fst (at_position z c (S (tip s c))))).
  { unfold TDest. rewrite Owner. reflexivity. }
  unfold TRecord. rewrite Nat.sub_1_r. cbn [Nat.pred]. rewrite Pos,Previous,Family,Dest,After.
  destruct (src_entry_membership e) eqn:M.
  - assert (Here : cfg_position z c (S (tip s c)) = S (tip s c)) by
      (unfold cfg_position;now rewrite Step).
    assert (Prior : antecedent z c (S (tip s c)) = cfg_position s c (tip s c)) by
      (unfold antecedent;rewrite Here,Nat.sub_1_r;exact Pos).
    assert (New : electorate z c (S (tip s c)) = family (entry_config e)) by
      (unfold electorate;rewrite Step;reflexivity).
    assert (Auth : inherited z c < S (tip s c)) by
      (change (inherited s c < S (tip s c));pose proof (inherited_bound _ _ (all_candidates _ R _ C));lia).
    rewrite Here,Nat.eqb_refl,Prior,Step,New,(proj2 (Nat.ltb_lt _ _) Auth).
    destruct (Proof M) as [d [D [Who Published]]].
    split;[reflexivity|]. split;[apply list_finite|]. split;[exact (publication_family _ _ _ _ _ _ Published)|].
    exists d. split;[exact D|]. unfold TPublishedAt. rewrite After,Nat.sub_1_r. cbn [Nat.pred].
    rewrite Prior,Dest,Step,New. pose proof (decision_bounds _ _ (all_direct _ R _ D)) as [_ [_ Limit]].
    rewrite Who in Limit. split;[exact Who|]. split;[lia|exact Published].
  - assert (Here : cfg_position z c (S (tip s c)) = cfg_position s c (tip s c)) by
      (unfold cfg_position;now rewrite Step).
    assert (Prior : antecedent z c (S (tip s c)) = antecedent s c (tip s c)) by
      (unfold antecedent;rewrite Here;exact (proj1 (config_stable s z c (cfg_position s c (tip s c)-1) G C ltac:(lia)))).
    assert (Old : electorate z c (S (tip s c)) = electorate s c (tip s c)) by
      (unfold electorate;rewrite Step;reflexivity).
    rewrite Here,(proj2 (Nat.eqb_neq (cfg_position s c (tip s c)) (S (tip s c))) ltac:(lia)),Prior,Step,Old.
    split;[reflexivity|]. split;[reflexivity|]. split;[apply set_same|apply family_same].
Qed.
Definition entry_in_term h c e :=
  entry_term e = period c /\ bounded e /\
  (entry_type e = kind_data \/ length (entry_value e) = 0) /\
  legal_config (fst (latest (genesis_mask h) (tapes h c))) e /\ transition_ok_at e.

Theorem WriteSlot s c e :
  registry s -> In c (elections s) -> entry_in_term s c e -> source_publish s c e ->
  registry (addition s c e).
Proof.
  intros R C [Term [Length [Kind [Allowed Step]]]] Pub.
  pose proof (all_candidates _ R _ C) as A.
  destruct (newest_slot s c e Term) as [Size [Owner Next]].
  apply (tape_registry _ _ _ R). split.
  - unfold addition;rewrite tape_now. apply (tape_append _ _ _ _ _ (tape_format _ _ A) (candidate_node _ _ A));[|exact Step].
    pose proof (tape_end _ _ _ (tape_format _ _ A)). pose proof (elected_period _ _ A).
    split;[lia|]. split;[lia|]. split;[lia|]. auto.
  - intros k K. change (tip s c < k <= tip (addition s c e) c) in K.
    replace k with (S (tip s c)) by lia. split;[exact Owner|exact (newest_record _ _ _ R C Term Pub)].
Qed.

Definition author_entries c es := map (authored (nominee c)) es.
Definition ordinary_in c e := entry_term e = period c /\ bounded e /\
  (entry_type e = kind_data \/ entry_type e = kind_noop /\ entry_value e = []) /\
  entry_config e = empty_configuration.

Lemma ordinary_slot h c e : ordinary_in c e -> entry_in_term h c e /\ source_publish h c e.
Proof.
  intros [Time [Size [Kind Empty]]].
  assert (No : src_entry_membership e = false).
  { unfold src_entry_membership. destruct Kind as [->|[-> _]];reflexivity. }
  split;[|intros H;congruence]. split;[exact Time|]. split;[exact Size|].
  split;[destruct Kind as [H|[_ ->]];auto|]. split.
  - unfold legal_config. destruct Kind as [->|[-> _]];exact Empty.
  - intro H;congruence.
Qed.

Fixpoint batch_writes s c es :=
  match es with
  | [] => s
  | e::tail => batch_writes (addition s c e) c tail
  end.

Record issued_history (s z : scene) c xs : Prop := {
  issued_by : by_owner (nominee c) s z;
  issued_elections : elections z = elections s;
  issued_decisions : decisions z = decisions s;
  issued_log : tapes z c = tapes s c ++ xs;
  issued_at : forall n, present_point z n = present_point s n;
  issued_time : moment z = moment s
}.

Lemma slot_history s c e :
  issued_history s (addition s c e) c [authored (nominee c) e].
Proof. constructor;try reflexivity;[apply tape_progress|apply tape_now]. Qed.
Lemma batch_history s c es : issued_history s (batch_writes s c es) c (author_entries c es).
Proof.
  revert s. induction es as [|e es IH];intro s;cbn [batch_writes].
  - constructor;try reflexivity;[apply stutter_owner|unfold author_entries;cbn;now rewrite app_nil_r].
  - destruct (IH (addition s c e)) as [P A D W N T].
    constructor;try assumption.
    + exact (owner_trans _ _ _ _ (issued_by _ _ _ _ (slot_history s c e)) P).
    + rewrite W,(issued_log _ _ _ _ (slot_history s c e)),<-app_assoc;reflexivity.
Qed.

Theorem WriteBatch s c es :
  registry s -> In c (elections s) -> Forall (ordinary_in c) es ->
  let z := batch_writes s c es in
  registry z /\ issued_history s z c (author_entries c es).
Proof.
  intros R C Check. split;[|apply batch_history].
  revert s R C. induction Check;intros s R C;[exact R|].
  destruct (ordinary_slot s _ _ H) as [Good Pub].
  exact (IHCheck _ (WriteSlot s c x R C Good Pub) C).
Qed.

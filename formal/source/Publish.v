Require Export Reconfigure.
Require Import Cpp Masks Spec Quorum.
Local Opaque ids.

Lemma equal_ids a b : set_eq a b = true <-> forall i, In i a <-> In i b.
Proof.
  unfold set_eq. rewrite andb_true_iff,!forallb_forall.
  split.
  - intros [X Y] i. split;intro;apply contains_spec;auto.
  - intro H. split;intros i I;apply contains_spec;apply H;auto.
Qed.
Lemma included_sets a b : included a b = true <->
  forall x, In x a -> exists y, In y b /\ forall i, In i x <-> In i y.
Proof.
  unfold included. rewrite forallb_forall.
  split;intros H x I;specialize (H x I).
  - apply existsb_exists in H. destruct H as [y [Y E]]. exists y. now rewrite <-equal_ids.
  - apply existsb_exists. destruct H as [y [Y E]]. exists y. now rewrite equal_ids.
Qed.
Lemma family_same a : family_eq a a = true.
Proof.
  unfold family_eq. rewrite andb_true_iff,included_sets.
  split;intros x X;exists x;tauto.
Qed.
Lemma family_repeat a : family_eq [a] [a;a] = true.
Proof.
  unfold family_eq. rewrite andb_true_iff,!included_sets.
  cbn [In]. split;intros x H;exists a;intuition congruence.
Qed.

Definition destination cfg := Voters_Successor (ids (cfg_voters cfg)) (ids (cfg_next cfg)).
Definition publish_at c cfg :=
  Voters_Published (c_config_index c) (S (c_last c))
    (destination (c_config c)) (destination cfg) (c_commit c) (family cfg).
Definition joint_config c := mk_configuration (cfg_voters (c_config c)) (chg_target (c_change c)).
Definition final_config c := mk_configuration (cfg_next (c_config c)) 0%N.
Definition config_entry c (joint : bool) :=
  if joint then mk_entry (term c) kind_joint (joint_config c) []
  else mk_entry (term c) kind_final (final_config c) [].

Definition target_ok c :=
  chg_target (c_change c) <> 0%N ->
  cfg_next (c_config c) = 0%N /\ c_config_index c <= c_commit c /\
  chg_target (c_change c) <> cfg_voters (c_config c).

Lemma stable_status c : src_core_membership c = change_phase_stable ->
  chg_target (c_change c) = 0%N /\ cfg_next (c_config c) = 0%N /\
  c_config_index c <= c_commit c.
Proof.
  unfold src_core_membership. destruct (nonzero (chg_target _)) eqn:G.
  - destruct (truth _);discriminate.
  - destruct (nonzero (cfg_next _)) eqn:J;destruct (Nat.ltb_spec (c_commit c) (c_config_index c));
      try discriminate. now rewrite (proj1 (nonzero_false _) G),(proj1 (nonzero_false _) J).
Qed.

Lemma new_target c goal : retained c -> quorum_ok (c_config c) ->
  word (chg_target (c_change c)) -> change_status c goal = status_ok ->
  target_ok (catch_up c goal).
Proof.
  intros R Q W Status. apply (proj1 (ChangeAdmission _ _ R)) in Status.
  destruct Status as [L [NZ [Different [_ [_ [Stage _]]]]]].
  rewrite <-(proj1 (proj2 (MembershipSource c Q W))) in Stage.
  destruct (stable_status _ Stage) as [_ [Next Previous]].
  intro. split;[exact Next|]. split;[exact Previous|exact Different].
Qed.

Definition can_publish c (joint : bool) :=
  if joint then chg_target (c_change c) <> 0%N
  else cfg_next (c_config c) <> 0%N /\ c_config_index c <= c_commit c.

Lemma mask_nonempty m : word m -> m <> 0%N -> empty (ids m) = false.
Proof.
  intros W N. rewrite mask_empty by auto.
  rewrite (proj2 (nonzero_spec _) N). reflexivity.
Qed.

Theorem PublishSource c joint :
  quorum_ok (c_config c) -> word (chg_target (c_change c)) ->
  target_ok c -> c_commit c <= c_last c -> can_publish c joint ->
  let e := config_entry c joint in
  legal_config (c_config c) e /\ quorum_ok (entry_config e) /\
  publish_at c (entry_config e) = true /\ c_config_index c <= c_commit c.
Proof.
  intros [Old [Live Next]] Goal Consistent Bound Action.
  assert (Zero : empty (ids 0%N) = true).
  { rewrite mask_empty by reflexivity. reflexivity. }
  destruct joint.
  - specialize (Consistent Action). destruct Consistent as [Stable [Prior Diff]].
    split; [split;[exact Stable|split;[reflexivity|now split]]|].
    split;[split;[exact Old|now split]|]. split;[|exact Prior].
    unfold publish_at,destination,family,Voters_Published,Voters_Successor,Sets.
    cbn [config_entry entry_config joint_config cfg_voters cfg_next forallb].
    rewrite Stable,Zero,(mask_nonempty _ Goal Action),family_same,(mask_nonempty _ Goal Action).
    rewrite (proj2 (Nat.leb_le _ _) Prior),(proj2 (Nat.ltb_lt (c_commit c) (S (c_last c))) ltac:(lia)).
    reflexivity.
  - destruct Action as [Present Prior].
    split;[split;[exact Present|split;reflexivity]|].
    split;[split;[exact Next|split;[exact Present|reflexivity]]|]. split;[|exact Prior].
    unfold publish_at,destination,family,Voters_Published,Voters_Successor,Sets.
    cbn [config_entry entry_config final_config cfg_voters cfg_next forallb].
    rewrite Zero,(mask_nonempty _ Next Present),family_repeat.
    rewrite (proj2 (Nat.leb_le _ _) Prior),(proj2 (Nat.ltb_lt (c_commit c) (S (c_last c))) ltac:(lia)).
    reflexivity.
Qed.

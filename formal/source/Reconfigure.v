Require Export Learners.
Require Import Cpp Masks.
Local Opaque ids take_ids.

Definition new_members c goal := minus_mask goal (cfg_voters (c_config c)).
Definition learners c goal := take_ids (new_members c goal).
Definition catch_up c goal := set_c_change c (mk_membership_change goal (c_last c)).
Definition change_status c goal :=
  if negb (c_state c =? phase_leader) then status_not_leader
  else if negb (nonzero goal) || N.eqb goal (cfg_voters (c_config c)) then status_invalid
  else if negb (src_core_ready c) || negb (change_stage c =? ChangePhase_Stable) ||
          (opt_capacity (c_opt c) <? c_last c - src_core_start c + 3)
       then status_busy else status_ok.

Lemma learner_set c goal : word goal ->
  NoDup (learners c goal) /\ length (learners c goal) <= 64 /\
  Forall node (learners c goal) /\
  forall i, In i (learners c goal) <->
    In i (ids goal) /\ ~In i (ids (cfg_voters (c_config c))).
Proof.
  intro W. pose proof (minus_word goal (cfg_voters (c_config c)) W) as Mask.
  destruct (take_spec _ Mask) as [ND [Size Selected]].
  split;[exact ND|]. split;[exact Size|]. split;[|apply minus_ids;auto].
  apply Forall_forall. intros i I.
  exact (proj1 (proj1 (ids_spec _ _) (proj1 (Selected _) I))).
Qed.

Theorem ChangeAdmission c goal :
  retained c ->
  (change_status c goal = status_ok <->
    c_state c = phase_leader /\ goal <> 0%N /\ goal <> cfg_voters (c_config c) /\
    0 < c_commit c /\ src_core_term_at c (c_commit c) = term c /\
    change_stage c = ChangePhase_Stable /\
    c_last c - src_core_start c + 3 <= opt_capacity (c_opt c)).
Proof.
  intro R. unfold change_status.
  split.
  - repeat match goal with |- (if ?b then _ else _) = _ -> _ =>
      destruct b eqn:?; [discriminate|] end.
    rewrite ?orb_false_iff,?negb_false_iff,?Nat.eqb_eq,?N.eqb_neq,?nonzero_spec,
      ?Nat.ltb_ge,?(proj2 (ReadySource _ R)) in *. tauto.
  - intros [L [NZ [Change [C [T [Stage Size]]]]]].
    rewrite L, Nat.eqb_refl,(proj2 (nonzero_spec _) NZ),(proj2 (N.eqb_neq _ _) Change),
      (proj2 (proj2 (ReadySource _ R)) (conj C T)),Stage,Nat.eqb_refl,
      (proj2 (Nat.ltb_ge _ _) Size). reflexivity.
Qed.

Theorem ReconfigureSource c ev o :
  retained c -> quorum_ok (c_config c) -> word (chg_target (c_change c)) ->
  word (change_voters ev) ->
  (c_state c = phase_leader -> rep_ok (c_replication c) /\ pipeline c) ->
  req_core_handle_reconfigure c ev o /\
  let '(d,q,s) := src_core_handle_reconfigure c ev o in
  let goal := change_voters ev in
  s = change_status c goal /\
  if s =? status_ok then
    enrolled (catch_up c goal) o (learners c goal) d q /\
    c_change d = mk_membership_change goal (c_last c)
  else d = c /\ q = o.
Proof.
  intros R Config Target Goal L.
  destruct (MembershipSource _ Config Target) as [Def [Stage _]].
  pose proof (proj1 (ReadySource _ R)) as Ready.
  pose proof (live_range _ R) as Start. pose proof (top_range _ R). pose proof machine_bounds.
  unfold req_core_handle_reconfigure,src_core_handle_reconfigure,change_status.
  rewrite Stage. cbn beta zeta. change ChangePhase_Stable with change_phase_stable.
  destruct (Nat.eqb_spec (c_state c) phase_leader) as [Leader|];[|repeat split;reflexivity].
  cbn [negb]. destruct (negb (nonzero _) || N.eqb _ _);[repeat split;reflexivity|].
  assert (Space : req_core_start c /\ src_core_start c <= c_last c /\
       c_last c - src_core_start c + 3 <= max_serial)
    by (split;[apply start_defined|lia]).
  destruct (orb (orb _ _) (Nat.ltb _ _));[split;[split;[auto|split;[auto|now split]]|repeat split;reflexivity]|].
  destruct (L Leader) as [W P].
  set (g := change_voters ev) in *. set (b := catch_up c g).
  assert (Log : retained b) by (now apply (same_storage c)).
  destruct (LearnerSource b o (learners c g) Log W P (proj1 (proj2 (proj2 (learner_set c _ Goal))))) as [Safe Post].
  split.
  - split;[auto|]. split;[auto|]. split;[auto|]. split;[exact (minus_word _ _ Goal)|exact Safe].
  - change (fold_left _ _ _) with (fold_left enroll (learners c g) (b,o)).
    destruct (fold_left enroll (learners c g) (b,o)) as [d q].
    split;[reflexivity|]. split;[exact Post|]. rewrite (learner_frame _ _ _ _ _ Post). reflexivity.
Qed.

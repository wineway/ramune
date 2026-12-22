Require Export ChangeWrite.
Require Import Cpp Masks.
Local Opaque ids take_ids.

Definition newcomers c := minus_mask (chg_target (c_change c)) (voters (c_config c)).
Definition caught c i := chg_through (c_change c) <=? matched (c_replication c) i.
Definition caught_all c := forallb (caught c) (take_ids (newcomers c)).
Definition check_goal c (_ : bool) i := req_replication_window_match (c_replication c) i.
Definition add_goal c (ok : bool) i := ok && caught c i.
Definition finished_goal c := set_c_change c (set_chg_through (c_change c) 0).

Lemma caught_fold c ns b :
  fold_left (add_goal c) ns b = b && forallb (caught c) ns.
Proof.
  revert b. induction ns;intro b;cbn [fold_left forallb].
  - now rewrite andb_true_r.
  - rewrite IHns. unfold add_goal. now rewrite andb_assoc.
Qed.
Theorem CatchupSource c :
  rep_ok (c_replication c) -> word (chg_target (c_change c)) ->
  word (newcomers c) /\
  fold_safe (add_goal c) (check_goal c) (take_ids (newcomers c)) true /\
  (caught_all c = true <->
    forall i, In i (ids (chg_target (c_change c))) -> ~In i (ids (voters (c_config c))) ->
      chg_through (c_change c) <= matched (c_replication c) i).
Proof.
  intros W Target. split;[now apply minus_word|].
  pose proof (minus_ids _ (voters (c_config c)) Target) as Members.
  fold (newcomers c) in Members. split.
  - apply fold_checks. intros i b I. rewrite Members,ids_spec in I.
    exact (peer_defined _ _ W (proj1 (proj1 I))).
  - unfold caught_all. rewrite forallb_forall. split.
    + intros H i A D. apply Nat.leb_le,H. rewrite Members. auto.
    + intros H i I. rewrite Members in I. apply Nat.leb_le. now apply H.
Qed.

Definition change_decision c :=
  if negb (src_core_ready c) then None
  else match change_stage c with
       | 1 => if negb (caught_all c) then None else Some (finished_goal c,true)
       | 2 => Some (c,true)
       | 4 => Some (c,false)
       | _ => None
       end.
Definition change_result c o :=
  match change_decision c with
  | None => (c,o)
  | Some (d,joint) => try_publish d o joint
  end.

Lemma stage_bound c : change_stage c < 6.
Proof. unfold change_stage, ChangePhase_Stage.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;unfold ChangePhase_Stable,ChangePhase_CatchingUp,ChangePhase_Draining,
    ChangePhase_JointPending,ChangePhase_JointCommitted,ChangePhase_FinalPending;lia.
Qed.

Theorem AdvanceChangeSource c o :
  retained c -> options_ok (c_opt c) -> c_durable c <= c_last c ->
  rep_ok (c_replication c) -> quorum_ok (c_config c) -> word (chg_target (c_change c)) ->
  fresh_io o ->
  req_core_advance_change c o /\ src_core_advance_change c o = change_result c o.
Proof.
  intros R Opt D W Q Target Fresh.
  destruct (MembershipSource _ Q Target) as [Member [Stage _]].
  destruct (CatchupSource _ W Target) as [Width [Checks _]].
  pose proof (proj1 (ReadySource c R)) as Ready.
  pose proof (ConfigWriteSource c true o R Opt D Fresh) as Joint.
  pose proof (ConfigWriteSource c false o R Opt D Fresh) as Final.
  assert (Log : retained (finished_goal c)) by (now apply (same_storage c)).
  pose proof (ConfigWriteSource (finished_goal c) true o Log Opt D Fresh) as Drained.
  pose proof (stage_bound c) as Bound.
  unfold req_core_advance_change,src_core_advance_change,change_result,change_decision.
  rewrite Stage. destruct (negb (src_core_ready c));[split;[now split|reflexivity]|].
  destruct (change_stage c) as [|[|[|[|[|[|x]]]]]];try lia;
    try (split;[split;[auto|now split]|reflexivity]).
  - cbn beta zeta iota.
    change (fold_left _ _ _) with (fold_left (add_goal c) (take_ids (newcomers c)) true).
    rewrite caught_fold. cbn [andb]. fold (caught_all c).
    destruct (negb (caught_all c)).
    + split;[split;[auto|split;[auto|split;[exact Width|now split]]]|reflexivity].
    + split;[split;[auto|split;[auto|split;[exact Width|split;[exact Checks|exact (proj1 Drained)]]]]|
       exact (proj2 Drained)].
  - split;[split;[auto|split;[auto|exact (proj1 Joint)]]|exact (proj2 Joint)].
  - split;[split;[auto|split;[auto|exact (proj1 Final)]]|exact (proj2 Final)].
Qed.

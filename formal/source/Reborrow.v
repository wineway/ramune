Require Export Delivery Step.
Local Opaque ids.

Definition reborrowed c :=
  if negb (truth (c_dispatched c)) || stopped c
  then empty_application
  else mk_application (c_applied c + 1)
      (map (contents c) (seq (c_applied c + 1) (c_dispatched c - c_applied c))).

Theorem ReborrowSource c :
  retained c -> cursors c -> can_reborrow c ->
  let a := src_core_pending_application c in
  req_core_pending_application c /\ a = reborrowed c /\
  req_application_last a /\
  src_application_last a = (if stopped c then 0 else c_dispatched c).
Proof.
  intros Log [Base App Top Busy] Room.
  unfold src_core_pending_application,req_core_pending_application,reborrowed.
  fold (stopped c).
  destruct (stopped c) eqn:Failed.
  - rewrite orb_true_r;now repeat split.
  - rewrite orb_false_r. destruct (truth (c_dispatched c)) eqn:Live.
    2: { unfold truth in Live. rewrite negb_false_iff,Nat.eqb_eq in Live;rewrite Live;now repeat split. }
    apply truth_spec in Live. destruct Busy as [Done|[Low High]];[contradiction|].
    cbn [negb]. pose proof (top_range _ Log). pose proof (proj2 (proj2 machine_bounds)).
    destruct (RingView _ (c_applied c + 1) (c_dispatched c - c_applied c)
      (valid_ring _ Log) ltac:(lia)) as [Valid [Size [_ [_ Bytes]]]].
    unfold can_reborrow in Room. rewrite (physical_room _ Log),Nat.min_l in Size by exact Room.
    pose proof (reflects_exact c _ _ Bytes) as Exact. rewrite Size in Exact.
    split;[split;[lia|now split;[lia|]]|].
    split;[now f_equal|]. unfold req_application_last,src_application_last.
    cbn [app_first app_batch]. rewrite Size.
    rewrite (proj2 (Nat.eqb_neq (c_dispatched c - c_applied c) 0) ltac:(lia)). lia.
Qed.

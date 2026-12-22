Require Export ReleaseAction.

Definition ordinary_action c t o d q :=
  let b := notified c (tkt_first t) in
  d = set_c_durable b (c_durable d) /\
  c_durable c <= c_durable d <= c_last c /\
  chain b (c_durable c) (c_durable d) /\ cumulative d (c_durable c) o q.

Lemma ordinary_ready c t o :
  operable c -> stopped c = false -> classify c t = Ordinary ->
  let '(d,q) := src_core_complete_appends (notified c (tkt_first t)) o in
  ordinary_action c t o d q /\ proceed d.
Proof.
  intros S Live Match.
  set (b := notified c (tkt_first t)).
  assert (R : retained b) by (apply meta_retained;exact (state_log _ S)).
  pose proof (proj2 (CompleteAppendsSource b o R (notify_correct _ _ (state_completion _ S) Match)
    (proj2 (state_durable _ S)))) as Post.
  destruct (src_core_complete_appends b o) as [d q]. split;[exact Post|].
  destruct Post as [Frame [[Before After] _]].
  pose proof (state_cursors _ S) as K.
  apply (frame_plain c _ S Live);rewrite Frame.
  - apply (same_storage b);try reflexivity;exact R.
  - keep_cursors K.
  - exact After.
  - reflexivity.
  - reflexivity.
  - exact (state_gate _ S).
  - reflexivity.
  - exact (state_policy _ S).
  - exact (state_target _ S).
  - exact (state_pending _ S).
  - reflexivity.
  - apply le_n.
Qed.

Definition persistence c t (ok : bool) d q s :=
  match classify c t with
  | Stale => (d,q,s) = (c,empty_effects,status_invalid)
  | kind =>
      if ok then
        s = status_ok /\
        match kind with
        | Exclusive => release_action c empty_effects d q
        | _ => ordinary_action c t empty_effects d q
        end
      else (d,q,s) = (set_c_state c phase_failed,empty_effects,status_failed)
  end.

Theorem HandlePersisted c t ok :
  startable c (OnPersisted (mk_persisted t ok)) ->
  handled c (OnPersisted (mk_persisted t ok)) (persistence c t ok).
Proof.
  intro Start. pose proof (stay _ _ Start) as Still.
  destruct Start as [S [Live _]].
  assert (Exclusive : classify c t = Exclusive -> closed_gate c).
  { intro Kind. apply current_exclusive in Kind as [_ Match].
    apply exclusive_guard in Match. exact (proj1 Match). }
  split.
  - exact (callback_safe c t ok empty_effects (state_completion _ S)
      (fun Kind _ => proj1 (ReleaseAndRun _ empty_effects S Live eq_refl (Exclusive Kind)))).
  - cbn [handle]. rewrite CallbackSource. unfold callback,finish_io,persistence.
    destruct (classify c t) eqn:Class;[auto| |];destruct ok;cbn [negb];
      try solve [split;[reflexivity|intro;discriminate]].
    + pose proof (proj2 (ReleaseAndRun _ empty_effects S Live eq_refl (Exclusive eq_refl))) as Post.
      destruct (src_core_release_barrier c empty_effects) as [d q]. split;[split;[reflexivity|tauto]|tauto].
    + pose proof (ordinary_ready _ _ empty_effects S Live Class) as Post.
      destruct (src_core_complete_appends _ _) as [d q]. split;[split;[reflexivity|tauto]|tauto].
Qed.

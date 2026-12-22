Require Export RetainedApplication.
Local Opaque ids Quorum tip.

Theorem ReborrowStable (s z : world) c d :
  registry s -> registry z -> growth s z ->
  pending_contract s c -> pending_contract z d ->
  outstanding c -> outstanding d ->
  c_applied d = c_applied c -> c_dispatched d = c_dispatched c ->
  src_core_pending_application d = src_core_pending_application c.
Proof.
  intros R Z G [_ [_ [_ [Old _]]]] [_ [_ [_ [New _]]]] A B App Disp.
  destruct (Old A) as [_ [xs [X E]]]. destruct (New B) as [_ [ys [Y F]]].
  rewrite Disp in Y.
  pose proof (proj2 (proj2 (CoveredPrefixes _ _ _ _ _ _ Z Y (old_cover _ _ _ _ R G X)
    (le_n _) (le_n _)))) as Data.
  rewrite E,F. unfold pending_span,interval. now rewrite App,Disp,Data.
Qed.

Definition application_call action :=
  match action with
  | run_core _ _ c e _ d q status =>
    let k := completed_at e status in
    let prior := src_core_pending_application c in let after := src_core_pending_application d in
    (out_apply q <> empty_application -> outstanding d /\ out_apply q = after) /\
    (outstanding c -> stopped d = false -> k = 0 ->
      c_applied d = c_applied c /\ c_dispatched d = c_dispatched c /\ after = prior) /\
    (k <> 0 -> outstanding c /\ src_application_last prior = k /\ c_applied d = k)
  | _ => True
  end.

Lemma completes_while_live choose c e old d q status :
  step choose c e old = (d,q,status) -> stopped c = true -> completed_at e status = 0.
Proof.
  intros Call Off. rewrite (proj2 (StepFailure choose _ _ _ Off)) in Call.
  injection Call as _ _ <-. destruct e;reflexivity.
Qed.

Lemma check_application (s z : world) n choose c e old d q status :
  registry s -> registry z -> growth s z -> pending_contract s c -> pending_contract z d ->
  call_verified (run_core n choose c e old d q status) ->
  application_call (run_core n choose c e old d q status).
Proof.
  intros R Z G Old New [_ [_ [Call [_ [Failed [Opt [Pos [xs [Log [Update Span]]]]]]]]]].
  cbn [application_call]. set (k := completed_at e status) in *.
  split.
  - intro Output. destruct Span as [[Empty _]|[_ [[Low High] [Budget [Room App]]]]];[contradiction|].
    assert (Busy : outstanding d).
    { split;[|lia]. destruct (stopped d) eqn:Off;[rewrite (Failed eq_refl) in Output;contradiction|reflexivity]. }
    split;[exact Busy|]. rewrite (pending_value _ _ Log Pos Room Busy);exact App.
  - split.
    + intros Busy Live NotDone. pose proof (proj2 Busy) as Pending.
      rewrite NotDone in Span,Update. cbn [truth negb Nat.eqb] in Span,Update.
      destruct (out_restore q);[destruct Update as [_ [Bad _]];contradiction|].
      destruct Span as [[_ Disp]|[Closed _]];[|contradiction].
      split;[exact Update|]. split;[exact Disp|].
      apply (ReborrowStable _ _ _ _ R Z G Old New Busy);[split;[auto|congruence]|auto|auto].
    + intro Done. assert (Live : stopped c = false).
      { destruct (stopped c) eqn:Off;[exfalso;apply Done;exact (completes_while_live _ _ _ _ _ _ _ Call Off)|auto]. }
      destruct (out_restore q);[exfalso;apply Done;exact (proj1 Update)|].
      rewrite (proj2 (truth_spec _) Done) in Update.
      destruct Update as [Last [Applied _]].
      split;[split;[exact Live|congruence]|]. split;[|exact Applied].
      rewrite (proj1 (proj2 (proj2 Old))),Live;exact Last.
Qed.

Theorem ApplicationLifetimes setup gid g actions cluster s events :
  simulates setup gid g actions cluster s events -> Forall application_call actions.
Proof.
  intro Sim. induction Sim as [Boot|actions before s events action next z trace Old IH Step Move Prefix Play].
  - constructor.
  - apply Forall_app;split;[exact IH|]. constructor;[|constructor].
    pose proof (step_proof _ _ _ _ _ _ _ _ _ _ _ Old Step Move Prefix Play) as Sim.
    pose proof (archive_ok _ (group_world _ _ _ (proj1 (now_related _ _ _ _ _ _ _ Old)))) as R.
    pose proof (archive_ok _ (group_world _ _ _ (verified_state _ _ _ _ _ Move))) as Z.
    pose proof (persists _ _ (changed _ _ _ (verified_change _ _ _ _ _ Move))) as G.
    pose proof (verified_action _ _ _ _ _ Move) as Valid.
    destruct Step as [n c v prior choose e old d q status N Site Law Room Origin Ready Allowed Call|
      | ];try exact I.
    pose proof (PendingView _ _ _ _ _ _ _ _ Old N) as Before.
    rewrite Site in Before.
    pose proof (PendingView _ _ _ _ _ _ _ _ Sim N) as After.
    cbn [new_site machines] in After. unfold update in After;rewrite Nat.eqb_refl in After.
    exact (check_application _ _ _ _ _ _ _ _ _ _ R Z G Before After Valid).
Qed.

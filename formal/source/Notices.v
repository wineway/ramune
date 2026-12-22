Require Export Counter.
Local Opaque ids Quorum.

(* Erase the private ledger from an observation. These labels come from
   the actual effects, executed events and recovery constructors alone. *)
Inductive notice :=
| span_out (span : application_t)
| executed_out (k : nat)
| restore_out (snap : snapshot_t)
| read_out (epoch : nat) (result : read_barrier_t) (applied : nat).

Definition level event :=
  match event with
  | span_out a => app_first a - 1 + length (app_batch a)
  | executed_out k => k
  | restore_out snap => snap_index snap
  | read_out _ _ k => k
  end.

Definition recovery_notice img :=
  match img with None => [] | Some snap => [restore_out snap] end.
Definition step_notices e d q status :=
  let k := completed_at e status in
  (if truth k then [executed_out k] else []) ++
  recovery_notice (out_restore q) ++
  (if truth (rd_round (out_readable q))
    then [read_out (term d) (out_readable q) (c_applied d)] else []) ++
  (if truth (app_first (out_apply q)) then [span_out (out_apply q)] else []).

Definition describes_notice (s : world) n xs event :=
  match event with
  | span_out a => 0 < app_first a /\ app_first a <= level event /\
      app_batch a = interval xs (app_first a - 1) (level event)
  | executed_out _ => True
  | restore_out snap =>
      term_of xs (snap_index snap) = snap_term snap /\
      latest (genesis_mask s) (firstn (snap_index snap) xs) = (snap_config snap,snap_config_index snap)
  | read_out epoch result k =>
      exists m voters, used s (campaign_id epoch n) (rd_round result) m /\
        rd_round result <> 0 /\ rd_index result = position (proof_decision m) /\
        evidence_read s m voters k
  end.
Definition observed_from (s : world) n xs event :=
  0 < level event /\ covered s xs (level event) /\ describes_notice s n xs event.

Lemma notice_later s z n xs event :
  coherent s -> future s z -> describes_notice s n xs event -> describes_notice z n xs event.
Proof.
  intros C F. destruct event as [a|k|snap|t r k];try exact (fun X => X).
  - unfold describes_notice. now rewrite (growth_genesis _ _ (persists _ _ F)).
  - intros [m [voters [At [Live [Key E]]]]]. exists m,voters.
    split;[exact (prior_call _ _ _ _ _ F At)|]. split;[exact Live|]. split;[exact Key|].
    exact (earlier_read _ _ _ _ _ (archive_ok _ C) (future_stage _ _ F) E).
Qed.

Lemma see_restore s pool goals c xs v snap :
  resident s pool goals c xs v -> c_base c = Some snap ->
  observed_from s (here c) xs (restore_out snap).
Proof.
  intros H Snap. destruct H as [c xs v [L P J E W A] _|c xs v [L P J E W A] _];
    change (c_base c = Some snap) in Snap.
  all: pose proof (site_base _ _ _ L) as Valid;rewrite Snap in Valid;
    pose proof (display_base _ _ (site_log _ _ _ L)) as Root;rewrite Snap in Root;
    pose proof (local_cut _ _ _ P) as Cover;rewrite start_index,Snap in Cover;
    split;[exact (proj1 (snapshot_position _ _ _ Valid))|];
    split;[exact Cover|];split;[exact (root_term _ _ _ Root)|];
    rewrite <-(site_origin _ _ _ L);exact (root_config _ _ _ Root).
Qed.

Lemma see_span (s : world) c d q xs :
  positions s d xs -> new_span c d q xs -> observed_from s (here d) xs (span_out (out_apply q)).
Proof.
  intros [_ App Com _ _] [_ [[Low High] [Budget [Room Span]]]].
  pose proof (covered_down _ _ _ _ Com High) as Cover.
  rewrite Span. unfold observed_from,describes_notice.
  cbn [level app_first app_batch].
  rewrite (interval_size _ _ _ (covered_size _ _ _ Cover)).
  replace (c_applied d + 1 - 1) with (c_applied d) by lia.
  replace (c_applied d + (c_dispatched d - c_applied d)) with (c_dispatched d) by lia.
  split;[lia|]. split;[exact Cover|]. split;[lia|]. split;[lia|reflexivity].
Qed.
Lemma see_read s d q xs :
  coherent s -> positions s d xs -> reported_read s d q -> truth (rd_round (out_readable q)) = true ->
  observed_from s (here d) xs (read_out (term d) (out_readable q) (c_applied d)).
Proof.
  intros C P [Blank|[m [voters [U [NZ [K E]]]]]] Active.
  - rewrite Blank in Active;discriminate.
  - pose proof (proj1 (proj2 (proj1 E))) as D.
    pose proof (proj1 (decision_bounds _ _ (all_direct _ (archive_ok _ C) _ D))) as Pos.
    change (inherited s (caller_of m) < position (proof_decision m)) in Pos.
    split.
    + change (0 < c_applied d). pose proof (proj2 (proj2 (proj2 E)));lia.
    + split;[exact (covered_down _ _ _ _ (site_committed _ _ _ P)
        (cursor_commit _ (site_application _ _ _ P)))|].
      exists m,voters;auto.
Qed.
Theorem StepNotices s pool goals c d xs v e q status :
  coherent s -> resident s pool goals d xs v -> reported_read s d q ->
  application_step c d (completed_at e status) q xs ->
  Forall (observed_from s (here d) xs) (step_notices e d q status).
Proof.
  intros C R Read [Updates Send].
  destruct (resident_media _ _ _ _ _ _ R) as [_ [_ [_ P]]].
  unfold step_notices. set (k := completed_at e status) in *.
  apply Forall_app. split.
  - destruct (truth k) eqn:Live;[|constructor]. constructor;[|constructor].
    apply truth_spec in Live. destruct (out_restore q).
    + exfalso;apply Live;exact (proj1 Updates).
    + destruct Updates as [_ [Through Before]].
      split;[change (0 < k);lia|]. split;[|exact I].
      exact (covered_down _ _ _ _ (site_committed _ _ _ P)
        (eq_ind _ (fun n => n <= c_commit d) (cursor_commit _ (site_application _ _ _ P)) k Through)).
  - apply Forall_app;split.
    + destruct (out_restore q) as [snap|];[|constructor].
      constructor;[exact (see_restore _ _ _ _ _ _ _ R (proj1 (proj2 (proj2 Updates))))|constructor].
    + apply Forall_app;split.
      * destruct (truth (rd_round (out_readable q))) eqn:Live;[|constructor].
        constructor;[exact (see_read _ _ _ _ C P Read Live)|constructor].
      * destruct (truth (app_first (out_apply q))) eqn:Live;[|constructor].
        constructor;[|constructor].
        destruct Send as [[Blank _]|[_ Details]];[rewrite Blank in Live;discriminate|].
        exact (see_span _ (set_c_dispatched c 0) _ _ _ P (conj eq_refl Details)).
Qed.

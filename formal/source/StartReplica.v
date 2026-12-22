Require Export Projection.
Local Opaque ids Quorum.

(* Fields of the persistent group format. Volatile limits such as pipeline
   depth may change between boots. *)
Record same_volume (o p : options_t) : Prop := {
  volume_node : opt_self p = opt_self o;
  volume_group : opt_group p = opt_group o;
  volume_initial : opt_initial p = opt_initial o;
  volume_size : opt_capacity p = opt_capacity o;
  volume_batch : opt_batch p = opt_batch o;
  volume_limit : opt_snapshot_limit p = opt_snapshot_limit o
}.

Lemma compatible_snapshot o p b t :
  same_volume o p -> base_ok b o t -> base_ok b p t.
Proof.
  intros [_ _ G _ _ Limit]. destruct b as [snap|];[|auto].
  intros [I Time Live Root Cfg Size]. constructor;try assumption.
  - unfold initial_config;now rewrite G.
  - now rewrite Limit.
Qed.
Lemma compatible_root o p b xs :
  same_volume o p -> rooted o b xs -> rooted p b xs.
Proof.
  intros [_ _ G _ _ _].
  unfold rooted,root_matches,origin_at,at_cut,initial_config. now rewrite G.
Qed.
Lemma open_again s o p r : same_volume o p -> installed s o r -> installed s p r.
Proof.
  intros V [View [[H B Root Cap Top] Cover]].
  unfold installed;cbn zeta. rewrite (volume_node _ _ V).
  split;[exact View|]. split;[|exact Cover].
  constructor;[exact H|exact (compatible_snapshot _ _ _ _ V B)|
    exact (compatible_root _ _ _ _ V Root)|rewrite (volume_size _ _ V);exact Cap|exact Top].
Qed.

Lemma prior_format (s : scene) o r :
  installed s o r -> hard_ok (recov_state r) /\
    base_ok (recov_base r) o (hard_term (recov_state r)).
Proof.
  intro I. rewrite (installed_state _ _ _ I). destruct I as [_ [[A B _ _ _] _]]. now split.
Qed.

Theorem BootReplica s pool goals o r :
  coherent s -> options_ok o -> opt_initial o = genesis_mask s ->
  installed s o r -> earlier_wins s (opt_self o) ->
  let c := src_core_core o r in let xs := local_disk s (opt_self o) in
  req_core_core o r /\ replica s pool goals c xs (opened r) /\
    c_opt c = o /\ c_resend c = false /\ c_applied c = cut (recov_base r).
Proof.
  intros C Opt G I Wins c xs. pose proof (archive_ok _ C) as R.
  destruct (MediaRestart _ _ _ R Opt G I) as [Def [Boot [D [Bounds [_ [Gate Cover]]]]]].
  fold c xs in Boot,D,Bounds,Gate,Cover.
  pose proof (restart_frame _ _ _ Boot) as Eq.
  assert (O : c_opt c = o) by (rewrite Eq;reflexivity).
  assert (Time : c_hard c = stable_hard s (opt_self o))
    by (rewrite Eq;exact (installed_state _ _ _ I)).
  assert (Full : c_durable c = c_last c) by (rewrite Eq;reflexivity).
  split;[exact Def|]. split;[|rewrite Eq;repeat split].
  constructor.
  - constructor.
    + exact (state_options _ Bounds).
    + now rewrite O.
    + exact D.
    + rewrite Eq;exact (proj1 (prior_format _ _ _ I)).
    + rewrite Eq;exact (proj2 (prior_format _ _ _ I)).
    + unfold term;rewrite Time. exact (disk_sourced _ _ R).
  - constructor;[exact (state_durable _ Bounds)|exact (state_cursors _ Bounds)|exact Cover|
      left;rewrite Eq;reflexivity|now apply ack_idle].
  - apply free_journal;try assumption.
    + now rewrite O.
    + unfold here;now rewrite O.
    + unfold here;now rewrite O,Time.
    + rewrite Eq;reflexivity.
    + rewrite Eq;apply channel_clean.
    + reflexivity.
    + exact (display_length _ _ D).
  - apply clear_gate;[exact Gate|rewrite Eq;reflexivity].
  - unfold here;now rewrite O.
  - constructor;[rewrite Eq;apply Nat.le_0_l|exact (state_window _ Bounds)|
      exact (state_votes _ Bounds)|intro;rewrite Eq;repeat split|rewrite Eq;discriminate|rewrite Eq;discriminate].
Qed.

Lemma blank_medium g o : installed (beginning g) o empty_recovery.
Proof.
  split;[reflexivity|]. split;[|now left].
  constructor.
  - change (hard_ok empty_hard_state). pose proof (proj2 machine_bounds).
    unfold hard_ok;cbn [empty_hard_state hard_vote hard_term];lia.
  - exact I.
  - apply base_zero.
  - apply Nat.le_0_l.
  - change (0 < log_limit). pose proof (proj2 machine_bounds);lia.
Qed.
Lemma no_previous g n : earlier_wins (beginning g) n.
Proof. intros a A;contradiction. Qed.

Theorem BootstrapReplica g o :
  quorum_ok (founding g) -> options_ok o -> opt_initial o = g ->
  let c := src_core_core o empty_recovery in
  req_core_core o empty_recovery /\ replica (beginning g) [] [] c [] (opened empty_recovery) /\
    c_opt c = o /\ c_resend c = false /\ c_applied c = 0.
Proof.
  intros Q O G. exact (BootReplica _ [] [] _ _ (initial_world _ Q) O G (blank_medium _ _) (no_previous _ _)).
Qed.

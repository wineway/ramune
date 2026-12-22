Require Export ConfigScan.
Require Import Masks Cpp Quorum Spec.
Local Opaque ids.

Definition change_stage c :=
  ChangePhase_Stage (ids (cfg_next (c_config c))) (c_config_index c) (c_commit c)
                   (ids (chg_target (c_change c))) (chg_through (c_change c)).

Lemma positive_test n : (0 <? n) = truth n.
Proof. apply eq_true_iff_eq. rewrite Nat.ltb_lt,truth_spec. lia. Qed.

Theorem MembershipSource c : quorum_ok (c_config c) -> word (chg_target (c_change c)) ->
  req_core_membership c /\ src_core_membership c = change_stage c /\
  (changing (src_core_membership c) = false <-> ChangePhase_Admit (change_stage c) = true).
Proof.
  intros [_ [_ N]] G. split;[exact I|].
  assert (Stage : src_core_membership c = change_stage c).
  { unfold src_core_membership,change_stage,ChangePhase_Stage.
    rewrite !mask_empty, !negb_involutive,positive_test by auto. reflexivity. }
  split; auto. rewrite Stage. unfold ChangePhase_Admit. cbn [existsb].
  rewrite orb_false_r, negb_true_iff. reflexivity.
Qed.

Lemma bit_word i : word (cpp_bit i).
Proof.
  destruct (BitSource i) as [A [B _]].
  destruct (le_dec 1 i) as [L|L], (le_dec i 64) as [U|U];
    try (rewrite B by (unfold node; lia); reflexivity).
  rewrite (proj2 (proj2 (A (conj L U)))). unfold word. apply N.pow_lt_mono_r;lia.
Qed.

Lemma id_bit m i : nonzero (N.land m (cpp_bit i)) = true <-> In i (ids m).
Proof.
  assert (W : word (N.land m (cpp_bit i))) by
    (eapply N.le_lt_trans;[apply N.land_le_r|apply bit_word]).
  rewrite nonzero_spec, <- (empty_ids _ W).
  rewrite ids_intersection. unfold intersection.
  pose proof (proj2 (proj2 (BitSource i))) as B. split.
  - intro Live. destruct (filter _ _) as [|x xs] eqn:E;[contradiction|].
    assert (Found : In x (filter (contains (ids (cpp_bit i))) (ids m))) by (rewrite E;now left).
    rewrite filter_In, contains_spec,B in Found. intuition congruence.
  - intros I Empty.
    assert (Found : In i (filter (contains (ids (cpp_bit i))) (ids m))).
    { rewrite filter_In,contains_spec,B. pose proof I. rewrite ids_spec in I. tauto. }
    rewrite Empty in Found. contradiction.
Qed.

Definition voter cfg i :=
  nonzero (N.land (cpp_all (cfg_voters cfg) (cfg_next cfg)) (cpp_bit i)).
Lemma voter_iff cfg i :
  voter cfg i = true <-> In i (ids (cfg_voters cfg)) \/ In i (ids (cfg_next cfg)).
Proof. unfold voter,cpp_all. now rewrite id_bit,union_ids. Qed.

Lemma writing_idle c : src_core_writing c = false <->
  open_gate c /\ c_last c <= c_durable c.
Proof.
  unfold src_core_writing,src_write_barrier_blocked,open_gate.
  now rewrite orb_false_iff,negb_false_iff,Nat.eqb_eq,Nat.ltb_ge.
Qed.

Theorem ReadySource c : retained c ->
  req_core_ready c /\
  (src_core_ready c = true <-> 0 < c_commit c /\ src_core_term_at c (c_commit c) = term c).
Proof.
  intro R. split;[intro;now apply term_defined|].
  unfold src_core_ready,term. rewrite andb_true_iff,truth_spec,Nat.eqb_eq. intuition lia.
Qed.

Definition may_run c :=
  c_state c <> phase_leader /\ c_state c <> phase_failed /\
  (member c = true \/
   (src_core_membership c = change_phase_final_pending /\
    voter (fst (prefix_config c (c_config_index c - 1))) (opt_self (c_opt c)) = true)).

Lemma final_predecessor c : cursors c -> c_config_index c <= c_last c ->
  src_core_membership c = change_phase_final_pending ->
  1 <= c_config_index c /\ src_core_start c <= c_config_index c - 1 <= c_last c.
Proof.
  intros [Start A B Busy] End. unfold src_core_membership.
  destruct (nonzero (chg_target _)), (truth (chg_through (c_change c))), (nonzero (cfg_next (c_config c))),
    (Nat.ltb_spec0 (c_commit c) (c_config_index c)); intro S; try discriminate;lia.
Qed.

(* A removed author may campaign with a still uncommitted final entry.
   The candidate's own vote still uses the active voter sets. *)
Theorem CampaignAccess c : retained c -> cache_ok c -> cursors c ->
  c_config_index c <= c_last c ->
  req_core_can_campaign c /\ (src_core_can_campaign c = true <-> may_run c).
Proof.
  intros Log Cache Pos End.
  unfold req_core_can_campaign,src_core_can_campaign,may_run.
  fold (member c).
  destruct ((c_state c =? phase_leader) || (c_state c =? phase_failed)) eqn:E.
  - rewrite orb_true_iff,!Nat.eqb_eq in E. split;[exact I|intuition congruence].
  - rewrite orb_false_iff,!Nat.eqb_neq in E.
    destruct (member c);[split;[exact I|tauto]|].
    destruct (Nat.eqb_spec (src_core_membership c) change_phase_final_pending) as [Stage|Other].
    + destruct (final_predecessor _ Pos End Stage) as [Index Bound].
      destruct (ConfigurationAt _ _ 0 Log Cache Bound) as [Def Eq].
      cbn [negb]. rewrite Eq. unfold config_result.
      split;[split;[exact I|now split]|].
      cbn beta iota zeta. unfold voter,nonzero. intuition congruence.
    + split;[split;exact I|intuition congruence].
Qed.
Record permitted c : Prop := {
  run_eligible : may_run c;
  run_quiet : open_gate c;
  run_durable : c_durable c = c_last c;
  run_room : fits c 1;
  run_term : term c + 1 < log_limit
}.

Record election_bounds c : Prop := {
  elect_log : retained c;
  elect_cache : cache_ok c;
  elect_cursors : cursors c;
  elect_config : c_config_index c <= c_last c;
  elect_durable : c_durable c <= c_last c
}.

Lemma election_representation c h : representation c h -> election_bounds c.
Proof.
  intro R. constructor.
  - exact (local_ring _ _ R).
  - exact (local_cache _ _ R).
  - exact (local_cursors _ _ R).
  - exact (representation_index _ _ R).
  - exact (proj2 (local_durable _ _ R)).
Qed.

Theorem CampaignStatus c : election_bounds c ->
  req_core_campaign_status c /\ (src_core_campaign_status c = status_ok <-> permitted c).
Proof.
  intros [R Cache Pos Origin Last].
  destruct (CampaignAccess _ R Cache Pos Origin) as [Def Eligible].
  pose proof (live_range _ R). pose proof (retained_size _ R). rewrite (capacity_agrees _ R) in *.
  pose proof (proj2 machine_bounds).
  split.
  - unfold req_core_campaign_status. split;auto.
    destruct (negb _);[exact I|]. split; [exact I|].
    split;[intro;split;[apply start_defined|auto]|lia].
  - unfold src_core_campaign_status. destruct (src_core_can_campaign c) eqn:Access.
    + cbn [negb].
      assert (Case : forall b : bool, (if b then status_busy else status_ok) = status_ok <->
                         b = false) by (destruct b;intuition discriminate).
      rewrite Case.
      rewrite !orb_false_iff,writing_idle,Nat.eqb_neq,!Nat.leb_gt.
      unfold term in *. split.
      * intros [[[[Open Bound] Size] Index] Term].
        constructor; [apply Eligible;reflexivity|exact Open|lia|unfold fits;lia|unfold term;lia].
      * intros [_ Open Drained [Top Space] T]. unfold term in T. repeat apply conj;[exact Open|lia|lia|lia|lia].
    + split;[discriminate|intro P;pose proof (proj2 Eligible (run_eligible _ P));discriminate].
Qed.

Definition launch c :=
  drain (reset c phase_candidate) (mk_hard_state (term c + 1) (opt_self (c_opt c))).
Definition tick_reset o := set_out_reset_timeout o true.

Theorem CampaignSource c o : election_bounds c ->
  let s := src_core_campaign_status c in
  req_core_handle_campaign c tt o /\
  src_core_handle_campaign c tt o =
    if s =? status_ok then (launch c,tick_reset o,status_ok) else (c,o,s).
Proof.
  intro Bounds. destruct (CampaignStatus _ Bounds) as [Def Criteria].
  unfold req_core_handle_campaign,src_core_handle_campaign. cbn zeta.
  destruct (Nat.eqb_spec (src_core_campaign_status c) status_ok) as [Ok|Denied].
  - apply Criteria in Ok as [_ Gate Durable Space Term].
    split;[|reflexivity]. split;auto. cbn [negb].
    split;[reflexivity|]. split.
    + change (term c + 1 <= max_serial). pose proof (proj2 machine_bounds). lia.
    + exact (proj1 (DrainSource (c_barrier c) (or_introl Gate))).
  - split;[split;[exact Def|exact I]|reflexivity].
Qed.

Theorem SelfVotePending choose c o :
  election_bounds c -> permitted c ->
  let e := OnCampaign in let d := launch c in
  step_ok choose c e o /\ step choose c e o =
    (submit_write d (hard_write d),set_out_io (tick_reset empty_effects) (hard_write d),status_ok) /\
  c_votes d = 0%N /\ c_state d = phase_candidate /\
  io_state (hard_write d) = mk_hard_state (term c+1) (opt_self (c_opt c)) /\
  out_sends (set_out_io (tick_reset empty_effects) (hard_write d)) = [].
Proof.
  intros Bounds Can e d.
  destruct (CampaignSource c empty_effects Bounds) as [Def Handler].
  pose proof (proj2 (proj2 (CampaignStatus _ Bounds)) Can) as Status.
  rewrite Status,Nat.eqb_refl in Handler.
  destruct Can as [[_ [Live _]] Gate Drained _ _].
  assert (Ok : stopped c = false) by (now apply Nat.eqb_neq).
  assert (Pass : excluded c e = false)
    by (unfold excluded,src_write_barrier_blocked; rewrite Gate;reflexivity).
  destruct (AdvanceDraining choose d (tick_reset empty_effects) eq_refl) as [Safe Result].
  destruct (RunStep choose c e o d (tick_reset empty_effects) status_ok Ok Pass Def Handler
    (fun _ => Safe)) as [Check Executed].
  assert (Quiet : c_last d = c_durable d) by exact (eq_sym Drained).
  rewrite Executed. unfold finish. change (stopped d) with false. rewrite Result,Quiet,Nat.eqb_refl.
  split;[exact Check|]. repeat split;reflexivity.
Qed.

Require Export SubmitStep.
Require Import Masks Cpp.
Local Opaque ids Quorum cpp_bit.

Lemma election_limits s pool goals c xs v : replica s pool goals c xs v -> election_bounds c.
Proof.
  intros [L P _ _ _ _]. constructor.
  - exact (local_retained _ _ _ L).
  - exact (display_cache _ _ (site_log _ _ _ L)).
  - exact (site_application _ _ _ P).
  - exact (local_index _ _ _ L).
  - exact (proj2 (site_durable _ _ _ P)).
Qed.

Lemma start_draining s pool goals c xs v d :
  replica s pool goals c xs v -> (open_gate c \/ draining c) -> draining d ->
  c_opt d = c_opt c -> c_base d = c_base c -> c_last d = c_last c ->
  c_durable d = c_durable c -> c_log d = c_log c -> projected d = projected c ->
  c_serial c <= c_serial d -> c_applied d = c_applied c -> c_dispatched d = c_dispatched c ->
  c_commit d = c_commit c -> (c_learned d = c_learned c \/ c_learned d = c_commit c) ->
  fixed_extends (c_hard c) (c_hard d) -> hard_ok (c_hard d) -> reply_on_disk s d xs ->
  authority s pool goals d xs -> replica s pool goals d xs v.
Proof.
  intros [L P J E H A] Mode G O B Last D Log Cfg Seq App Busy Com Learned Term Valid Reply Office.
  constructor.
  - exact (raised_log _ _ _ _ L O B Last Log Cfg Valid (proj1 Term)).
  - apply (positions_frame _ _ _ _ P);try assumption;now rewrite !start_index,B.
  - exact (JournalDrain _ _ _ _ _ J Mode G O B Last D Log Seq Term).
  - now apply draining_gate.
  - unfold here;rewrite O;exact H.
  - exact Office.
Qed.

Lemma launch_candidate (s : world) pool goals c xs v :
  replica s pool goals c xs v -> permitted c ->
  standing s (launch c) xs.
Proof.
  intros [L P J E H A] [_ Gate Full Space Bound].
  assert (Past : hard_term (stable_hard s (here c)) < term c + 1).
  { rewrite (device_stable _ _ _ _ J Gate);unfold term;lia. }
  constructor.
  - change (0 < term c + 1);lia.
  - reflexivity.
  - exact Full.
  - exact Space.
  - intro Won;specialize (H (key_here (launch c)) Won eq_refl).
    change (term c + 1 <= hard_term (stable_hard s (here c))) in H. lia.
  - change (sourced s (term c + 1 - 1) xs).
    replace (term c + 1 - 1) with (term c) by lia. exact (site_source _ _ _ L).
  - exact (fun _ => Past).
  - intros [O|[O _]];discriminate.
  - intro n. change (c_votes (launch c)) with 0%N. rewrite zero_ids;contradiction.
  - exact (escrow_blank _ _ _ E Gate).
Qed.

Lemma launch_replica s pool goals c xs v :
  replica s pool goals c xs v -> permitted c ->
  replica s pool goals (launch c) xs v.
Proof.
  intros R Allow.
  pose proof (run_quiet _ Allow) as Open.
  apply (start_draining _ _ _ _ _ _ _ R (or_introl Open));try reflexivity.
  - now right.
  - change (fixed_extends (c_hard c) (mk_hard_state (term c+1) (here c))).
    unfold fixed_extends,term;cbn [hard_term];split;[lia|lia].
  - change (term c + 1 < log_limit /\ here c <= 64 /\ (term c + 1 = 0 -> here c = 0)).
    split;[exact (run_term _ Allow)|]. split;[exact (proj2 (identity_ok _ (extra_owner _ _ _ _ _ _ R)))|lia].
  - left;exact (escrow_blank _ _ _ (replica_escrow _ _ _ _ _ _ R) Open).
  - apply running_authority;[reflexivity|exact (phase_window _ _ _ _ _ (replica_office _ _ _ _ _ _ R))|
      reflexivity|repeat split|exact (launch_candidate _ _ _ _ _ _ R Allow)].
Qed.

Theorem CampaignReplica s pool goals c xs v d q status :
  coherent s -> replica s pool goals c xs v -> campaign_action c d q status ->
  handler_post s pool goals c v 0 d q.
Proof.
  intros C R E. unfold campaign_action in E.
  destruct (Nat.eqb_spec (src_core_campaign_status c) status_ok) as [Ok|Other].
  2: { injection E as -> -> ->. exact (no_action _ _ _ _ _ _ C R). }
  injection E as -> -> ->. apply (plain_handler _ _ _ _ _ _ _ xs);
    try reflexivity;[repeat split|exact C| |constructor].
  exact (launch_replica _ _ _ _ _ _ R (proj1 (proj2 (CampaignStatus _ (election_limits _ _ _ _ _ _ R))) Ok)).
Qed.

Lemma pre_replica s pool goals c xs v :
  replica s pool goals c xs v -> open_gate c ->
  replica s pool goals (begin_probe c) xs v.
Proof.
  intros R O. apply (same_replica _ _ _ _ _ _ _ _ _ R);try reflexivity.
  - constructor;try reflexivity.
    + apply Nat.le_succ_diag_r.
    + intro G;exfalso;exact (no_barrier c (or_introl O) G).
    + auto.
  - now right.
  - apply follower_authority;[right;reflexivity|exact (phase_window _ _ _ _ _ (replica_office _ _ _ _ _ _ R))|
      apply bit_word|repeat split].
Qed.
Theorem PreElectionReplica s pool goals c xs v d q status :
  coherent s -> replica s pool goals c xs v -> open_gate c -> pre_action c d q status ->
  handler_post s pool goals c v 0 d q.
Proof.
  intros C R Open E. unfold pre_action in E.
  destruct (Nat.eqb _ _) in E;[|injection E as -> -> ->;exact (no_action _ _ _ _ _ _ C R)].
  pose proof (pre_replica _ _ _ _ _ _ R Open) as B.
  apply (handler_shift s pool goals c (begin_probe c) _ _ _ _ ltac:(repeat split)).
  destruct (won (begin_probe c)).
  - exact (CampaignReplica _ _ _ _ _ _ _ _ _ C B E).
  - injection E as -> -> ->. apply (keep_handler _ _ _ _ _ _ _ C B);try reflexivity.
    apply (election_messages _ _ _ _ (site_log _ _ _ (replica_log _ _ _ _ _ _ B)));
      [contradiction|constructor].
Qed.

Lemma pre_count_replica s pool goals c xs v i :
  replica s pool goals c xs v -> c_state c = phase_pre_candidate ->
  replica s pool goals (add_vote c i) xs v.
Proof.
  intros R Role. pose proof (replica_office _ _ _ _ _ _ R) as A.
  apply (same_replica _ _ _ _ _ _ _ _ _ R);try reflexivity;[constructor;auto|now left|].
  apply follower_authority;[now right|exact (phase_window _ _ _ _ _ A)|
    exact (union_word _ _ (phase_mask _ _ _ _ _ A) (bit_word _))|].
  exact (phase_idle _ _ _ _ _ A ltac:(rewrite Role;discriminate)).
Qed.

Theorem PreVoteReplica s pool goals c xs v m d q status :
  coherent s -> replica s pool goals c xs v -> c_state c = phase_pre_candidate ->
  pre_counted c m d q status -> handler_post s pool goals c v 0 d q.
Proof.
  intros C R Role E.
  pose proof (pre_count_replica _ _ _ _ _ _ (msg_from m) R Role) as B.
  unfold pre_counted in E. cbn zeta in E.
  destruct (campaign_trigger c m).
  - apply (handler_shift s pool goals c (add_vote c (msg_from m)) _ _ _ _ ltac:(repeat split)).
    exact (CampaignReplica _ _ _ _ _ _ _ _ _ C B E).
  - injection E as -> -> ->. destruct (current_probe c m).
    + apply (handler_shift s pool goals c (add_vote c (msg_from m)) _ _ _ _ ltac:(repeat split)).
      exact (no_action _ _ _ _ _ _ C B).
    + exact (no_action _ _ _ _ _ _ C R).
Qed.

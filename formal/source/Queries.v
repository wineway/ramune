Require Export BorrowSafety.
Require Import Cpp.
Local Opaque ids Quorum tip cpp_bit.

Definition phase_as_role p :=
  if p <=? phase_pre_candidate then role_follower else p-1.
Definition reported_status c :=
  mk_progress (phase_as_role (c_state c)) (c_leader c) (term c)
    (c_last c) (c_durable c) (c_commit c) (c_applied c) (src_core_start c)
    (c_config c) (c_config_index c) (negb (gate_state (c_barrier c) =? gate_phase_open)).

Theorem InspectSource c :
  c_state c <= phase_failed ->
  req_core_inspect c /\ src_core_inspect c = reported_status c.
Proof.
  intro Range.
  assert (Role : req_core_public_role c /\ src_core_public_role c = phase_as_role (c_state c)).
  { unfold req_core_public_role,src_core_public_role,phase_as_role.
    destruct (c_state c) as [|[|[|[|[|p]]]]];try (now split).
    change (S (S (S (S (S p)))) <= 4) in Range;lia. }
  split;[split;[exact (proj1 Role)|split;[apply start_defined|exact I]]|].
  unfold src_core_inspect;rewrite (proj2 Role). reflexivity.
Qed.

Theorem MatchIndexSource c i :
  rep_ok (c_replication c) -> req_core_match_index c i /\
  src_core_match_index c i =
    if i =? here c then c_durable c
    else if (1 <=? i) && (i <=? 64) && (c_state c =? phase_leader)
         then matched (c_replication c) i else 0.
Proof.
  intro Rep. unfold src_core_match_index,req_core_match_index,here.
  destruct (Nat.eqb _ _);[now split|].
  assert (B : nonzero (cpp_bit i) = (1 <=? i) && (i <=? 64)).
  { apply eq_true_iff_eq. rewrite bit_live,andb_true_iff,!Nat.leb_le;reflexivity. }
  rewrite B. destruct (andb (andb _ _) _) eqn:Member;[|now split].
  split;[|reflexivity]. rewrite !andb_true_iff,!Nat.leb_le in Member.
  unfold req_replication_window_match. rewrite (peer_extent _ Rep). lia.
Qed.

Definition idle_state c :=
  open_gate c /\ c_durable c = c_last c /\ c_dispatched c = 0 /\ c_applied c = c_commit c.

Theorem IdleSource c :
  c_durable c <= c_last c ->
  req_core_idle c /\ req_core_writing c /\ (src_core_idle c = true <-> idle_state c).
Proof.
  intro D. split;[exact I|]. split;[exact I|].
  unfold src_core_idle,idle_state. rewrite !andb_true_iff,!negb_true_iff,writing_idle,truth_false,Nat.eqb_eq.
  intuition lia.
Qed.

Definition query_contract s c :=
  (req_core_inspect c /\ src_core_inspect c = reported_status c) /\
  (req_core_last_position c /\ src_core_last_position c =
    mk_log_position (mk_term_id (src_core_term_at c (c_last c))) (mk_log_index (c_last c))) /\
  (req_core_base c /\ src_core_base c = c_base c) /\
  (req_core_limits c /\ src_core_limits c = c_opt c) /\
  (req_core_read_round c /\ src_core_read_round c = pending_round (c_read c)) /\
  (req_core_pre_electing c /\ (src_core_pre_electing c = true <-> c_pre_round c <> 0)) /\
  (req_core_pending_change c /\ src_core_pending_change c = chg_target (c_change c)) /\
  (req_core_can_campaign c /\ (src_core_can_campaign c = true <-> may_run c)) /\
  (req_core_idle c /\ req_core_writing c /\ (src_core_idle c = true <-> idle_state c)) /\
  (forall i, req_core_match_index c i /\
     (node i -> c_state c = phase_leader -> src_core_match_index c i = frontier_at c i)) /\
  (forall i, req_core_term_at c i /\ (forall count, req_core_view c i count) /\
    (src_core_start c <= i <= c_last c -> forall origin, req_core_config_at c i origin /\
      src_core_config_at c i origin = config_result c i)) /\
  pending_contract s c.

Lemma resident_phases s pool goals c xs v :
  resident s pool goals c xs v -> c_state c <= phase_failed /\ rep_ok (c_replication c).
Proof.
  intros R. destruct R as [c xs v R Live|c xs v R Live].
  all: pose proof (replica_office _ _ _ _ _ _ R) as A.
  all: split;[|exact (phase_window _ _ _ _ _ A)].
  - exact (Nat.le_trans _ _ _ (phase_valid _ _ _ _ _ A) (Nat.le_succ_diag_r _)).
  - apply le_n.
Qed.

Theorem QuerySafety setup gid g actions cluster s events n :
  simulates setup gid g actions cluster s events -> node n ->
  query_contract s (engine (machines cluster n)).
Proof.
  intros Sim N. pose proof (proj1 (now_related _ _ _ _ _ _ _ Sim)) as Group.
  destruct (present_core _ _ _ _ _ (group_sites _ _ _ Group n N)) as [goals [xs State]].
  pose proof (resident_log _ _ _ _ _ _ State) as L.
  pose proof (local_retained _ _ _ L) as Log. pose proof (display_cache _ _ (site_log _ _ _ L)) as Cache.
  pose proof (proj2 (proj2 (proj2 (resident_media _ _ _ _ _ _ State)))) as P.
  destruct (resident_phases _ _ _ _ _ _ State) as [Phase Window].
  split;[exact (InspectSource _ Phase)|].
  split;[split;[apply term_defined;exact Log|reflexivity]|].
  split;[now split|]. split;[now split|]. split;[now split|].
  split;[split;[exact I|apply truth_spec]|]. split;[now split|].
  split;[exact (CampaignAccess _ Log Cache (site_application _ _ _ P) (local_index _ _ _ L))|].
  split;[exact (IdleSource _ (proj2 (site_durable _ _ _ P)))|].
  split.
  - intro i. destruct (MatchIndexSource _ i Window) as [Def Eq].
    split;[exact Def|]. intros [Lo Hi] Role.
    rewrite Eq,Role,(proj2 (Nat.leb_le _ _) Lo),(proj2 (Nat.leb_le _ _) Hi). reflexivity.
  - split;[|exact (PendingView _ _ _ _ _ _ _ _ Sim N)].
    intros i. split;[apply term_defined;exact Log|]. split;[intro;apply view_defined;exact Log|].
    intros Range origin. exact (ConfigurationAt _ _ origin Log Cache Range).
Qed.

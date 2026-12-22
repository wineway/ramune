Require Export BroadcastStep.
Local Opaque ids Quorum.

Lemma fresh_leader c pool :
  rep_ok (c_replication c) -> quorum_ok (c_config c) -> retained c ->
  rep_ok (c_replication (lead c)) /\ pipeline (lead c) /\ traffic (lead c) pool.
Proof.
  intros W Q L.
  destruct (BeginTermSource (c_replication c) (elect_mask c) (c_last c) W
    (minus_word _ _ (voters_word _ Q)) (Nat.lt_le_incl _ _ (top_range _ L))) as [_ [V Init]].
  assert (Empty : forall i, node i -> inflight_count (c_replication (lead c)) i = 0).
  { intros i I. change (inflight_count (election_window c) i = 0).
    unfold inflight_count,election_window. rewrite (Init i I);destruct (in_dec _ _ _);reflexivity. }
  split;[exact V|]. split.
  - intros i I. apply empty_order;[|now apply Empty].
    change (matched (election_window c) i < cursor (election_window c) i <= c_last c+1).
    unfold matched,cursor,election_window. rewrite (Init i I).
    destruct (in_dec _ _ _);cbn [peer_match peer_next empty_peer_state];lia.
  - constructor.
    + intros i j I K;rewrite (Empty _ I) in K;lia.
    + intros i I;left. change (matched (election_window c) i = 0).
      unfold matched,election_window;rewrite (Init _ I);destruct (in_dec _ _ _);reflexivity.
Qed.

Lemma first_office s pool goals c xs v when :
  coherent s -> replica s pool goals c xs v -> c_state c = phase_candidate ->
  let a := key_here c in let z := carry s (election s a xs (ids (c_votes c)) when) in
  leader_history z a xs -> authority z pool goals (lead c) xs.
Proof.
  intros C R Candidate a z Winner.
  pose proof (ReplicaBounds _ _ _ _ _ _ C R) as B.
  destruct (candidate_authority _ _ _ _ _ (replica_office _ _ _ _ _ _ R) Candidate)
    as [K Idle].
  pose proof (wants_fresh _ _ _ K) as New.
  destruct (fresh_leader _ pool (state_window _ B) (state_quorum _ B) (state_log _ B)) as [W [Order Live]].
  destruct (inactive_empty _ Idle) as [Policy [Goal Read]].
  destruct Idle as [Empty [None _]].
  apply leader_authority;[reflexivity|exact W|exact (state_votes _ B)|].
  constructor;[exact Winner| | |exact Order|exact Live|exact Policy|exact Goal| | |exact Read|].
  - intros d D Owner;exfalso. apply New. change (custodian d = key_here c) in Owner. rewrite <-Owner.
    exact (decision_owner _ _ (all_direct _ (archive_ok _ C) _ D)).
  - intro After. change (inherited (election s a xs (ids (c_votes c)) when) a < c_commit c) in After.
    unfold inherited,election,pause in After;cbn [catalog winners] in After.
    rewrite key_now in After. cbn [win_tail] in After.
    pose proof (local_length _ _ _ (replica_log _ _ _ _ _ _ R)).
    pose proof (cursor_tip _ (state_cursors _ B));lia.
  - change (goal_kept c goals). unfold goal_kept;rewrite None;contradiction.
  - exact (no_old_tags s _ (c_serial c) C New).
  - change (read_backed z c);unfold read_backed;rewrite Empty;contradiction.
Qed.

Theorem BecomeLeader s pool goals c xs v :
  coherent s -> replica s pool goals c xs v -> open_gate c ->
  c_state c = phase_candidate -> decided c = true ->
  exists z, coherent z /\ changes_at (here c) s z /\ movement_record s z None /\
    replica z pool goals (lead c) xs v.
Proof.
  intros C R O Role Enough. pose proof (archive_ok _ C) as Reg.
  pose proof (replica_office _ _ _ _ _ _ R) as A.
  pose proof (phase_campaign _ _ _ _ _ A Role) as K.
  pose proof (replica_log _ _ _ _ _ _ R) as L.
  assert (Support : Quorum (family (fst (latest (genesis_mask s) xs))) (ids (c_votes c)) = true).
  { rewrite <-(site_origin _ _ _ L),<-(displayed _ _ (site_log _ _ _ L));exact Enough. }
  destruct (ElectionArrival s (key_here c) xs _ Reg (local_member _ _ _ L) (wants_period _ _ _ K)
    (wants_fresh _ _ _ K) (wants_log _ _ _ K) Support (wants_votes _ _ _ K))
    as [when [Z [By [Win [Points [Dec Won]]]]]].
  destruct (carried _ _ _ C Z By) as [Valid Change]. pose proof (progress _ _ _ By) as P.
  pose proof (extended _ _ P) as G.
  set (z := carry s (election s (key_here c) xs (ids (c_votes c)) when)) in *.
  exists z. split;[exact Valid|]. split;[exact Change|]. split.
  { split;[exact Dec|]. split;[reflexivity|apply inherited_data]. }
  constructor.
  - apply (later_log _ _ _ _ G). apply (log_frame _ _ _ _ L);reflexivity.
  - apply (later_positions _ _ _ _ Reg G).
    apply (positions_frame _ _ _ _ (replica_positions _ _ _ _ _ _ R));try reflexivity;now left.
  - apply (JournalFrame s z);[exact Reg|exact P|apply Points|].
    apply (JournalLocal _ c);[|exact (replica_journal _ _ _ _ _ _ R)].
    constructor;try reflexivity.
    + intros;apply tie_equal;reflexivity.
    + intro Closed;exfalso;exact (no_barrier _ (or_introl O) Closed).
  - apply clear_gate;[exact O|exact (escrow_blank _ _ _ (replica_escrow _ _ _ _ _ _ R) O)].
  - intros a E Who. change (period a <= hard_term (stable_hard z (here c))).
    unfold stable_hard. unfold z;cbn [carry stage];rewrite Points.
    destruct (Won _ E) as [->|Past].
    + fold (stable_hard s (here c)). rewrite (device_stable _ _ _ _ (replica_journal _ _ _ _ _ _ R) O);apply le_n.
    + exact (replica_history _ _ _ _ _ _ R _ Past Who).
  - exact (first_office _ _ _ _ _ _ when C R Role Win).
Qed.

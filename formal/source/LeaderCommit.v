Require Export Passive.
Local Opaque ids Quorum.

Definition decision_for (s : world) c k := present_vote s (key_here c) k (acknowledgers c k).
Definition after_decision s c k := carry s (decide s (decision_for s c k)).

Lemma decided_positions s pool goals c xs v k :
  coherent s -> replica s pool goals c xs v -> c_state c = phase_leader ->
  direct c k -> changes_at (here c) s (after_decision s c k) ->
  positions (after_decision s c k) (set_c_commit c k) xs.
Proof.
  intros C [L P J E H A] Role D By.
  destruct (later_positions _ _ _ _ (archive_ok _ C) (persists _ _ (changed _ _ _ By)) P)
    as [Dur App _ Learn Tags].
  pose proof (decision_in_log _ _ D) as Bound.
  constructor;[exact Dur| | |exact Learn|exact Tags].
  - apply (monotone_cursors _ _ App);try reflexivity;
      [exact (Nat.lt_le_incl _ _ (decision_advances _ _ D))|exact Bound].
  - right;exists (decision_for s c k).
    split;[now left|]. split;[apply le_n|].
    change (shares_to xs (tapes s (key_here c)) k).
    rewrite (proj2 (leads_log _ _ _ _ _ (phase_serving _ _ _ _ _ A Role))).
    apply equal_share;rewrite (local_length _ _ _ L);exact Bound.
Qed.

Lemma decided_leader s pool goals c xs k :
  coherent s -> serving s pool goals c xs -> c_commit c < k ->
  changes_at (here c) s (after_decision s c k) ->
  cutoff (after_decision s c k) (key_here c) k ->
  serving (after_decision s c k) pool goals (set_c_commit c k) xs.
Proof.
  intros C [Log _ _ Order Mail Policy Target Goals Tags Mask Read] K By Cut.
  constructor;[exact Log|exact Cut| |exact Order| | |exact Target|exact Goals|exact Tags|exact Mask|].
  - intro. exists (decision_for s c k);split;[now left|now split].
  - apply (traffic_frame _ _ _ _ Mail (incl_refl _));reflexivity.
  - unfold target_ok in *;cbn [c_change c_config c_config_index c_commit set_c_commit].
    intro Active. destruct (Policy Active) as [Empty [Index Next]]. split;[exact Empty|split;[lia|exact Next]].
  - apply (read_frame _ _ _ (earlier_read_backed _ _ _ C (changed _ _ _ By) Read));
      try reflexivity;[exact (Nat.lt_le_incl _ _ K)|now left].
Qed.

Theorem DecisionReplica s pool goals c xs v k :
  coherent s -> authentic s pool -> replica s pool goals c xs v ->
  open_gate c -> c_state c = phase_leader -> direct c k ->
  let z := after_decision s c k in
  coherent z /\ changes_at (here c) s z /\
  decisions z = decision_for s c k :: decisions s /\
  replica z pool goals (set_c_commit c k) xs v.
Proof.
  intros C Valid R Open Role D z.
  pose proof (replica_sender _ _ _ _ _ _ R Role) as Sender.
  pose proof (replica_office _ _ _ _ _ _ R) as A.
  pose proof (phase_serving _ _ _ _ _ A Role) as Leader.
  pose proof (replica_journal _ _ _ _ _ _ R) as J.
  destruct (CommitByReplies _ _ _ _ _ _ C Valid (leads_packets _ _ _ _ _ Leader)
    J Open Sender (leads_log _ _ _ _ _ Leader) (leads_cut _ _ _ _ _ Leader) D)
    as [Reg [By [Cut InLog]]].
  destruct (carried _ _ _ C Reg By) as [Next Change].
  split;[exact Next|]. split;[exact Change|]. split;[reflexivity|].
  constructor.
  - apply (log_frame _ c);try reflexivity.
    exact (later_log _ _ _ _ (persists _ _ (changed _ _ _ Change)) (replica_log _ _ _ _ _ _ R)).
  - exact (decided_positions _ _ _ _ _ _ _ C R Role D Change).
  - apply (JournalLocal _ c);[frame_journal|].
    apply (JournalFrame _ _ _ _ _ (archive_ok _ C) (progress _ _ _ By));[apply pause_now|exact J].
  - apply clear_gate;[exact Open|exact (escrow_blank _ _ _ (replica_escrow _ _ _ _ _ _ R) Open)].
  - intros a W N. change (period a <= hard_term (stable_hard (decide s (decision_for s c k)) (here c))).
    unfold stable_hard,decide;rewrite pause_now. exact (replica_history _ _ _ _ _ _ R a W N).
  - apply leader_authority;[exact Role|exact (phase_window _ _ _ _ _ A)|exact (phase_mask _ _ _ _ _ A)|].
    exact (decided_leader _ _ _ _ _ _ C Leader (decision_advances _ _ D) Change Cut).
Qed.

Theorem CommitReplica s pool goals c xs v choose a growth :
  coherent s -> authentic s pool -> replica s pool goals c xs v ->
  open_gate c -> c_state c = phase_leader -> elects_commit choose c a growth ->
  exists z, coherent z /\ changes_at (here c) s z /\ movement_record s z (source_decision choose c) /\
    replica z pool goals a xs v /\ c_state a = phase_leader /\ open_gate a /\
    forall o, prior_schedule c o a o.
Proof.
  intros C Sent R O Role [Action [_ IfAdvanced]].
  rewrite (leader_deciding choose c O Role). unfold commit_motion,at_commit in Action.
  destruct (decides choose c) eqn:E;inversion Action;subst a growth.
  - pose proof (IfAdvanced eq_refl) as D.
    destruct (DecisionReplica _ _ _ _ _ _ _ C Sent R O Role D) as [Z [By [Step New]]].
    exists (after_decision s c (candidate choose c)).
    split;[exact Z|]. split;[exact By|]. split.
    + split;[|split;[reflexivity|intros a i e H;exact H]]. exists (decision_for s c (candidate choose c)).
      split;[exact Step|]. split;[|apply Nat.lt_succ_diag_r].
      pose proof (replica_log _ _ _ _ _ _ R) as L.
      pose proof (phase_serving _ _ _ _ _ (replica_office _ _ _ _ _ _ R) Role) as Lead.
      unfold verdict_id,decision_for,present_vote.
      cbn [custodian position ceiling_at signers]. unfold tip.
      rewrite (proj2 (leads_log _ _ _ _ _ Lead)),(local_length _ _ _ L). reflexivity.
    + split;[exact New|]. split;[exact Role|]. split;[exact O|].
      intro;constructor;try reflexivity;constructor;try reflexivity.
      exact (Nat.lt_le_incl _ _ (decision_advances _ _ D)).
  - exists s. split;[exact C|]. split;[apply change_self|]. split;[apply stationary_records|].
    split;[exact R|]. split;[exact Role|]. split;[exact O|]. intro;apply prior_identity.
Qed.

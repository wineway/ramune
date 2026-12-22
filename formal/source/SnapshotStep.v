Require Export Truncation.
Local Opaque ids Quorum.

Lemma installing_state s c xs m snap keep :
  local_log s c xs -> positions s c xs ->
  let d := installing c m snap keep in let ys := while_install c xs keep in
  local_log s d ys /\ positions s d ys.
Proof.
  intros L P d ys.
  assert (A : local_log s (install_point c keep) ys /\ positions s (install_point c keep) ys).
  { unfold ys,while_install,install_point;destruct keep;[now split|now apply frozen_state]. }
  split;[apply (log_frame _ _ _ _ (proj1 A));reflexivity|
    apply (positions_frame _ _ _ _ (proj2 A));try reflexivity;now left].
Qed.

Lemma follow_authority s pool goals c xs d ys :
  authority s pool goals c xs -> c_state c = phase_follower -> c_state d = c_state c ->
  c_replication d = c_replication c -> c_votes d = c_votes c ->
  c_change d = c_change c -> c_resend d = c_resend c ->
  c_read d = c_read c \/ c_read d = empty_pending_read ->
  authority s pool goals d ys.
Proof.
  intros A F R W V G B Read. destruct (phase_idle _ _ _ _ _ A ltac:(rewrite F;discriminate))
    as [Empty [Goal Idle]].
  apply follower_authority;[left;congruence|rewrite W;exact (phase_window _ _ _ _ _ A)|
    rewrite V;exact (phase_mask _ _ _ _ _ A)|].
  unfold inactive;rewrite G,B. destruct Read as [->| ->];auto.
Qed.

Lemma store_snapshot s pool goals c xs v m snap ys :
  coherent s -> replica s pool goals c xs v -> c_state c = phase_follower ->
  c_leader c = msg_from m -> node (msg_from m) ->
  src_core_writing c = false -> c_commit c < snap_index snap ->
  snapshot_ok snap (c_opt c) (term c) -> snapshot_copy s c snap ys ->
  let keep := keep_suffix c snap in let d := installing c m snap keep in
  restorable d snap keep ->
  replica s pool goals d (while_install c xs keep) (enqueue v (snapshot_write c snap operation_install keep)).
Proof.
  intros C [L P J E H A] F Leader N Idle Above Valid Copy keep d Ready.
  destruct (installing_state _ _ _ m snap keep L P) as [Log Pos].
  assert (Role : c_state d = phase_follower) by (unfold d;destruct keep;exact F).
  assert (From : c_leader d = msg_from m) by (unfold d;destruct keep;exact Leader).
  constructor;[exact Log|exact Pos| | | |].
  - exact (JournalInstall _ _ _ _ m _ _ (archive_ok _ C) J (site_log _ _ _ L) (site_source _ _ _ L)
      (site_application _ _ _ P) F Idle (site_committed _ _ _ P) Above Valid Copy).
  - apply (transfer_gate _ _ _ snap (msg_seq m));try reflexivity;try exact Role;try exact Ready.
    + rewrite From. unfold node in N;lia.
    + rewrite From. unfold d;destruct keep;reflexivity.
  - unfold d;destruct keep;exact H.
  - apply (follow_authority _ _ _ _ _ _ _ A F);unfold d;destruct keep;try reflexivity;auto.
Qed.

Lemma receive_image s pool goals c xs v m snap ys d q :
  coherent s -> replica s pool goals c xs v -> c_state c = phase_follower ->
  c_leader c = msg_from m -> node (msg_from m) ->
  wrong_snapshot c m snap = false -> c_commit c < snap_index snap ->
  src_core_writing c = false -> truth (c_dispatched c) = false ->
  (keep_suffix c snap = true -> wrong_origin c snap = false) -> snapshot_copy s c snap ys ->
  (d,q) = install_result c m snap (tick_reset empty_effects) ->
  handler_post s pool goals c v 0 d q.
Proof.
  intros C R F Leader N Valid Above Idle Clear Origin Copy Eq.
  pose proof (site_application _ _ _ (replica_positions _ _ _ _ _ _ R)) as Cursor.
  pose proof (local_retained _ _ _ (replica_log _ _ _ _ _ _ R)) as Log.
  pose proof (proj2 (site_durable _ _ _ (replica_positions _ _ _ _ _ _ R))) as Bound.
  pose proof (InstallPending _ _ _ (tick_reset empty_effects) Log Cursor Bound Valid
    Above Idle Clear Origin) as Post. rewrite <-Eq in Post.
  destruct Post as [Pair [Ready _]]. rewrite installation_pair in Pair by auto.
  injection Pair as -> ->.
  set (keep := keep_suffix c snap) in *.
  apply (plain_handler _ _ _ _ _ _ _ (while_install c xs keep));try reflexivity;
    [destruct keep;repeat split|exact C| |constructor].
  exact (store_snapshot _ _ _ _ _ _ _ _ _ C R F Leader N Idle Above
    (proj2 (proj2 (proj1 (valid_install _ _ _) Valid))) Copy Ready).
Qed.

Theorem InstallReplica s pool goals c xs v m snap d q :
  coherent s -> replica s pool goals c xs v -> c_state c = phase_follower ->
  c_leader c = msg_from m -> open_gate c -> node (msg_from m) ->
  certified s m -> msg_type m = rpc_install -> msg_term m = term c ->
  msg_checkpoint m = Some snap ->
  (d,q) = install_result c m snap (tick_reset empty_effects) ->
  handler_post s pool goals c v 0 d q.
Proof.
  intros C R F Leader O N Sent K T Data Result.
  pose proof (replica_log _ _ _ _ _ _ R) as L.
  pose proof (replica_positions _ _ _ _ _ _ R) as P.
  assert (Key : source_key m = leader_at c) by (unfold source_key,leader_at;now rewrite T,Leader).
  unfold certified in Sent;rewrite K in Sent.
  destruct (transfer_packet _ _ _ _ (site_origin _ _ _ L) Data Key Sent) as [ys Copy].
  pose proof Result as Eq. unfold install_result in Eq.
  destruct (wrong_snapshot c m snap) eqn:Bad;
    [injection Eq as -> ->;apply (keep_handler _ _ _ _ _ _ _ C R);try reflexivity;constructor|].
  destruct (Nat.leb_spec0 (snap_index snap) (c_commit c)) as [Old|New].
  - injection Eq as -> ->.
    destruct (prior_snapshot c snap && truth (msg_seq m)) eqn:Respond;
      apply (keep_handler _ _ _ _ _ _ _ C R);try reflexivity;[|constructor].
    apply andb_true_iff in Respond as [Prior Tag].
    pose proof (compacted_anchor _ _ _ _ _ (archive_ok _ C) (site_log _ _ _ L) (site_source _ _ _ L)
      Copy (site_committed _ _ _ P) Old (proj2 (site_durable _ _ _ P)) Prior) as Anchor.
    unfold prior_snapshot in Prior. apply andb_true_iff in Prior as [Stable _].
    apply Nat.leb_le in Stable. constructor;[|constructor]. rewrite <-Leader.
    exact (SendSignature _ _ _ _ (leader_at c) _ _ C (replica_journal _ _ _ _ _ _ R) O
      eq_refl Anchor Stable).
  - destruct (src_core_writing c || truth (c_dispatched c)) eqn:Wait.
    { injection Eq as -> ->. apply (keep_handler _ _ _ _ _ _ _ C R);try reflexivity;constructor. }
    apply Nat.nle_gt in New.
    apply orb_false_iff in Wait as [Idle Free].
    destruct (keep_suffix c snap) eqn:Keep.
    + destruct (wrong_origin c snap) eqn:Origin.
      * injection Eq as -> ->. apply (keep_handler _ _ _ _ _ _ _ C R);try reflexivity;constructor.
      * exact (receive_image _ _ _ _ _ _ _ _ _ _ _ C R F Leader N Bad New Idle Free
          (fun _ => Origin) Copy Result).
    + exact (receive_image _ _ _ _ _ _ _ _ _ _ _ C R F Leader N Bad New Idle Free
        ltac:(congruence) Copy Result).
Qed.

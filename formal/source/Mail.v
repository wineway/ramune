Require Export Guard.
Require Import Masks Cpp.
Local Opaque ids cpp_bit take_ids.

Lemma stand_by c i :
  routing_state c -> (c_state c = phase_follower \/ c_state c = phase_pre_candidate) ->
  let d := promise_vote c i in
  open_gate d -> proceed d.
Proof.
  intros [S [Live Blank]] Role d.
  pose proof (state_cursors _ S) as K. pose proof (state_log _ S) as R.
  unfold d,promise_vote,stand_down. destruct (truth _),(Nat.eqb _ _);
    try solve [unfold open_gate;discriminate].
  - intros Gate _. apply is_following;[exact Gate|left;reflexivity|
      apply reset_delivery;now apply state_delivery|exact (proj2 (state_durable _ S))].
  - intros _ _. exact (drive_unchanged c S Live).
Qed.

Definition ballot_action c m o d q :=
  (d,q) = (if votable c m then grant c (msg_from m) o else (c,o)).

Lemma grant_ready c m o :
  routing_state c -> node (msg_from m) -> (c_state c = phase_follower \/ c_state c = phase_pre_candidate) ->
  req_core_consider_vote c m o /\
  let '(d,q) := src_core_consider_vote c m o in ballot_action c m o d q /\ proceed d.
Proof.
  intros H From Role. pose proof H as [S [Live Blank]].
  destruct (GrantSource c m o (state_log _ S) From Blank) as [Def Post].
  split;[exact Def|]. rewrite Post. unfold ballot_action. destruct (votable c m).
  2: { split;[reflexivity|exact (drive_unchanged c S)]. }
  pose proof (stand_by _ (msg_from m) H Role) as Ready.
  pose proof (proj1 (ready_to_vote c (msg_from m) Blank)) as Mode.
  unfold grant. cbn zeta. destruct (src_write_barrier_blocked _) eqn:Blocked;split;try reflexivity.
  - apply hold_drain;assumption.
  - unfold src_write_barrier_blocked in Blocked. rewrite negb_false_iff,Nat.eqb_eq in Blocked.
    exact (Ready Blocked).
Qed.

Definition pre_granted c m o d q s :=
  (d,q,s) = if (msg_seq m =? 0) || src_core_writing c then (c,o,status_busy)
    else if msg_term m <=? term c then
      (c,send o (src_core_packet c (msg_from m) rpc_reject),status_ok)
    else (c,if fresh_log c m then send o (pre_grant c m) else o,status_ok).

Lemma pre_grant_ready c m o : routing_state c ->
  req_core_consider_pre_vote c m o /\
  let '(d,q,s) := src_core_consider_pre_vote c m o in pre_granted c m o d q s /\ proceed d.
Proof.
  intros [S _]. destruct (ConsiderPreVote c m o (state_log _ S)) as [Safe E].
  split;[exact Safe|]. rewrite E. unfold pre_granted.
  destruct (orb _ _);[|destruct (Nat.leb _ _)];split;[reflexivity|exact (drive_unchanged _ S)|
    reflexivity|exact (drive_unchanged _ S)|reflexivity|exact (drive_unchanged _ S)].
Qed.

Definition pre_counted c m d q s :=
  let b := add_vote c (msg_from m) in
  if campaign_trigger c m then campaign_action b d q s
  else (d,q,s) = (if current_probe c m then b else c,empty_effects,status_ok).

Lemma pre_count_ready c m :
  routing_state c -> open_gate c -> c_state c = phase_pre_candidate -> route c m = L_recordPreVote ->
  req_core_count_pre_vote c m empty_effects /\
  let '(d,q,s) := src_core_count_pre_vote c m empty_effects in pre_counted c m d q s /\ proceed d.
Proof.
  intros [S _] Open Role Action. pose proof (state_election _ S) as E.
  destruct (CountPreVote c m empty_effects Action E (state_term _ S)) as [Safe Post].
  assert (Bounds : election_bounds (add_vote c (msg_from m))) by (now apply changed_votes).
  pose proof (advisory_state _ Bounds Open Role (state_options _ S)) as Ready.
  split;[exact Safe|]. rewrite Post. unfold pre_counted. cbn zeta.
  destruct (campaign_trigger c m);[exact (campaign_works _ Bounds Ready)|].
  split;[reflexivity|]. destruct (current_probe c m);[exact Ready|exact (drive_unchanged _ S)].
Qed.

Definition response_action_post c m o d q :=
  src_core_response c m o = (d,q) /\
  let '(w,more) := after_reply c m in let b := set_c_replication c w in
  window_transition (c_replication c) w (msg_from m) (c_last c) /\
  receipt_step (c_replication c) w m (term c) /\
  transmitted b o (packets b (c_serial b) (requested m more)) d q.

Theorem ReplyAndRun c m o :
  routing_state c -> open_gate c -> c_state c = phase_leader ->
  node (msg_from m) -> msg_term m = term c ->
  req_core_response c m o /\
  let '(d,q) := src_core_response c m o in response_action_post c m o d q /\ proceed d.
Proof.
  intros [S _] Gate Leader I T.
  destruct (ResponseSource c m o (state_log _ S) (state_window _ S)
    (state_pipeline _ S Leader) I T) as [Def Post].
  split;[exact Def|]. unfold response_action_post.
  destruct (after_reply c m) as [w more]. destruct (src_core_response c m o) as [d q].
  destruct Post as [Change [Receipt [Sent Pipe]]]. split;[split;[reflexivity|now auto]|].
  apply (transmit_unchanged _ _ S Gate Leader);[exact (wire_frame _ _ _ _ _ Sent)|
    |exact (wire_ready _ _ _ _ _ Sent)|exact Pipe].
  rewrite (wire_serial _ _ _ _ _ Sent). change (c_serial (set_c_replication c w)) with (c_serial c).
  apply Nat.add_le_mono_l. eapply Nat.le_trans;[apply packet_count|].
  unfold requested. destruct more;cbn [length];lia.
Qed.

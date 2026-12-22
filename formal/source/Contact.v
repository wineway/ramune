Require Export Persist.

Definition untouched c d :=
  c_state d = c_state c /\ c_applied d = c_applied c /\ c_dispatched d = c_dispatched c /\
  (open_gate d \/ closed_gate d).

Lemma learned_frame c m d : untouched c d -> untouched c (after_learn d m).
Proof. intro H. unfold after_learn. destruct (andb _ _);exact H. Qed.

Lemma pending_frame c b m k op :
  untouched c b -> untouched c (follower_write b m k op).
Proof.
  intros [Role [A [B G]]]. unfold follower_write,extend_from,pending_io.
  pose proof (AppendFrame b (remaining m k)) as E. cbn zeta in E. rewrite E.
  destruct (exclusive _ _ _ _);split;[exact Role|split;[exact A|split;[exact B|now right]]|
    exact Role|split;[exact A|split;[exact B|exact G]]].
Qed.

Lemma received_frame c m o k a d q :
  open_gate c -> cursors c -> c_durable c <= c_last c ->
  choice c m k a -> received c m o k a d q ->
  untouched c d /\ c_commit d <= c_last d /\ c_durable d <= c_last d.
Proof.
  intros Gate K D Action Post.
  assert (U : untouched c c) by (unfold untouched;auto).
  pose proof (cursor_tip _ K) as C.
  destruct Action as [Old| |Shared Scan End|Allow First|Allow First].
  1,2: destruct Post as [-> _];auto.
  - destruct Post as [M [L [B [_ [E _]]]]].
    change (c_last d = c_last c) in L. change (c_durable d = c_durable c) in B.
    split;[rewrite E;now apply learned_frame|rewrite (matched_commit _ _ _ M),L,B;auto].
  - destruct Post as [M [L [B [_ [E _]]]]].
    change (c_last d = batch_end m) in L. change (c_durable d = c_durable c) in B.
    split;[rewrite E;apply learned_frame,pending_frame;exact U|].
    pose proof (write_position _ _ _ Allow). rewrite (matched_commit _ _ _ M);lia.
  - destruct Post as [M [L [B [_ [E _]]]]].
    change (c_last d = batch_end m) in L. change (c_durable d = k-1) in B.
    split.
    + rewrite E. apply learned_frame,pending_frame. unfold prior,trim_to,src_core_refresh. destruct (src_core_config_at _ _ _);exact U.
    + pose proof (write_position _ _ _ Allow). rewrite (matched_commit _ _ _ M);lia.
Qed.

Lemma follows_data c m o k a d q :
  follow_bounds c m o -> open_gate c -> c_state c = phase_follower ->
  choice c m k a -> received c m o k a d q -> proceed d.
Proof.
  intros [Opt R K Cache D Blank Fresh E Tag High] Open Role Choice Post _.
  destruct (received_frame _ _ _ _ _ _ _ Open K D Choice Post)
    as [[F [A [B Gate]]] [Tip Bound]].
  destruct Gate as [G|Closed];[|now apply is_waiting].
  apply is_following;[exact G|left;congruence| |exact Bound].
  assert (Related : d = c \/ matches_request c m d).
  { unfold received in Post. destruct (AppendPlan_Accepted a);tauto. }
  destruct Related as [->|M];[constructor;[exact R|exact K|exact (budget_ok _ Opt)]|].
  constructor;[exact (matched_log _ _ _ M)| |rewrite (matched_opt _ _ _ M);exact (budget_ok _ Opt)].
  destruct K as [Start Applied Commit Busy]. constructor.
  - rewrite A,start_index,(matched_base _ _ _ M),<-start_index. exact Start.
  - now rewrite A,(matched_commit _ _ _ M).
  - exact Tip.
  - now rewrite A,B,(matched_commit _ _ _ M).
Qed.

Lemma install_ready c m s o : proceed c ->
  let '(d,q) := install_result c m s o in proceed d.
Proof.
  intro Stay. unfold install_result.
  destruct (wrong_snapshot c m s);[exact Stay|]. destruct (Nat.leb _ _);[exact Stay|].
  destruct (orb _ _);[exact Stay|].
  destruct (keep_suffix c s);[destruct (wrong_origin c s);[exact Stay|]|];
    intro;apply is_waiting;reflexivity.
Qed.
Definition leader_contact c m o d q s :=
  s = status_ok /\
  if msg_type m =? rpc_probe then
    if src_write_barrier_blocked (c_barrier c)
    then (d,q) = (queue_reply c (confirmation c m),o)
    else (d,q) = (c,send o (confirmation c m))
  else if src_write_barrier_blocked (c_barrier c) then (d,q) = (queue_reply c (retry c m),o)
  else if msg_type m =? rpc_append then
    exists k, append_check c m k /\ choice c m k (plan_label c m k) /\
      received c m o k (plan_label c m k) d q
  else exists snap, msg_checkpoint m = Some snap /\ (d,q) = install_result c m snap o.

Lemma hold_drain c r : (open_gate c \/ draining c) ->
  src_write_barrier_blocked (c_barrier c) = true ->
  proceed (queue_reply c r).
Proof.
  intros [Gate|Gate] Hold _.
  - unfold src_write_barrier_blocked in Hold. unfold open_gate in Gate.
    rewrite Gate in Hold;discriminate.
  - apply is_draining;exact Gate.
Qed.

Lemma follow_ready c m o :
  follow_bounds c m o -> (open_gate c \/ draining c) -> c_state c = phase_follower ->
  let '(d,q,s) := received_leader c m o in leader_contact c m o d q s /\ proceed d.
Proof.
  intros Bounds Gate Role. pose proof Bounds as [Opt R K Cache D Blank F E Tag High].
  assert (Still : proceed c).
  { intro. destruct Gate as [Open|Drain].
    - apply is_following;[exact Open|now left|constructor;[exact R|exact K|exact (budget_ok _ Opt)]|exact D].
    - apply is_draining;auto. }
  unfold received_leader,leader_contact.
  destruct (Nat.eqb_spec (msg_type m) rpc_probe) as [Probe|Next].
  - destruct (src_write_barrier_blocked (c_barrier c)) eqn:Blocked;[|auto].
    split;[auto|]. now apply hold_drain.
  - destruct (src_write_barrier_blocked (c_barrier c)) eqn:Blocked.
    + split;[auto|]. now apply hold_drain.
    + unfold src_write_barrier_blocked in Blocked. rewrite negb_false_iff,Nat.eqb_eq in Blocked.
      destruct (Nat.eqb_spec (msg_type m) rpc_append) as [Append|Install].
      * pose proof (proj2 (ReceiveAppendSource _ _ _ Opt R Cache Blocked F E D (High Append))) as Post.
        unfold success. destruct (src_core_receive_append c m o) as [d q].
        destruct Post as [k [H P]]. pose proof (AppendChoice _ _ _ H) as Choice.
        split;[split;[reflexivity|exists k;now auto]|exact (follows_data _ _ _ _ _ _ _ Bounds Blocked Role Choice P)].
      * assert (Kind : msg_type m = rpc_install) by (unfold leader_request in Tag;tauto).
        pose proof (proj1 (rpc_image _ _ E) Kind) as Image.
        destruct (msg_checkpoint m) as [snap|] eqn:Snapshot;[|discriminate].
        rewrite (proj2 (InstallSource _ _ _ o R Cache K Blank (rpc_sender _ _ E) Snapshot)).
        pose proof (install_ready c m snap o Still) as Ready. unfold success.
        destruct (install_result c m snap o) as [d q] eqn:Result. split;[split;[reflexivity|exists snap;auto]|exact Ready].
Qed.

Definition followed c m o d q s :=
  if another_leader c m then (d,q,s) = (c,o,status_invalid)
  else leader_contact (follower c m) m (tick_reset o) d q s.

Theorem ContactSource c m o :
  follow_bounds c m o -> (open_gate c \/ draining c) -> proceed c ->
  req_core_accept_leader c m o /\
  let '(d,q,s) := src_core_accept_leader c m o in followed c m o d q s /\ proceed d.
Proof.
  intros Bounds Gate Stay.
  destruct (AcceptLeaderSource _ _ _ Bounds) as [Def E]. split;[exact Def|].
  rewrite E. unfold followed. destruct (another_leader c m);[auto|].
  apply follow_ready;[now apply follower_bounds|unfold follower;destruct (negb _);exact Gate|].
  unfold follower. destruct (Nat.eqb_spec (c_state c) phase_follower) as [E'|F];[exact E'|reflexivity].
Qed.

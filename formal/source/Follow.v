Require Export Restore.

Definition leader_request m :=
  msg_type m = rpc_probe \/ msg_type m = rpc_append \/ msg_type m = rpc_install.

Lemma follow_kind c m : route c m = L_follow -> leader_request m.
Proof.
  unfold route,Dispatch_Route. destruct (Nat.ltb _ _).
  - destruct (Dispatch_Request _);discriminate.
  - generalize (Dispatch_Column (c_state c) (msg_type m) (term c) (msg_term m)).
    intros s. unfold leader_request.
    destruct (msg_type m) as [|[|[|[|[|[|[|[|[|[|x]]]]]]]]]];
      try (left;reflexivity);try (right;left;reflexivity);try (right;right;reflexivity);
      destruct s as [|[|[|[|y]]]];discriminate.
Qed.

Definition another_leader c m := truth (c_leader c) && negb (c_leader c =? msg_from m).
Definition follower c m := set_c_leader
  (if negb (c_state c =? phase_follower) then reset c phase_follower else c) (msg_from m).
Definition confirmation c m :=
  set_msg_seq (src_core_packet c (msg_from m) rpc_confirmed) (msg_seq m).
Definition retry c m :=
  set_msg_index (set_msg_seq (src_core_packet c (msg_from m) rpc_reject) (msg_seq m))
    (c_last c + 1).
Definition barrier_reply c r o :=
  let '(b,q) := src_write_barrier_reply (c_barrier c) r o in (set_c_barrier c b,q,status_ok).
Definition success (s : core_t * effects_t) :=
  let '(c,o) := s in (c,o,status_ok).
Definition contact c m o :=
  if msg_type m =? rpc_probe then barrier_reply c (confirmation c m) o
  else if src_write_barrier_blocked (c_barrier c) then barrier_reply c (retry c m) o
  else if msg_type m =? rpc_append then success (src_core_receive_append c m o)
  else success (src_core_install c m o).
Definition contact_safe c m o :=
  if msg_type m =? rpc_probe then
    req_core_packet c (msg_from m) rpc_confirmed /\
    req_write_barrier_reply (c_barrier c) (confirmation c m) o
  else req_write_barrier_blocked (c_barrier c) /\
    if src_write_barrier_blocked (c_barrier c) then
      req_core_packet c (msg_from m) rpc_reject /\ c_last c + 1 <= max_serial /\
      req_write_barrier_reply (c_barrier c) (retry c m) o
    else if msg_type m =? rpc_append then req_core_receive_append c m o
    else req_core_install c m o.

Lemma contact_source c m o :
  src_core_accept_leader c m o =
    (if another_leader c m then (c,o,status_invalid)
    else contact (follower c m) m (tick_reset o)) /\
  (req_core_accept_leader c m o <->
     (another_leader c m = false -> contact_safe (follower c m) m (tick_reset o))).
Proof.
  unfold req_core_accept_leader,src_core_accept_leader,follower. fold (another_leader c m).
  destruct (another_leader c m);[split;[reflexivity|intuition discriminate]|].
  destruct (negb (c_state c =? phase_follower)); split;try reflexivity.
  - split;[intros [_ Def] _;exact Def|intro H;split;[reflexivity|now apply H]].
  - split;[auto|intro H;now apply H].
Qed.

Definition received_leader c m o :=
  if msg_type m =? rpc_probe then
    if src_write_barrier_blocked (c_barrier c)
    then (queue_reply c (confirmation c m),o,status_ok)
    else (c,send o (confirmation c m),status_ok)
  else if src_write_barrier_blocked (c_barrier c)
    then (queue_reply c (retry c m),o,status_ok)
    else if msg_type m =? rpc_append then success (src_core_receive_append c m o)
         else success (src_core_install c m o).

Lemma reply_shape c r o : owed r -> msg_to (gate_reply (c_barrier c)) = 0 ->
  req_write_barrier_reply (c_barrier c) r o /\
  barrier_reply c r o =
    if src_write_barrier_blocked (c_barrier c) then (queue_reply c r,o,status_ok)
    else (c,send o r,status_ok).
Proof.
  intros Owed Blank. destruct (ReplySource _ _ o Owed Blank) as [Def Result].
  split;[exact Def|]. unfold barrier_reply,src_write_barrier_blocked. rewrite Result.
  change WriteGate_Open with gate_phase_open.
  destruct (gate_state _ =? gate_phase_open);reflexivity.
Qed.
Record follow_bounds c m o : Prop := {
  follow_options : options_ok (c_opt c);
  follow_log : retained c;
  follow_cursor : cursors c;
  follow_cache : cache_ok c;
  follow_position : c_durable c <= c_last c;
  follow_blank : msg_to (gate_reply (c_barrier c)) = 0;
  follow_effect : fresh_io o;
  follow_message : envelope m (c_opt c);
  follow_kind_ok : leader_request m;
  follow_length : msg_type m = rpc_append -> batch_end m < log_limit
}.

Lemma contact_defined c m o : follow_bounds c m o ->
  contact_safe c m o /\ contact c m o = received_leader c m o.
Proof.
  intros [Opt R C Cache Dur Blank F E K Top].
  pose proof (rpc_sender _ _ E) as From.
  assert (To : msg_from m <> 0) by (unfold node in From;lia).
  unfold contact_safe,contact,received_leader.
  destruct (Nat.eqb_spec (msg_type m) rpc_probe) as [Probe|Data].
  - destruct (reply_shape c (confirmation c m) o ltac:(split;[exact To|split;reflexivity]) Blank)
      as [Def Result]. split;[split;[exact I|exact Def]|exact Result].
  - destruct (src_write_barrier_blocked (c_barrier c)) eqn:Hold.
    + destruct (reply_shape c (retry c m) o ltac:(split;[exact To|split;reflexivity]) Blank)
        as [Def Result]. rewrite Hold in Result.
      pose proof (top_range _ R). pose proof machine_bounds.
      split;[split;[exact I|split;[exact I|split;[lia|exact Def]]]|exact Result].
    + split;[|reflexivity]. split;[exact I|].
      destruct (Nat.eqb_spec (msg_type m) rpc_append) as [Append|Snapshot].
      * unfold src_write_barrier_blocked in Hold. rewrite negb_false_iff,Nat.eqb_eq in Hold.
        exact (proj1 (ReceiveAppendSource _ _ _ Opt R Cache Hold F E Dur (Top Append))).
      * assert (KI : msg_type m = rpc_install) by (unfold leader_request in K;tauto).
        pose proof (proj1 (rpc_image _ _ E) KI) as H.
        destruct (msg_checkpoint m) as [s|] eqn:Image;[|discriminate].
        exact (proj1 (InstallSource c m s o R Cache C Blank From Image)).
Qed.

Lemma follower_bounds c m o : follow_bounds c m o -> follow_bounds (follower c m) m (tick_reset o).
Proof.
  intros [Opt R C Cache Dur Blank F E K Top].
  unfold follower. destruct (negb _);constructor;
    first [exact Opt|exact Dur|exact Blank|exact F|exact E|exact K|exact Top|
      now apply (same_storage c)|now apply (same_configuration c)|
      destruct C as [A B L Busy];constructor;[exact A|exact B|exact L|exact Busy]].
Qed.

Theorem AcceptLeaderSource c m o : follow_bounds c m o ->
  req_core_accept_leader c m o /\
  src_core_accept_leader c m o =
    if another_leader c m then (c,o,status_invalid)
    else received_leader (follower c m) m (tick_reset o).
Proof.
  intro Bounds.
  destruct (contact_source c m o) as [Result Def].
  destruct (contact_defined _ _ _ (follower_bounds _ _ _ Bounds)) as [Safe Action].
  split;[apply Def;auto|]. now rewrite Result,Action.
Qed.

Theorem RetryAfterDrain c m o : follow_bounds c m o -> draining c ->
  another_leader c m = false -> msg_type m <> rpc_probe ->
  let d := follower c m in
  src_core_accept_leader c m o = (queue_reply d (retry d m),tick_reset o,status_ok) /\
  no_view (retry d m).
Proof.
  intros Bounds Drain Same Data d.
  assert (Hold : src_write_barrier_blocked (c_barrier d) = true).
  { unfold d,follower,src_write_barrier_blocked. destruct (negb (c_state c =? phase_follower));
      change (negb (gate_state (c_barrier c) =? gate_phase_open) = true);
      rewrite Drain;reflexivity. }
  rewrite (proj2 (AcceptLeaderSource _ _ _ Bounds)),Same.
  unfold received_leader. fold d. rewrite (proj2 (Nat.eqb_neq _ _) Data),Hold.
  split;[reflexivity|split;reflexivity].
Qed.

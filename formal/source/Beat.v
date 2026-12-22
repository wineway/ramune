Require Export Heartbeat.

Definition restart_peer c i :=
  set_c_replication c (src_replication_window_heartbeat (c_replication c) i).
Definition idle_heartbeat c i :=
  if ready_to_send c i then send_next c i <=? src_core_start c else true.
Definition heartbeat_position c i := Nat.max (src_core_start c) (matched (c_replication c) i).
Definition empty_append c i :=
  let k := heartbeat_position c i in
  mk_message (opt_group (c_opt c)) (opt_self (c_opt c)) i rpc_append (term c)
    0 k (src_core_term_at c k) (c_commit c) [] None.
Definition beat_guard c i :=
  req_core_packet c i rpc_append /\ req_core_start c /\
  req_replication_window_match (c_replication c) i /\ req_core_term_at c (heartbeat_position c i).

Lemma beat_factor c i o : let b := restart_peer c i in
  req_replication_window_heartbeat (c_replication c) i ->
  req_core_replicate b i false o ->
  (let '(d,_) := src_core_replicate b i false o in beat_guard d i) ->
  req_core_replicate c i true o /\
  src_core_replicate c i true o =
    let '(d,q) := src_core_replicate b i false o in
    (d, if idle_heartbeat b i then send q (empty_append d i) else q).
Proof.
  intros b Check Base Guard.
  unfold req_core_replicate,src_core_replicate,idle_heartbeat in *.
  cbn beta zeta iota delta [andb negb] in Base, Guard |- *.
  fold (restart_peer c i). fold b. fold (ready_to_send b i) in Base, Guard |- *.
  change (src_replication_window_next (c_replication b) i) with (send_next b i) in Base, Guard |- *.
  split;[|destruct (ready_to_send b i);[destruct (send_next b i <=? src_core_start b)|];reflexivity].
  split;[exact Check|]. split;[apply Base|]. destruct (ready_to_send b i).
  - destruct Base as [_ [A [B [C E]]]].
    split;[exact A|]. split;[exact B|]. split;[exact C|].
    destruct (send_next b i <=? src_core_start b);[|exact E].
    destruct E as [X [Y [Z [F _]]]]. split;[exact X|]. split;[exact Y|].
    split;[exact Z|]. split;[exact F|exact Guard].
  - exact Guard.
Qed.

Theorem ReplicateHeartbeat c i o :
  retained c -> rep_ok (c_replication c) -> pipeline c -> node i ->
  let b := restart_peer c i in
  let ms := packets b (c_serial b) [i] in
  req_core_replicate c i true o /\
  let '(d,q) := src_core_replicate c i true o in
  window_transition (c_replication c) (c_replication b) i (c_last c) /\
  matched (c_replication b) i = matched (c_replication c) i /\
  (exists u, transmitted b o ms d u /\
    q = if idle_heartbeat b i then send u (empty_append c i) else u) /\
  pipeline d.
Proof.
  intros R W P A b ms.
  destruct (HeartbeatSource _ _ _ W A (P i A)) as [Check [Move [Match _]]].
  change (window_transition (c_replication c) (c_replication b) i (c_last c)) in Move.
  change (matched (c_replication b) i = matched (c_replication c) i) in Match.
  assert (Order : pipeline b) by (exact (transition_order _ _ _ _ Move P)).
  pose proof (move_valid _ _ _ _ Move) as Window.
  assert (Log : retained b) by (now apply (same_storage c)).
  destruct (ReplicateSource _ _ o Log Window A) as [Def Action].
  pose proof (single_sent b i o true Log Window A) as Sent.
  pose proof (beat_factor c i o Check Def) as Shape. fold b in Shape.
  rewrite Action in Shape. cbn beta iota zeta in Sent.
  destruct (send_one b i o) as [d u].
  pose proof (wire_frame _ _ _ _ _ Sent) as Frame.
  pose proof (wire_matches _ _ _ _ _ Sent i A) as Same.
  assert (Guard : beat_guard d i).
  { split;[exact I|]. split;[apply start_defined|]. split.
    - exact (peer_defined _ _ (wire_ready _ _ _ _ _ Sent) A).
    - apply term_defined. rewrite Frame. now apply retained_flights. }
  specialize (Shape Guard). destruct Shape as [Safe E].
  split;[auto|]. rewrite E. split;[exact Move|]. split;[exact Match|].
  split;[|exact (IssueOrder _ _ _ _ _ Log Window Order Sent)].
  exists u. split;[exact Sent|]. unfold empty_append,heartbeat_position. rewrite Same,Match,Frame.
  reflexivity.
Qed.

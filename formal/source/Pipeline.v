Require Export Cumulative.

Definition pipeline c := forall i, node i -> ordered (c_replication c) i (c_last c).
Lemma pipeline_next c d : pipeline c -> c_replication d = c_replication c ->
  c_last c <= c_last d -> pipeline d.
Proof. intros O E L i I. rewrite E. exact (grow_order _ _ _ _ (O i I) L). Qed.

Lemma order_same w z a n : ordered w a n -> peer z a = peer w a ->
  (forall j, j < inflight_count w a -> packet_at z a j = packet_at w a j) ->
  ordered z a n.
Proof.
  intros [P Q R] E F. unfold inflight_count in *.
  constructor;unfold inflight_count,matched,cursor;rewrite E.
  - exact P.
  - intros. rewrite F by auto. now apply Q.
  - intros i j H. rewrite (F i),(F j) by lia. apply R;auto.
Qed.

Theorem BeginOrdered w mask n :
  rep_ok w -> word mask -> n <= log_limit ->
  forall i, node i -> ordered (src_replication_window_begin_term w mask (mk_log_index n)) i n.
Proof.
  intros W M L i I. destruct (BeginTermSource _ _ _ W M L) as [_ [_ P]].
  apply empty_order;unfold inflight_count,matched,cursor;rewrite P by auto;
   destruct (in_dec _ _ _); cbn [peer_next peer_count peer_match empty_peer_state];lia.
Qed.

Lemma issue_position c a tag :
  retained c -> rep_ok (c_replication c) -> node a -> ready_to_send c a = true ->
  ordered (c_replication c) a (c_last c) ->
  let w := c_replication c in
  let k := endpoint (outgoing c a tag) in
  matched w a < k <= c_last c /\ cursor w a <= k+1 /\
  (0 < inflight_count w a -> cursor w a <= k).
Proof.
  intros R W A Ready [P Q S] w k.
  pose proof (endpoint_bound c a tag R W A Ready) as Bound.
  destruct (ready_bounds _ _ W A Ready) as [_ [Begin End]].
  fold w in P,Q,S. fold k in Bound.
  pose proof (proj1 (ring_dimensions _ (valid_ring _ R))) as Batch.
  rewrite (mirror_agrees _ R) in Batch.
  change (0 < cursor w a) in Begin. change (cursor w a <= c_last c + 1) in End.
  assert (Tip : c_last c < cursor w a -> inflight_count w a = 0 /\ matched w a < c_last c).
  { intro T. unfold ready_to_send,src_replication_window_can_send in Ready.
    cbn beta zeta iota delta [idx_value] in Ready.
    fold w (peer w a) (cursor w a) (matched w a) (inflight_count w a) in Ready.
    rewrite (proj2 (Nat.leb_gt _ _) T) in Ready.
    rewrite orb_false_l,!andb_true_iff,negb_true_iff,truth_false,!Nat.ltb_lt in Ready. tauto. }
  assert (K : cursor w a <= c_last c -> cursor w a <= k).
  { intro InLog. unfold k,endpoint,outgoing. cbn beta zeta. change (send_next c a) with (cursor w a).
    destruct (Nat.leb_spec (cursor w a) (src_core_start c));cbn [msg_index msg_batch length];try lia.
    unfold slice. rewrite length_map,length_seq. lia. }
  assert (Empty : c_last c < cursor w a -> k = c_last c).
  { intro T. pose proof (live_range _ R).
    unfold k,endpoint,outgoing. cbn beta zeta. change (send_next c a) with (cursor w a).
    rewrite (proj2 (Nat.leb_gt (cursor w a) (src_core_start c)) ltac:(lia)).
    cbn [msg_index msg_batch]. unfold slice. rewrite length_map,length_seq. lia. }
  destruct (le_dec (cursor w a) (c_last c));[specialize (K l);lia|].
  specialize (Tip ltac:(lia)). specialize (Empty ltac:(lia)). lia.
Qed.
Lemma order_issue w z a n k tag : ordered w a n ->
  (matched w a < k <= n /\ cursor w a <= k+1 /\
   (0 < inflight_count w a -> cursor w a <= k)) ->
  peer z a = advanced_peer (peer w a) k ->
  packet_at z a (inflight_count w a) = mk_flight tag (cursor w a) k ->
  (forall i, i < inflight_count w a -> packet_at z a i = packet_at w a i) ->
  ordered z a n.
Proof.
  intros [Pos Bound Sorted] [Range [End Tail]] P Fresh Old.
  assert (A : matched z a = matched w a) by (unfold matched;rewrite P;reflexivity).
  assert (B : cursor z a = k+1) by (unfold cursor;rewrite P;reflexivity).
  assert (C : inflight_count z a = S (inflight_count w a)) by (unfold inflight_count;rewrite P;reflexivity).
  constructor;[lia| |].
  - intros j J. cbn zeta. rewrite A,B.
    destruct (Nat.eq_dec j (inflight_count w a)) as [->|Other].
    + rewrite Fresh. cbn [flight_first flight_through]. lia.
    + rewrite Old by lia. specialize (Bound j ltac:(lia)). cbn zeta in Bound.
      specialize (Tail ltac:(lia)). lia.
  - intros i j H. cbn zeta. rewrite (Old i) by lia.
    destruct (Nat.eq_dec j (inflight_count w a)) as [->|Other].
    + rewrite Fresh. cbn [flight_first flight_through].
      specialize (Bound i ltac:(lia)). cbn zeta in Bound. specialize (Tail ltac:(lia)). lia.
    + rewrite Old by lia. apply Sorted. lia.
Qed.

Theorem IssueOrder c o d q ns :
  retained c -> rep_ok (c_replication c) -> pipeline c ->
  transmitted c o (packets c (c_serial c) ns) d q -> pipeline d.
Proof.
  intros R W O Sent i I.
  pose proof (wire_frame _ _ _ _ _ Sent) as Frame.
  assert (Last : c_last d = c_last c) by (rewrite Frame;reflexivity).
  rewrite Last. pose proof (wire_old _ _ _ _ _ Sent i) as Old.
  destruct (in_dec Nat.eq_dec i (map msg_to (packets c (c_serial c) ns))) as [Has|Absent].
  - apply in_map_iff in Has as [m [To Mem]].
    destruct (In_nth_error _ _ Mem) as [j Index].
    destruct (packet_order _ _ _ _ _ Index) as [_ Exact].
    destruct (packet_target _ _ _ _ Mem) as [_ Ready].
    destruct (wire_new _ _ _ _ _ Sent m Mem) as [Change Packet].
    change (msg_to m = i) in To.
    rewrite To in Exact,Ready,Change,Packet.
    eapply order_issue; [exact (O i I)| |exact Change|exact Packet|auto].
    rewrite Exact. exact (issue_position c i (msg_seq m) R W I Ready (O i I)).
  - apply (order_same (c_replication c));auto. exact (wire_absent _ _ _ _ _ Sent i I Absent).
Qed.

Lemma transition_order w z a n : window_transition w z a n ->
  (forall i, node i -> ordered w i n) -> forall i, node i -> ordered z i n.
Proof.
  intros [V D F Other O _] All i I. destruct (Nat.eq_dec i a) as [->|Ne];auto.
  pose proof (Other i I Ne) as P.
  apply (order_same w);auto. intros;unfold packet_at,flight_index;now rewrite D,F,P.
Qed.

Require Export Receipts.

Definition stalled w a :=
  truth (inflight_count w a) && (peer_previous_match (peer w a) =? matched w a).
Definition rewind w a := flight_first (packet_at w a 0).
Definition heartbeat_peer w a :=
  set_peer_previous_match
    (if stalled w a then cleared_peer w a (rewind w a) else peer w a)
    (matched w a).

Lemma heartbeat_edit w a : node a ->
  altered w (src_replication_window_heartbeat w a) a (heartbeat_peer w a).
Proof.
  intro A. unfold src_replication_window_heartbeat,heartbeat_peer.
  cbn beta zeta. fold (peer w a) (matched w a) (inflight_count w a) (stalled w a).
  assert (E : src_replication_window_inflight w a (peer_head (peer w a)) = packet_at w a 0).
  { unfold packet_at,flight_index. rewrite Nat.add_0_r. reflexivity. }
  rewrite E. destruct (stalled w a);constructor;try reflexivity.
  - unfold peer at 1. cbn [rep_peers set_rep_peers]. rewrite !get_put. reflexivity.
  - intros i I D. unfold peer. cbn [rep_peers set_rep_peers].
    rewrite !get_other by (unfold node in *;lia). reflexivity.
  - apply peer_change.
  - intros i I D. apply peer_same;auto.
Qed.

Lemma heartbeat_checks w a : rep_ok w -> node a -> req_replication_window_heartbeat w a.
Proof.
  intros W A. destruct (peer_defined w a W A) as [Low Index].
  unfold req_replication_window_heartbeat. cbn beta zeta. split;[auto|].
  split;[auto|]. split;[auto|]. split;[auto|]. destruct (andb _ _).
  - split;[exact Index|]. split;[now apply inflight_defined|]. repeat split;exact Index.
  - repeat split;exact Index.
Qed.

Theorem HeartbeatSource w a n : rep_ok w -> node a -> ordered w a n ->
  let z := src_replication_window_heartbeat w a in
  req_replication_window_heartbeat w a /\ window_transition w z a n /\
  matched z a = matched w a /\ peer_previous_match (peer z a) = matched w a /\
  if stalled w a then inflight_count z a = 0 /\ cursor z a = rewind w a
  else inflight_count z a = inflight_count w a /\ cursor z a = cursor w a /\
    forall j, packet_at z a j = packet_at w a j.
Proof.
  intros W A O z.
  destruct (heartbeat_edit w a A) as [D E F P Q]. fold z in D,E,F,P,Q.
  pose proof (live_peer _ W a A) as [Head [Count Next]].
  pose proof (depth_range _ W) as Depth.
  split;[now apply heartbeat_checks|]. unfold heartbeat_peer in P.
  destruct (stalled w a) eqn:Busy.
  - assert (Inside : 0 < inflight_count w a).
    { unfold stalled in Busy. rewrite andb_true_iff,truth_spec in Busy. lia. }
    pose proof (flight_span _ _ _ O _ Inside) as Span. cbn zeta in Span.
    pose proof (send_position _ _ _ O) as Pos.
    assert (NoneLeft : inflight_count z a = 0) by (unfold inflight_count;rewrite P;reflexivity).
    split.
    + constructor;try assumption.
      * eapply alter_valid;[constructor;[exact D|exact E|exact F|exact P|exact Q]|exact W|].
        change (0 < rep_depth w /\ 0 <= rep_depth w /\ 0 < flight_first (packet_at w a 0)). lia.
      * apply empty_order;[|auto]. unfold matched,cursor. rewrite P.
        change (matched w a < flight_first (packet_at w a 0) <= n+1). lia.
      * intros f [j [J _]]. lia.
    + unfold matched,inflight_count,cursor. rewrite P. repeat split;reflexivity.
  - assert (CountEq : inflight_count z a = inflight_count w a)
       by (unfold inflight_count;rewrite P;reflexivity).
    assert (Same : forall j, packet_at z a j = packet_at w a j)
       by (intro;unfold packet_at,flight_index;rewrite F,D,P;reflexivity).
    split.
    + constructor;try assumption.
      * eapply alter_valid;[constructor;[exact D|exact E|exact F|exact P|exact Q]|exact W|].
        exact (live_peer _ W _ A).
      * destruct O as [Pos L Sort]. constructor;unfold matched,inflight_count,cursor;rewrite P.
        -- exact Pos.
        -- intros. rewrite Same. now apply L.
        -- intros. rewrite !Same. now apply Sort.
      * intros f [j [J ->]]. exists j. split;[lia|auto].
    + unfold matched,inflight_count,cursor. rewrite P. repeat split;auto.
Qed.

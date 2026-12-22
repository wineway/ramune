Require Export LogBridge.

Definition request c i f m :=
  msg_group m = opt_group (c_opt c) /\ msg_from m = opt_self (c_opt c) /\ msg_to m = i /\
  msg_term m = hard_term (c_hard c) /\ (msg_type m = rpc_append \/ msg_type m = rpc_install) /\
  msg_seq m = flight_seq f /\ endpoint m = flight_through f.

Definition live_requests c trace :=
  forall i a, node i -> a < inflight_count (c_replication c) i ->
    let f := packet_at (c_replication c) i a in
    0 < flight_seq f <= c_serial c /\ 0 < flight_first f <= flight_through f + 1 /\
    flight_through f <= c_last c /\ exists m, In m trace /\ request c i f m.

Lemma packet_new c j m ns :
  retained c -> rep_ok (c_replication c) -> node (msg_to m) ->
  nth_error (packets c (c_serial c) ns) j = Some m ->
  let i := msg_to m in
  let first := cursor (c_replication c) i in
  c_serial c < msg_seq m <= c_serial c + length (packets c (c_serial c) ns) /\
  0 < first <= endpoint m + 1 /\ endpoint m <= c_last c /\
  request c i (mk_flight (msg_seq m) first (endpoint m)) m.
Proof.
  intros Log W I P i first.
  destruct (packet_order _ _ _ _ _ P) as [Tag Exact].
  assert (J : j < length (packets c (c_serial c) ns))
    by (apply nth_error_Some; congruence).
  split; [lia|]. fold i in I,Exact.
  pose proof (proj2 (packet_target _ _ _ m (nth_error_In _ _ P))) as Ready.
  fold i in Ready.
  destruct (ready_bounds _ _ W I Ready) as [_ [First _]].
  pose proof (endpoint_bound _ _ (msg_seq m) Log W I Ready) as Tip.
  assert (Packet : msg_group m = opt_group (c_opt c) /\
    msg_from m = opt_self (c_opt c) /\ msg_term m = hard_term (c_hard c) /\
    (msg_type m = rpc_append \/ msg_type m = rpc_install) /\ first <= endpoint m + 1).
  { rewrite Exact. unfold outgoing,endpoint. cbn zeta. fold first in First.
    change (send_next c i) with first.
    destruct (Nat.leb_spec0 first (src_core_start c)); cbn [msg_group msg_from msg_term
      msg_type msg_index msg_batch length]; repeat split; auto; lia. }
  rewrite <-Exact in Tip. unfold request. unfold first, i in *.
  repeat split; intuition auto.
Qed.

Lemma flight_origin c o d q ms i a :
  transmitted c o ms d q -> node i -> a < inflight_count (c_replication d) i ->
  (a < inflight_count (c_replication c) i /\
    packet_at (c_replication d) i a = packet_at (c_replication c) i a) \/
  (exists m, In m ms /\ msg_to m = i /\
    packet_at (c_replication d) i a = mk_flight (msg_seq m) (cursor (c_replication c) i) (endpoint m)).
Proof.
  intros [Frame Valid Depth Serial Out Match Absent Old New] I A.
  destruct (lt_dec a (inflight_count (c_replication c) i)) as [K|K]; [left;auto|].
  right. destruct (in_dec Nat.eq_dec i (map msg_to ms)) as [Found|Other].
  - apply in_map_iff in Found as [m [To Sent]].
    specialize (New m Sent). cbn zeta in New. destruct New as [Peer Flight]. change (msg_to m = i) in To. rewrite To in Peer, Flight.
    unfold inflight_count in A. rewrite Peer in A.
    change (a < S (inflight_count (c_replication c) i)) in A.
    exists m. split;auto. split;auto. now replace a with (inflight_count (c_replication c) i) by lia.
  - unfold inflight_count in *. rewrite (Absent _ I Other) in A. contradiction.
Qed.

Theorem PacketsSource c o d q old ns :
  retained c -> rep_ok (c_replication c) -> live_requests c old ->
  let ms := packets c (c_serial c) ns in
  transmitted c o ms d q -> live_requests d (ms ++ old).
Proof.
  intros R W History ms Sent i a I A.
  pose proof (wire_frame _ _ _ _ _ Sent) as Frame.
  pose proof (wire_serial _ _ _ _ _ Sent) as Serial.
  assert (Size : c_last d = c_last c) by (rewrite Frame;reflexivity).
  assert (Same : forall f m, request c i f m -> request d i f m)
    by (intros;rewrite Frame;assumption).
  cbn zeta. destruct (flight_origin _ _ _ _ _ _ _ Sent I A) as [[K E]|[m [M [To E]]]].
  - specialize (History _ _ I K). cbn zeta in History. rewrite E, Size.
    destruct History as [Tag [First [Tip [m [Old Matches]]]]].
    split; [lia|]. split;auto. split;auto.
    exists m. split;[apply in_or_app;now right|now apply Same].
  - destruct (In_nth_error _ _ M) as [j P].
    pose proof (packet_new _ _ _ ns R W ltac:(now rewrite To) P) as New.
    cbn zeta in New. rewrite To in New. fold ms in New.
    destruct New as [Tag [First [Tip Matches]]].
    rewrite E, Size. split; [cbn [flight_seq]; lia|]. split;auto. split;auto.
    exists m. split;[apply in_or_app;now left|now apply Same].
Qed.

Theorem RequestsSource c o d q old :
  retained c -> rep_ok (c_replication c) -> live_requests c old ->
  let ms := packets c (c_serial c) (recipients c) in
  transmitted c o ms d q -> live_requests d (ms ++ old).
Proof. apply PacketsSource. Qed.

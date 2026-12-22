Require Export Edit.

Definition active_flight w a f :=
  exists j, j < inflight_count w a /\ f = packet_at w a j.
Record ordered w a n : Prop := {
  send_position : matched w a < cursor w a <= n+1;
  flight_span : forall j, j < inflight_count w a ->
    let f := packet_at w a j in
    matched w a < flight_first f <= flight_through f + 1 /\
    matched w a < flight_through f < cursor w a;
  flight_order : forall i j, i < j < inflight_count w a ->
    let x := packet_at w a i in let y := packet_at w a j in
    flight_through x < flight_first y /\ flight_through x < flight_through y
}.

Lemma ordered_bound w a n : ordered w a n -> active_bounds w a n.
Proof.
  intros [C L R]. split;[lia|]. intros j J.
  specialize (L j J). cbn zeta in L. lia.
Qed.

Lemma empty_order w a n :
  matched w a < cursor w a <= n+1 -> inflight_count w a = 0 -> ordered w a n.
Proof. intros Pos Empty. constructor;auto;intros;lia. Qed.

Lemma grow_order w a n k : ordered w a n -> n <= k -> ordered w a k.
Proof. intros [Pos L R] High. constructor;auto;lia. Qed.

Lemma order_other w z a i p n :
  altered w z a p -> node i -> a <> i -> ordered w i n -> ordered z i n.
Proof.
  intros Edit Other Ne [Pos L R].
  pose proof (altered_others _ _ _ _ Edit i Other (not_eq_sym Ne)) as E.
  pose proof (unaffected w z a p i) as Q.
  unfold matched,cursor,inflight_count in *.
  constructor;unfold matched,cursor,inflight_count;rewrite E;auto.
  - intros j J. rewrite (Q j Edit Other (not_eq_sym Ne)). auto.
  - intros j k H. rewrite (Q _ Edit Other (not_eq_sym Ne)),(Q _ Edit Other (not_eq_sym Ne)). auto.
Qed.

Lemma acknowledge_order w z a j k n :
  altered w z a (acknowledged_peer w a j k) -> ordered w a n ->
  j < inflight_count w a -> k = flight_through (packet_at w a j) ->
  ordered z a n.
Proof.
  intros E [Pos Bounds Sorted] Inside End.
  pose proof (altered_state _ _ _ _ E) as P.
  assert (A : matched z a = k).
  { unfold matched. rewrite P. change (Nat.max (matched w a) k = k).
    pose proof (Bounds _ Inside) as Span. cbn zeta in Span. apply Nat.max_r;lia. }
  assert (B : cursor z a = cursor w a) by (unfold cursor;rewrite P;reflexivity).
  assert (C : inflight_count z a = inflight_count w a - (j+1))
    by (unfold inflight_count;rewrite P;reflexivity).
  constructor.
  - pose proof (Bounds _ Inside) as Span. cbn zeta in Span. lia.
  - intros i I. rewrite (shifted_slot _ _ _ _ _ i E), A, B.
    pose proof (Sorted j (j+1+i) ltac:(lia)) as R.
    pose proof (Bounds (j+1+i) ltac:(lia)) as L. cbn zeta in R,L |- *. lia.
  - intros i r H. rewrite (shifted_slot _ _ _ _ _ i E),(shifted_slot _ _ _ _ _ r E).
    apply Sorted. lia.
Qed.

Lemma cumulative_retained w z a j k n f :
  altered w z a (acknowledged_peer w a j k) -> ordered w a n ->
  j < inflight_count w a -> k = flight_through (packet_at w a j) ->
  (active_flight z a f <->
    active_flight w a f /\ Replication_Outstanding (flight_through f) k = true).
Proof.
  intros E [_ _ Sorted] Inside End.
  assert (C : inflight_count z a = inflight_count w a - (j+1))
    by (unfold inflight_count;rewrite (altered_state _ _ _ _ E);reflexivity).
  unfold Replication_Outstanding. rewrite Nat.ltb_lt. split.
  - intros [i [I ->]]. rewrite (shifted_slot _ _ _ _ _ i E).
    split;[exists (j+1+i);split;[lia|reflexivity]|]. rewrite End. apply Sorted. lia.
  - intros [[i [I Eq]] Later]. subst f.
    assert (More : j < i).
    { destruct (Nat.lt_trichotomy j i) as [|[H|H]];auto.
      - subst;lia.
      - pose proof (Sorted i j ltac:(lia)) as L. cbn zeta in L. lia. }
    exists (i-(j+1)). split;[lia|]. rewrite (shifted_slot _ _ _ _ _ _ E).
    now replace (j+1+(i-(j+1))) with i by lia.
Qed.
Lemma clip_slots w z a j k i : altered w z a (clipped_peer w a j k) ->
  packet_at z a i = packet_at w a i.
Proof. intros [D _ F P _]. unfold packet_at,flight_index. rewrite F,D,P. reflexivity. Qed.

Lemma reject_order w z a j n :
  altered w z a (clipped_peer w a j (flight_first (packet_at w a j))) ->
  ordered w a n -> j < inflight_count w a -> ordered z a n.
Proof.
  intros E [Pos Bounds Sorted] Inside.
  pose proof (altered_state _ _ _ _ E) as P.
  pose proof (Bounds j Inside) as Span. cbn zeta in Span.
  assert (A : matched z a = matched w a) by (unfold matched;rewrite P;reflexivity).
  assert (B : cursor z a = flight_first (packet_at w a j)) by (unfold cursor;rewrite P;reflexivity).
  assert (C : inflight_count z a = j) by (unfold inflight_count;rewrite P;reflexivity).
  constructor; [lia| |].
  - intros i I. rewrite (clip_slots _ _ _ _ _ i E), A, B.
    pose proof (Sorted i j ltac:(lia)) as Order. pose proof (Bounds i ltac:(lia)) as L.
    cbn zeta in Order,L |- *. lia.
  - intros i r H. rewrite (clip_slots _ _ _ _ _ i E),(clip_slots _ _ _ _ _ r E).
    apply Sorted. lia.
Qed.

Lemma restart_order w z a k n :
  altered w z a (cleared_peer w a k) -> matched w a < k <= n+1 -> ordered z a n.
Proof.
  intros [_ _ _ P _] Range. apply empty_order; unfold inflight_count,matched,cursor;rewrite P.
  - exact Range.
  - reflexivity.
Qed.

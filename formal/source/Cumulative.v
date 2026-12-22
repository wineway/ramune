Require Export Ordered.

Record window_transition w z a n : Prop := {
  move_valid : rep_ok z;
  move_depth : rep_depth z = rep_depth w;
  move_array : rep_requests z = rep_requests w;
  move_others : forall i, node i -> i <> a -> peer z i = peer w i;
  move_order : ordered z a n;
  move_subset : forall f, active_flight z a f -> active_flight w a f
}.

Lemma stay_valid w a n : rep_ok w -> ordered w a n -> window_transition w w a n.
Proof. intros. constructor;auto. Qed.
Lemma ack_change w a n j k :
  rep_ok w -> node a -> ordered w a n -> j < inflight_count w a ->
  k = flight_through (packet_at w a j) ->
  let z := advance_match w a j k in
  window_transition w z a n /\
  matched z a = Replication_AfterAck (matched w a) k /\
  forall f, active_flight z a f <->
    active_flight w a f /\ Replication_Outstanding (flight_through f) k = true.
Proof.
  intros W A O J End z. pose proof (acknowledge_edit w a j k A) as E.
  pose proof (cumulative_retained w z a j k n) as Filter.
  pose proof (altered_state _ _ _ _ E) as P.
  split.
  - constructor.
    + eapply alter_valid;[exact E|auto|].
      destruct (live_peer w W a A) as [H [L B]].
      split; [apply Nat.mod_upper_bound;pose proof (depth_range _ W);lia|].
      split;[change (inflight_count w a - (j+1) <= rep_depth w);lia|exact B].
    + apply E.
    + apply E.
    + apply E.
    + exact (acknowledge_order w z a j k n E O J End).
    + intros f F. apply (proj1 (proj1 (Filter f E O J End) F)).
  - split;[|intro;now apply Filter].
    unfold matched at 1. unfold z.
    rewrite P. change (Nat.max (matched w a) k = Replication_AfterAck (matched w a) k).
    unfold Replication_AfterAck. destruct (Nat.ltb_spec (matched w a) k);lia.
Qed.

Lemma reject_change w a n j :
  rep_ok w -> node a -> ordered w a n -> j < inflight_count w a ->
  let f := flight_first (packet_at w a j) in
  let z := cancel_after w a j f in
  window_transition w z a n /\ matched z a = matched w a /\
  inflight_count z a = j /\ cursor z a = f.
Proof.
  intros W A O J f z. pose proof (reject_edit w a j f A) as E.
  pose proof (altered_state _ _ _ _ E) as P. fold z in E,P.
  assert (L : inflight_count z a = j) by (unfold inflight_count;rewrite P;reflexivity).
  split.
  - constructor.
    + eapply alter_valid;[exact E|auto|].
      destruct (live_peer w W a A) as [H [Bound B]].
      split;[exact H|]. split; [change (j <= rep_depth w);lia|].
      exact (proj2 (ordered_bound w a n O) j J).
    + apply E.
    + apply E.
    + apply E.
    + exact (reject_order w z a j n E O J).
    + intros g [i [I ->]]. exists i. split;[lia|exact (clip_slots _ _ _ _ _ _ E)].
  - unfold matched,cursor,inflight_count. rewrite P. repeat split;reflexivity.
Qed.

Lemma reset_change w a n k :
  rep_ok w -> node a -> matched w a < k <= n+1 ->
  let z := reposition w a k in
  window_transition w z a n /\ matched z a = matched w a /\ inflight_count z a = 0 /\ cursor z a = k.
Proof.
  intros W A K z. pose proof (reset_edit w a k A) as E.
  pose proof (altered_state _ _ _ _ E) as P. fold z in E,P.
  split.
  - constructor.
    + eapply alter_valid;[exact E|auto|]. pose proof (depth_range _ W).
      change (0 < rep_depth w /\ 0 <= rep_depth w /\ 0 < k). lia.
    + apply E.
    + apply E.
    + apply E.
    + exact (restart_order _ _ _ _ _ E K).
    + intros g [i [I _]]. unfold inflight_count in I. rewrite P in I. inversion I.
  - unfold matched,cursor,inflight_count. rewrite P. repeat split;reflexivity.
Qed.
Definition supplied w m current f :=
  msg_type m = rpc_ack /\ active_flight w (msg_from m) f /\ flight_seq f = msg_seq m /\
  Replication_Correlated (msg_term m) current true (flight_through f) (msg_index m) = true.
Definition receipt_step w z m current :=
  let a := msg_from m in let k := msg_index m in
  matched z a = matched w a \/
   ((exists f, supplied w m current f) /\
    matched z a = Replication_AfterAck (matched w a) k /\
    (forall f, active_flight z a f <->
       active_flight w a f /\ Replication_Outstanding (flight_through f) k = true)).

Lemma hint_bounds w a n m j :
  ordered w a n -> j < inflight_count w a ->
  matched w a < hint_position (cancel_all w a) a m (flight_first (packet_at w a j)) <= n+1.
Proof.
  intros [Pos Span _] J. specialize (Span _ J). cbn zeta in Span.
  assert (Same : matched (cancel_all w a) a = matched w a).
  { unfold matched,cancel_all,inflight_count. cbn zeta. rewrite !peer_change. reflexivity. }
  unfold hint_position,clamp. rewrite Same. lia.
Qed.

Lemma response_change w m n t current j :
  rep_ok w -> node (msg_from m) -> ordered w (msg_from m) n -> msg_term m = current ->
  first_match w m 0 j ->
  let '(z,_) := response_at w m n t j in
  window_transition w z (msg_from m) n /\ receipt_step w z m current.
Proof.
  intros W Node Order Term [[_ J] [Tag Pre]].
  set (a := msg_from m) in *. set (f := packet_at w a j).
  pose proof (flight_span _ _ _ Order j J) as Span. fold f in Span.
  unfold response_at. cbn beta zeta. fold a f.
  destruct (Nat.eqb_spec (msg_type m) rpc_ack) as [Ack|Rej].
  - destruct (negb (msg_index m =? flight_through f) || (n <? msg_index m)) eqn:Bad.
    + split;[now apply stay_valid|now left].
    + rewrite orb_false_iff,negb_false_iff,Nat.eqb_eq in Bad.
      destruct (ack_change _ _ _ _ _ W Node Order J (proj1 Bad)) as [Valid Result].
      split;[exact Valid|right]. split;[|exact Result].
      exists f. split;[auto|]. split;[exists j;now split|]. split;[exact Tag|].
      unfold Replication_Correlated. now rewrite Term,(proj1 Bad),!Nat.eqb_refl.
  - destruct (truth j).
    + destruct (reject_change _ _ _ _ W Node Order J) as [Valid [Same _]].
      split;[exact Valid|now left].
    + destruct (correlated_tip m (flight_first f) n t) eqn:Tip.
      * unfold correlated_tip in Tip. rewrite !andb_true_iff,Nat.ltb_lt,Nat.leb_le in Tip.
        cbn zeta in Span. fold f in Span.
        destruct (reset_change w a n (msg_index m) W Node ltac:(lia)) as [Valid [Same _]].
        split;[exact Valid|now left].
      * destruct (reset_change _ _ _ _ W Node (hint_bounds _ _ _ m j Order J))
          as [Valid [Same _]].
        split;[exact Valid|now left].
Qed.

Theorem RespondSource w m n t current :
  rep_ok w -> node (msg_from m) -> ordered w (msg_from m) n ->
  n < log_limit -> msg_term m = current ->
  req_replication_window_respond w m (mk_log_index n) t /\
  let '(z,_) := response w m n t in
  window_transition w z (msg_from m) n /\ receipt_step w z m current.
Proof.
  intros W Node O Last Term.
  split;[apply respond_safe;auto;now apply ordered_bound|].
  destruct (response_search w m n t) as [[_ Same]|[j [First E]]].
  - rewrite Same. split;[now apply stay_valid|now left].
  - rewrite E. now apply response_change.
Qed.

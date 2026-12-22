Require Export Response.

Lemma transition_active w z a n i :
  window_transition w z a n -> node i -> forall f, active_flight z i f -> active_flight w i f.
Proof.
  intros [V D F Other Order Sub] I f H. destruct (Nat.eq_dec i a) as [->|Ne];auto.
  pose proof (Other i I Ne) as P. unfold active_flight,inflight_count,packet_at,flight_index in *.
  now rewrite P,F,D in H.
Qed.

Lemma transition_history c old z a :
  live_requests c old -> window_transition (c_replication c) z a (c_last c) ->
  live_requests (set_c_replication c z) old.
Proof.
  intros H Move i j I A.
  destruct (transition_active _ _ _ _ i Move I (packet_at z i j)
      ltac:(exists j;now split)) as [k [K E]].
  specialize (H i k I K). cbn zeta. change (c_replication (set_c_replication c z)) with z.
  rewrite E. exact H.
Qed.

Definition matching_reply i f m :=
  msg_type m = rpc_ack /\ msg_from m = i /\
  msg_seq m = flight_seq f /\ msg_index m = flight_through f.
Definition receipt_log c (trace replies : list message_t) :=
  forall i, node i -> matched (c_replication c) i = 0 \/
    exists f r m, In r trace /\ request c i f r /\
      In m replies /\ msg_term m = term c /\ matching_reply i f m /\
      matched (c_replication c) i = msg_index m /\ 0 < msg_seq m.

Lemma reuse_receipt c d trace replies extra m i :
  receipt_log c trace replies -> c_opt d = c_opt c -> c_hard d = c_hard c -> node i ->
  matched (c_replication d) i = matched (c_replication c) i ->
  matched (c_replication d) i = 0 \/
    exists f r a, In r (extra ++ trace) /\ request d i f r /\
      In a (m :: replies) /\ msg_term a = term d /\ matching_reply i f a /\
      matched (c_replication d) i = msg_index a /\ 0 < msg_seq a.
Proof.
  intros H Opt Hard I Same. rewrite Same.
  unfold term,request. rewrite Opt,Hard.
  destruct (H i I) as [|[f [r [a [Old [Req [Mem Info]]]]]]];[now left|].
  right. exists f,r,a. split;[apply in_or_app;now right|].
  split;[exact Req|]. split;[now right|exact Info].
Qed.

Theorem ResponseHistory c m o trace replies :
  retained c -> rep_ok (c_replication c) -> pipeline c -> node (msg_from m) ->
  msg_term m = term c ->
  live_requests c trace -> receipt_log c trace replies ->
  let '(d,q) := src_core_response c m o in
  exists sent, out_sends q = out_sends o ++ sent /\
    live_requests d (sent ++ trace) /\ receipt_log d (sent ++ trace) (m :: replies).
Proof.
  intros R W Pipe A T Old Ledger.
  destruct (ResponseSource _ _ o R W Pipe A T) as [Def Post].
  destruct (after_reply c m) as [z more]. destruct (src_core_response c m o) as [d q].
  destruct Post as [Change [Step [Sent New]]].
  set (b := set_c_replication c z) in *.
  set (ns := requested m more) in *.
  set (ms := packets b (c_serial b) ns) in *.
  pose proof (wire_frame _ _ _ _ _ Sent) as Frame.
  pose proof (wire_out _ _ _ _ _ Sent) as Out.
  assert (Opt : c_opt d = c_opt c) by (rewrite Frame;reflexivity).
  assert (Hard : c_hard d = c_hard c) by (rewrite Frame;reflexivity).
  exists ms. split;[now rewrite Out|]. split.
  - assert (B : retained b) by (now apply (same_storage c)).
    exact (PacketsSource b _ d q trace ns B (move_valid _ _ _ _ Change)
      (transition_history c trace z _ Old Change) Sent).
  - intros i I. pose proof (wire_matches _ _ _ _ _ Sent i I) as Same.
    change (matched (c_replication b) i) with (matched z i) in Same.
    destruct (Nat.eq_dec i (msg_from m)) as [->|Other].
    2: { apply (reuse_receipt _ _ _ _ _ _ i Ledger Opt Hard I).
         rewrite Same. unfold matched. now rewrite (move_others _ _ _ _ Change i I Other). }
    destruct Step as [Stable|[[f [Ack [[j [J F]] [Tag Check]]]] [Raise Rest]]].
    + apply (reuse_receipt _ _ _ _ _ _ _ Ledger Opt Hard I). exact (eq_trans Same Stable).
    + unfold Replication_AfterAck in Raise.
      destruct (Nat.ltb _ _) eqn:Increase.
      2: { apply (reuse_receipt _ _ _ _ _ _ _ Ledger Opt Hard I). exact (eq_trans Same Raise). }
      unfold Replication_Correlated in Check. rewrite !andb_true_iff,!Nat.eqb_eq in Check.
      specialize (Old _ j I J). cbn zeta in Old. rewrite <-F in Old.
      destruct Old as [Serial [_ [_ [r [Prior Req]]]]].
      right. exists f,r,m. split;[apply in_or_app;now right|].
      split;[unfold request;rewrite Opt,Hard;exact Req|].
      split;[now left|]. split;[unfold term;now rewrite Hard|].
      split;[unfold matching_reply;intuition congruence|].
      split;[exact (eq_trans Same Raise)|lia].
Qed.

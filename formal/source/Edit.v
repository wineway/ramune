Require Export Respond.

(* Observations of the circular buffer. Repeated updates to one slot are
   compared by their projections. No function extensionality is needed. *)
Record altered w z a p : Prop := {
  altered_depth : rep_depth z = rep_depth w;
  altered_peers : extent (rep_peers z) = extent (rep_peers w);
  altered_flights : rep_requests z = rep_requests w;
  altered_state : peer z a = p;
  altered_others : forall i, node i -> i <> a -> peer z i = peer w i
}.
Lemma alter_valid w z a p : altered w z a p -> rep_ok w -> bounded_peer w p -> rep_ok z.
Proof.
  intros [D E F P Q] [Depth Size Flight Valid] Bound.
  constructor;[now rewrite D|now rewrite E|now rewrite D,F|].
  intros i I. change (bounded_peer z (peer z i)).
  destruct (Nat.eq_dec i a) as [->|Other].
  - rewrite P. unfold bounded_peer. rewrite D. exact Bound.
  - rewrite Q by auto. unfold bounded_peer. rewrite D. now apply Valid.
Qed.
Lemma unaffected w z a p i j : altered w z a p -> node i -> i <> a ->
  packet_at z i j = packet_at w i j.
Proof.
  intros [D E F P Q] I N. unfold packet_at,flight_index. now rewrite F,D,Q.
Qed.

Definition acknowledged_peer w a j k :=
  let p := peer w a in
  mk_peer_state (Nat.max (matched w a) k) (peer_next p) (peer_previous_match p)
    ((peer_head p + j + 1) mod rep_depth w) (inflight_count w a - (j+1)).
Definition clipped_peer w a j first :=
  let p := peer w a in
  mk_peer_state (peer_match p) first (peer_previous_match p) (peer_head p) j.
Definition cleared_peer w a k :=
  let p := peer w a in mk_peer_state (peer_match p) k (peer_previous_match p) 0 0.

Lemma acknowledge_edit w a j k : node a ->
  altered w (advance_match w a j k) a (acknowledged_peer w a j k).
Proof.
  intro I. unfold advance_match,acknowledged_peer,matched,inflight_count. cbn beta zeta.
  constructor;try reflexivity.
  - rewrite !peer_change. reflexivity.
  - intros. rewrite !peer_same by auto. reflexivity.
Qed.
Lemma reject_edit w a j k : node a ->
  altered w (cancel_after w a j k) a (clipped_peer w a j k).
Proof.
  intro I. unfold cancel_after,clipped_peer. cbn beta zeta. constructor;try reflexivity.
  - rewrite !peer_change. reflexivity.
  - intros. rewrite !peer_same by auto. reflexivity.
Qed.
Lemma reset_edit w a k : node a ->
  altered w (reposition w a k) a (cleared_peer w a k).
Proof.
  intro I. unfold reposition,cancel_all,cleared_peer,inflight_count. cbn beta zeta.
  constructor;try reflexivity.
  - rewrite !peer_change. reflexivity.
  - intros. rewrite !peer_same by auto. reflexivity.
Qed.

Lemma shifted_slot w z a j k n : altered w z a (acknowledged_peer w a j k) ->
  packet_at z a n = packet_at w a (j + 1 + n).
Proof.
  intros [D E F P Q]. unfold packet_at,flight_index. rewrite F,D,P.
  cbn beta iota zeta delta [acknowledged_peer peer_head].
  rewrite Nat.Div0.add_mod_idemp_l.
  now replace (peer_head (peer w a) + j + 1 + n) with (peer_head (peer w a) + (j+1+n)) by lia.
Qed.

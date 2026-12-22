Require Export Advisory.
Require Import Cpp Masks Quorum Spec.
Local Opaque ids take_ids.

Definition update_peer w i p := set_rep_peers w (put (rep_peers w) (i-1) p).
Lemma peer_change w i p : peer (update_peer w i p) i = p.
Proof. apply get_put. Qed.
Lemma peer_same w i p j : node i -> node j -> j <> i ->
  peer (update_peer w i p) j = peer w j.
Proof. unfold node. intros. apply get_other. lia. Qed.
Lemma packet_same w i p j n : node i -> node j -> j <> i ->
  packet_at (update_peer w i p) j n = packet_at w j n.
Proof. intros. unfold packet_at,flight_index. rewrite peer_same by auto. reflexivity. Qed.

Definition bounded_peer w p :=
  peer_head p < rep_depth w /\ peer_count p <= rep_depth w /\ 0 < peer_next p.
Lemma peer_valid w i p : rep_ok w -> node i -> bounded_peer w p -> rep_ok (update_peer w i p).
Proof.
  intros [D E F P] I B. constructor;[exact D|exact E|exact F|].
  intros j J. change (bounded_peer w (peer (update_peer w i p) j)).
  destruct (Nat.eq_dec j i) as [->|Other];[now rewrite peer_change|].
  rewrite peer_same by auto. apply P;auto.
Qed.
Lemma peer_defined w i : rep_ok w -> node i -> req_replication_window_peer w i.
Proof.
  intros [_ E _ _] I. unfold node in I. unfold req_replication_window_peer. rewrite E. lia.
Qed.

Theorem AddLearnerSource w i : rep_ok w -> node i ->
  let z := src_replication_window_add_learner w i in
  req_replication_window_add_learner w i /\ rep_ok z /\
  peer z i = empty_peer_state /\ forall j, node j -> j <> i ->
    peer z j = peer w j /\ forall n, packet_at z j n = packet_at w j n.
Proof.
  intros W I z. pose proof (peer_defined w i W I) as [A B].
  split;[repeat split; assumption|].
  unfold z. change (src_replication_window_add_learner w i) with (update_peer w i empty_peer_state).
  split.
  - apply peer_valid;auto. pose proof (depth_range w W).
    unfold bounded_peer. cbn. lia.
  - rewrite peer_change. split;[reflexivity|].
    intros. split;[apply peer_same|intro;apply packet_same];auto.
Qed.

Definition clear_peers w := set_rep_peers w (alloc (extent (rep_peers w)) empty_peer_state).
Definition start_peer k w i := update_peer w i (set_peer_next (peer w i) (k+1)).
Definition check_peer k w i :=
  k + 1 <= max_serial /\ req_replication_window_peer w i /\
  1 <= i /\ i-1 < extent (rep_peers w) /\ req_replication_window_peer (start_peer k w i) i.

Lemma starting k ns w : k <= log_limit -> rep_ok w -> Forall node ns ->
  let z := fold_left (start_peer k) ns w in
  fold_safe (start_peer k) (check_peer k) ns w /\
  rep_ok z /\ forall i, node i ->
  peer z i = if in_dec Nat.eq_dec i ns then set_peer_next (peer w i) (k+1) else peer w i.
Proof.
  intros K. revert w. induction ns as [|i ns IH];intros w W N; cbn [fold_left].
  - split;[exact I|]. split;auto.
  - inversion N as [|? ? I T];subst.
    pose proof (live_peer w W i I) as [H [C _]].
    assert (A : rep_ok (start_peer k w i)).
    { apply peer_valid;auto. split;[exact H|]. split;[exact C|]. change (0 < k+1). lia. }
    destruct (IH _ A T) as [Def [Z P]].
    split.
    + split;[|assumption]. pose proof (peer_defined _ _ W I) as F. unfold check_peer.
      split;[pose proof machine_bounds;lia|].
      split;[exact F|]. split;[apply F|]. split;[apply F|]. now apply peer_defined.
    + split;[auto|]. intros j J. rewrite P by auto.
      destruct (in_dec Nat.eq_dec j (i::ns)) as [InAll|Out],
        (in_dec Nat.eq_dec j ns) as [There|Absent];unfold start_peer.
      * destruct (Nat.eq_dec j i) as [->|Other];[rewrite peer_change|rewrite peer_same by auto];reflexivity.
      * destruct InAll as [<-|T'];[apply peer_change|contradiction].
      * exfalso;apply Out;now right.
      * apply peer_same;auto. intro E. apply Out. left;auto.
Qed.

Theorem BeginTermSource w m k : rep_ok w -> word m -> k <= log_limit ->
  let z := src_replication_window_begin_term w m (mk_log_index k) in
  req_replication_window_begin_term w m (mk_log_index k) /\ rep_ok z /\
  forall i, node i ->
    peer z i = if in_dec Nat.eq_dec i (take_ids m)
      then mk_peer_state 0 (k+1) 0 0 0 else empty_peer_state.
Proof.
  intros W M K z.
  assert (A : rep_ok (clear_peers w)).
  { destruct W as [D E F P]. constructor;[exact D|exact E|exact F|].
    intros. change (0 < rep_depth w /\ 0 <= rep_depth w /\ 0 < 1). lia. }
  assert (N : Forall node (take_ids m)).
  { apply Forall_forall. intros i H. rewrite (proj2 (proj2 (take_spec _ M))),ids_spec in H. tauto. }
  destruct (starting k _ _ K A N) as [Def [Z P]].
  split;[split;[exact M|exact Def]|]. split;[exact Z|exact P].
Qed.

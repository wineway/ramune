Require Export Bounds.

Definition peer w i := cell (rep_peers w) (i - 1).
Definition flight_index w i j :=
  (i - 1) * rep_depth w + (peer_head (peer w i) + j) mod rep_depth w.
Definition packet_at w i j := cell (rep_requests w) (flight_index w i j).
Definition cursor w i := peer_next (peer w i).
Definition matched w i := peer_match (peer w i).
Definition inflight_count w i := peer_count (peer w i).
Definition sent w i seq through := src_replication_window_sent w i seq (mk_log_index through).

Record rep_ok (w : replication_window_t) : Prop := {
  depth_range : 0 < rep_depth w <= 1024;
  peer_extent : extent (rep_peers w) = 64;
  flight_extent : extent (rep_requests w) = rep_depth w * 64;
  live_peer : forall i, node i ->
    peer_head (peer w i) < rep_depth w /\ inflight_count w i <= rep_depth w /\ 0 < cursor w i
}.

Lemma storage_bound w i j : rep_ok w -> node i ->
  (i-1) * rep_depth w <= max_serial /\
  (i-1) * rep_depth w + j mod rep_depth w <= max_serial /\
  (i-1) * rep_depth w + j mod rep_depth w < extent (rep_requests w).
Proof.
  intros [D E F P] I. unfold node in I. rewrite F.
  pose proof (Nat.mod_upper_bound j (rep_depth w) ltac:(lia)).
  pose proof (Nat.mul_le_mono_r (i-1) 63 (rep_depth w) ltac:(lia)).
  pose proof machine_bounds. lia.
Qed.

Lemma flight_disjoint w i j a b : rep_ok w -> node i -> node j -> j <> i ->
  flight_index w j b <> flight_index w i a.
Proof.
  intros W I J Diff. unfold node in *. unfold flight_index.
  pose proof (depth_range w W).
  pose proof (Nat.mod_upper_bound (peer_head (peer w i) + a) (rep_depth w) ltac:(lia)).
  pose proof (Nat.mod_upper_bound (peer_head (peer w j) + b) (rep_depth w) ltac:(lia)).
  destruct (lt_dec i j).
  - pose proof (Nat.mul_le_mono_r i (j-1) (rep_depth w) ltac:(lia)). nia.
  - pose proof (Nat.mul_le_mono_r j (i-1) (rep_depth w) ltac:(lia)). nia.
Qed.

Lemma flight_unique w i j a : rep_ok w -> node i -> j < a -> a < rep_depth w ->
  flight_index w i j <> flight_index w i a.
Proof.
  intros W I J A. pose proof (live_peer w W i I). unfold flight_index.
  rewrite !wrap by lia. destruct (Nat.ltb_spec (peer_head (peer w i) + j) (rep_depth w)),
    (Nat.ltb_spec (peer_head (peer w i) + a) (rep_depth w)); lia.
Qed.

Lemma send_defined w i seq k :
  rep_ok w -> node i -> inflight_count w i < rep_depth w -> k < log_limit ->
  req_replication_window_sent w i seq (mk_log_index k).
Proof.
  intros W I Room K. pose proof (live_peer _ W i I) as Peer.
  pose proof (storage_bound w i (peer_head (peer w i) + inflight_count w i) W I) as Addresses.
  pose proof (depth_range _ W). pose proof machine_bounds.
  unfold req_replication_window_sent, req_replication_window_inflight.
  cbn [set_rep_peers set_rep_requests rep_peers rep_depth rep_requests idx_value].
  unfold inflight_count, peer in *. unfold node in I.
  rewrite !extent_put, (peer_extent w W), Nat.ltb_lt.
  repeat apply conj; lia.
Qed.

Definition advanced_peer (p : peer_state_t) k :=
  set_peer_next (set_peer_count p (S (peer_count p))) (k + 1).

Lemma sent_peer w i seq k :
  peer (sent w i seq k) i = advanced_peer (peer w i) k.
Proof.
  unfold peer, sent, src_replication_window_sent.
  cbn [set_rep_requests set_rep_peers rep_peers]. rewrite !get_put. reflexivity.
Qed.

Lemma sent_other w i seq k j : node i -> node j -> j <> i ->
  peer (sent w i seq k) j = peer w j.
Proof.
  intros I J Diff. unfold node in *. unfold peer, sent, src_replication_window_sent.
  cbn [set_rep_requests set_rep_peers rep_peers]. rewrite !get_other by lia. reflexivity.
Qed.

Lemma sent_index w i seq k j n : node i -> node j ->
  flight_index (sent w i seq k) j n = flight_index w j n.
Proof.
  intros I J. unfold flight_index.
  destruct (Nat.eq_dec j i) as [->|D].
  - rewrite sent_peer. reflexivity.
  - rewrite sent_other by auto. reflexivity.
Qed.

Lemma send_valid w i seq k : rep_ok w -> node i -> inflight_count w i < rep_depth w ->
  rep_ok (sent w i seq k).
Proof.
  intros W I Room. constructor.
  - exact (depth_range _ W).
  - exact (peer_extent _ W).
  - exact (flight_extent _ W).
  - intros j J. pose proof (live_peer _ W j J) as Old.
    unfold inflight_count, cursor in *. change (rep_depth (sent w i seq k)) with (rep_depth w).
    destruct (Nat.eq_dec j i) as [->|D].
    + rewrite sent_peer. cbn [advanced_peer set_peer_next set_peer_count peer_count peer_next peer_head].
      lia.
    + rewrite sent_other by auto. exact Old.
Qed.

Theorem WindowSent w i seq k :
  rep_ok w -> node i -> inflight_count w i < rep_depth w -> k < log_limit ->
  let d := sent w i seq k in
  req_replication_window_sent w i seq (mk_log_index k) /\ rep_ok d /\
  cursor d i = k + 1 /\ inflight_count d i = S (inflight_count w i) /\
  packet_at d i (inflight_count w i) = mk_flight seq (cursor w i) k /\
  (forall j, node j -> matched d j = matched w j) /\
  (forall j, node j -> j <> i -> peer d j = peer w j) /\
  forall j a, node j -> a < inflight_count w j -> packet_at d j a = packet_at w j a.
Proof.
  intros W I Space K. cbn zeta.
  split; [now apply send_defined|]. split; [now apply send_valid|].
  split; [unfold cursor; rewrite sent_peer; reflexivity|].
  split; [unfold inflight_count; rewrite sent_peer; reflexivity|].
  split.
  - unfold packet_at. rewrite sent_index by auto. apply get_put.
  - split.
    + intros j J. unfold matched. destruct (Nat.eq_dec j i) as [->|D].
      * rewrite sent_peer. reflexivity.
      * now rewrite sent_other.
    + split; [intros; apply sent_other;auto|].
      intros j a J A. unfold packet_at. rewrite sent_index by auto. apply get_other.
      change (flight_index w j a <> flight_index w i (inflight_count w i)).
      destruct (Nat.eq_dec j i) as [->|D]; [apply flight_unique|apply flight_disjoint]; auto.
Qed.

Require Export Window.
Require Import Cpp Quorum Masks.

Definition ready_to_send c i :=
  src_replication_window_can_send (c_replication c) i (mk_log_index (c_last c)).
Definition send_next c i := cursor (c_replication c) i.
Definition slice c first :=
  map (contents c) (seq first (Nat.min (opt_batch (c_opt c)) (c_last c + 1 - first))).

(* One packet selected from the log at the beginning of the broadcast.
   A lagging recipient can receive a snapshot or old entries. At the tip,
   an empty append probes for durable evidence without yet creating it. *)
Definition outgoing c i tag :=
  let cfg := c_opt c in
  let next := send_next c i in
  let start := src_core_start c in
  if next <=? start then
    mk_message (opt_group cfg) (opt_self cfg) i rpc_install (hard_term (c_hard c))
      tag start (snap_term (or_default (c_base c) empty_snapshot)) (c_commit c) [] (c_base c)
  else
    mk_message (opt_group cfg) (opt_self cfg) i rpc_append (hard_term (c_hard c))
      tag (next - 1) (src_core_term_at c (next - 1)) (c_commit c) (slice c next) None.

Definition endpoint m := msg_index m + length (msg_batch m).
Definition with_flights c serial window := set_c_replication (set_c_serial c serial) window.
Definition emitted c i :=
  let tag := S (c_serial c) in
  with_flights c tag (sent (c_replication c) i tag (endpoint (outgoing c i tag))).
Definition send_one c i o :=
  if ready_to_send c i then
    (emitted c i, set_out_sends o (out_sends o ++ [outgoing c i (S (c_serial c))]))
  else (c, o).

Lemma ready_bounds c i :
  rep_ok (c_replication c) -> node i -> ready_to_send c i = true ->
  inflight_count (c_replication c) i < rep_depth (c_replication c) /\
  0 < send_next c i <= c_last c + 1.
Proof.
  intros W I Send. unfold ready_to_send, src_replication_window_can_send in Send.
  cbn [idx_value] in Send. cbn zeta in Send.
  rewrite !andb_true_iff, orb_true_iff, Nat.ltb_lt in Send.
  rewrite !andb_true_iff, Nat.eqb_eq, Nat.leb_le in Send.
  pose proof (live_peer _ W i I). unfold send_next, inflight_count, cursor, peer in *. lia.
Qed.

Lemma sliced c n : retained c -> src_core_start c < n -> n <= c_last c + 1 ->
  src_core_view c n (opt_batch (c_opt c)) = slice c n /\
  n - 1 + length (slice c n) <= c_last c.
Proof.
  intros R A N. unfold slice. split.
  - destruct (le_dec n (c_last c)).
    + destruct (CoreView c n (opt_batch (c_opt c)) R A l)
        as [_ [_ [_ [Exact [_ Values]]]]].
      rewrite (reflects_exact _ _ _ Values), Exact by lia.
      replace (c_last c + 1 - n) with (c_last c - n + 1) by lia. reflexivity.
    + unfold src_core_view. rewrite (proj2 (Nat.ltb_lt _ _) ltac:(exact (not_le _ _ n0))).
      rewrite orb_true_r. replace (c_last c + 1 - n) with 0 by lia.
      rewrite Nat.min_0_r. reflexivity.
  - rewrite length_map, length_seq. lia.
Qed.

Lemma outgoing_fields c i tag :
  msg_to (outgoing c i tag) = i /\ msg_seq (outgoing c i tag) = tag /\
  msg_term (outgoing c i tag) = hard_term (c_hard c) /\
  msg_commit (outgoing c i tag) = c_commit c.
Proof. unfold outgoing. cbn zeta. destruct (Nat.leb _ _); repeat split; reflexivity. Qed.

Lemma endpoint_bound c i tag : retained c -> rep_ok (c_replication c) -> node i ->
  ready_to_send c i = true -> endpoint (outgoing c i tag) <= c_last c.
Proof.
  intros R W I H. destruct (ready_bounds _ _ W I H) as [_ [A B]].
  unfold endpoint, outgoing. cbn zeta.
  destruct (Nat.leb_spec0 (send_next c i) (src_core_start c)).
  - cbn [msg_index msg_batch length]. rewrite Nat.add_0_r. exact (live_range _ R).
  - exact (proj2 (sliced c (send_next c i) R ltac:(lia) B)).
Qed.

Lemma retained_serial c n : retained c -> retained (set_c_serial c n).
Proof. intros [R A B C D E]. constructor; auto. Qed.

Lemma retained_flights c n w : retained c -> retained (with_flights c n w).
Proof. intros [R A B C D E]. constructor; auto. Qed.

Lemma replicate_defined c i o : retained c -> rep_ok (c_replication c) -> node i ->
  req_core_replicate c i false o.
Proof.
  intros R W I. pose proof (top_range _ R) as Range.
  pose proof (proj2 machine_bounds). pose proof (peer_extent _ W) as P.
  unfold req_core_replicate. cbn beta iota zeta.
  split.
  - unfold req_replication_window_can_send. cbn [idx_value]. rewrite P. unfold node in I. lia.
  - fold (ready_to_send c i). destruct (ready_to_send c i) eqn:T; [|exact Logic.I].
    destruct (ready_bounds _ _ W I T) as [Space [Low High]].
    split; [unfold req_replication_window_next; rewrite P; unfold node in I; lia|].
    split; [apply start_defined|]. split; [exact Logic.I|].
    change (src_replication_window_next (c_replication c) i) with (send_next c i).
    destruct (Nat.leb_spec0 (send_next c i) (src_core_start c)) as [Snap|Normal].
    + split; [apply start_defined|].
      split.
      * change (present (c_base c) = true).
        unfold src_core_start in Snap. destruct (present (c_base c)); auto; lia.
      * split; [apply start_defined|]. split; [|exact Logic.I].
        apply send_defined; [exact W|exact I|exact Space|]. cbn [idx_value].
        change (src_core_start c < log_limit). pose proof (live_range _ R). lia.
    + split; [lia|]. split; [apply term_defined, retained_serial; auto|].
      split; [apply view_defined, retained_serial; auto|].
      destruct (sliced c (send_next c i) R ltac:(lia) High) as [View End].
      rewrite <- View in End.
      split.
      * change (send_next c i - 1 + length (src_core_view c (send_next c i)
          (opt_batch (c_opt c))) <= max_serial). lia.
      * split; [|exact Logic.I]. apply send_defined; [exact W|exact I|exact Space|].
        change (send_next c i - 1 + length (src_core_view c (send_next c i)
          (opt_batch (c_opt c))) < log_limit). lia.
Qed.

Theorem ReplicateSource c i o : retained c -> rep_ok (c_replication c) -> node i ->
  req_core_replicate c i false o /\ src_core_replicate c i false o = send_one c i o.
Proof.
  intros R W I. split; [now apply replicate_defined|].
  unfold src_core_replicate, send_one. cbn beta zeta iota. fold (ready_to_send c i).
  destruct (ready_to_send c i) eqn:T; [|reflexivity].
  destruct (ready_bounds _ _ W I T) as [Space [Low High]].
  change (src_replication_window_next (c_replication c) i) with (send_next c i).
  unfold emitted, outgoing. cbn zeta.
  destruct (Nat.leb_spec0 (send_next c i) (src_core_start c)).
  - unfold endpoint. cbn [msg_index msg_batch length]. rewrite Nat.add_0_r. reflexivity.
  - rewrite <- (proj1 (sliced c (send_next c i) R ltac:(lia) High)). reflexivity.
Qed.

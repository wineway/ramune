Require Export Draining.

Definition reopen c := set_c_barrier c empty_write_barrier.
Definition active_write c := gate_request (c_barrier c).
Definition unblocked c o := release_out (c_barrier c) o.

Lemma open_after_release c : open_gate (reopen c).
Proof. reflexivity. Qed.

Definition ballot_release c o :=
  if c_state c =? phase_candidate
  then src_core_count_vote (reopen c) (opt_self (c_opt c)) (unblocked c o)
  else (reopen c, unblocked c o).

Theorem HardRelease c o :
  closed_gate c -> pending_or_empty (c_barrier c) -> io_type (active_write c) = operation_hard ->
  (c_state c = phase_candidate ->
    req_core_count_vote (reopen c) (opt_self (c_opt c)) (unblocked c o)) ->
  req_core_release_barrier c o /\ src_core_release_barrier c o = ballot_release c o.
Proof.
  intros Mode Reply TypeOf Count.
  destruct (ReleaseSource (c_barrier c) o Mode Reply) as [Def [Release _]].
  unfold req_core_release_barrier,src_core_release_barrier.
  rewrite Release. cbn beta iota zeta. fold (active_write c) (reopen c) (unblocked c o).
  rewrite TypeOf. cbn [operation_hard].
  change (c_state (reopen c)) with (c_state c).
  change (c_opt (reopen c)) with (c_opt c).
  unfold ballot_release. destruct (Nat.eqb_spec (c_state c) phase_candidate).
  - split; [split;auto|]. destruct (src_core_count_vote _ _ _);reflexivity.
  - split;[split;auto|reflexivity].
Qed.

Definition installed_tail c := set_c_durable (reopen c) (c_last c).
Definition append_release c o :=
  let d := installed_tail c in
  let q := unblocked c o in
  if c_state c =? phase_leader then (set_c_resend d true,q)
  else if eligible_ack c (c_last c) then (d,send q (ack_at c (c_last c))) else (d,q).

Lemma installed_ack c o :
  let d := installed_tail c in let q := unblocked c o in let s := metadata c (c_last c) in
  (if (slot_ack_term s =? hard_term (c_hard c)) && (slot_sender s =? c_leader c)
   then let '(b,r) := src_core_acknowledge d (slot_sender s) (slot_ack s) (c_last c) q in (b,r)
   else (d,q)) =
  (if eligible_ack c (c_last c) then (d,send q (ack_at c (c_last c))) else (d,q)).
Proof.
  intros d q s.
  rewrite (proj2 (AcknowledgeSource d (slot_sender s) (slot_ack s) (c_last c) q (le_n _))).
  unfold eligible_ack,ack_at. fold s. cbn zeta.
  destruct (Nat.eqb_spec (slot_sender s) (c_leader c)) as [To|Diff].
  - rewrite To. destruct (truth (slot_ack s)), (slot_ack_term s =? hard_term (c_hard c));reflexivity.
  - now rewrite !andb_false_r.
Qed.

Theorem AppendRelease c o :
  closed_gate c -> pending_or_empty (c_barrier c) ->
  (io_type (active_write c) = operation_append \/ io_type (active_write c) = operation_replace) ->
  retained c -> 0 < c_last c ->
  req_core_release_barrier c o /\ src_core_release_barrier c o = append_release c o.
Proof.
  intros Mode Reply TypeOf Log Positive.
  destruct (ReleaseSource (c_barrier c) o Mode Reply) as [Def [Release _]].
  pose proof (valid_ring _ Log) as Ring.
  pose proof (offset_defined _ _ Ring Positive) as Defined.
  assert (Bound : offset (c_log c) (c_last c) < extent (ring_slots (c_log c))) by
    (rewrite (slots_size _ Ring); apply offset_lt;auto).
  pose proof (installed_ack c o) as Ack.
  unfold req_core_release_barrier,src_core_release_barrier.
  rewrite Release. cbn beta iota zeta. fold (active_write c) (reopen c) (unblocked c o).
  destruct TypeOf as [-> | ->]; cbn [operation_append operation_replace];
    change (c_last (reopen c)) with (c_last c);
    fold (installed_tail c); change (c_state (installed_tail c)) with (c_state c);
    unfold append_release; cbn zeta;
    split; [|destruct (c_state c =? phase_leader); [reflexivity|exact Ack] | |
            destruct (c_state c =? phase_leader); [reflexivity|exact Ack]].
  all: split;[exact Def|];split;[exact Defined|];split;[exact Bound|];
    destruct (Nat.eqb _ phase_leader);[exact I|];split;[exact Bound|];
    split;[intro;exact Bound|];destruct (andb _ _);[|exact I];split;[exact Bound|];
    split;[exact Bound|];apply AcknowledgeSource; apply le_n.
Qed.

Theorem PublishRelease c o :
  closed_gate c -> pending_or_empty (c_barrier c) -> io_type (active_write c) = operation_publish ->
  req_core_release_barrier c o /\
  src_core_release_barrier c o =
    (set_c_base (reopen c) (io_checkpoint (active_write c)),unblocked c o).
Proof.
  intros Mode Reply TypeOf.
  destruct (ReleaseSource (c_barrier c) o Mode Reply) as [Def [Release _]].
  unfold req_core_release_barrier,src_core_release_barrier.
  rewrite Release. cbn beta iota zeta. fold (active_write c).
  rewrite TypeOf. split;[split;[exact Def|exact I]|reflexivity].
Qed.

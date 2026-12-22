Require Export Queries.

(* A view emitted earlier in step must still denote exactly the same range
   on return. The mirror supports every range with at most batch entries. *)
Definition borrowed c first xs :=
  xs = [] \/ (src_core_start c < first /\
    first + length xs <= c_last c + 1 /\ length xs <= opt_batch (c_opt c) /\
    reflects c first xs).
Definition message_view c m := borrowed c (S (msg_index m)) (msg_batch m).
Definition journal_view c w := borrowed c (tkt_first (io_id w)) (io_batch w).
Definition buffers c q := Forall (message_view c) (out_sends q) /\ journal_view c (out_io q).
Definition independent q := Forall (fun m => msg_batch m = []) (out_sends q) /\ io_batch (out_io q) = [].

Theorem BorrowedView c first xs : retained c -> borrowed c first xs ->
  xs <> [] -> req_core_view c first (length xs) /\ src_core_view c first (length xs) = xs.
Proof.
  intros R [Empty|[Start [End [Size View]]]] Nonempty;[contradiction|].
  split;[apply view_defined;exact R|].
  assert (Positive : 0 < length xs) by (destruct xs;[contradiction|apply Nat.lt_0_succ]).
  rewrite (ViewExact _ _ _ R Start Positive End Size). symmetry;now apply reflects_exact.
Qed.

Lemma independent_empty : independent empty_effects.
Proof. split;[constructor|reflexivity]. Qed.

Lemma independent_send q m : independent q -> msg_batch m = [] -> independent (send q m).
Proof.
  intros [Ms Io] E. split;[|exact Io]. cbn [send set_out_sends out_sends].
  apply Forall_app. split;[exact Ms|constructor;[exact E|constructor]].
Qed.

Lemma buffer_free c o : independent o -> buffers c o.
Proof.
  intros [Ms Io]. split;[|left;exact Io].
  rewrite Forall_forall in *. intros m M;left;apply Ms;exact M.
Qed.

Lemma independent_release c o : pending_or_empty (c_barrier c) -> independent o ->
  independent (release_out (c_barrier c) o).
Proof.
  intros Reply Free. unfold release_out. destruct (truth _);[|exact Free].
  apply independent_send;[assumption|].
  destruct Reply as [E|[_ [E _]]];[rewrite E;reflexivity|exact E].
Qed.

Lemma maps_reflect c i n : reflects c i (map (contents c) (seq i n)).
Proof.
  intros j J. rewrite length_map,length_seq in J.
  rewrite nth_error_map,nth_error_seq,(proj2 (Nat.ltb_lt _ _) J);reflexivity.
Qed.

Lemma outgoing_view c i tag : message_view c (outgoing c i tag).
Proof.
  unfold outgoing. destruct (Nat.leb _ _) eqn:Snap;[left;reflexivity|].
  apply Nat.leb_gt in Snap. unfold message_view, slice.
  cbn [msg_index msg_batch]. set (k := send_next c i) in *.
  replace (S (k-1)) with k by lia.
  destruct (le_dec k (c_last c + 1)) as [Within|Beyond].
  - right. rewrite length_map,length_seq. split;[assumption|].
    split;[lia|split;[apply Nat.le_min_l|apply maps_reflect]].
  - left. replace (c_last c + 1 - k) with 0 by lia. now rewrite Nat.min_0_r.
Qed.

Lemma packet_views c n ns : Forall (message_view c) (packets c n ns).
Proof.
  revert n. induction ns as [|i ns IH];intro n;[constructor|].
  cbn [packets]. destruct (ready_to_send c i);[constructor;[apply outgoing_view|apply IH]|apply IH].
Qed.

Lemma transmitted_buffers c o n ns d q :
  transmitted c o (packets c n ns) d q -> buffers c o -> buffers d q.
Proof.
  intros Wire [Ms Io]. rewrite (wire_out _ _ _ _ _ Wire),(wire_frame _ _ _ _ _ Wire).
  split;[|exact Io]. cbn [set_out_sends out_sends].
  apply Forall_app;split;[exact Ms|exact (packet_views c n ns)].
Qed.

Lemma buffers_send c o m : buffers c o -> msg_batch m = [] -> buffers c (send o m).
Proof.
  intros [Ms Io] E. split;[|exact Io]. cbn [send set_out_sends out_sends].
  apply Forall_app;split;[exact Ms|constructor;[left;exact E|constructor]].
Qed.

Lemma pulse_buffers c o ns d q : pulse_path c o ns d q -> buffers c o -> buffers d q.
Proof.
  intro H. induction H as [|c o i ns d u z q b v Tr Mat Wire More IH];intro Valid;[exact Valid|].
  apply IH. pose proof (transmitted_buffers _ _ _ _ _ _ Wire Valid) as Sent.
  assert (Second : buffers d v).
  { unfold v. destruct (idle_heartbeat _ _);[apply buffers_send;[exact Sent|reflexivity]|exact Sent]. }
  unfold retry_probe. destruct (need_probe _ _);[apply buffers_send;[exact Second|reflexivity]|exact Second].
Qed.

Lemma learner_buffers c o ns d q : learner_path c o ns d q -> buffers c o -> buffers d q.
Proof.
  intro H. induction H as [|c o i ns d u z q b Peer Wire More IH];intro Valid;[exact Valid|].
  apply IH. exact (transmitted_buffers _ _ _ _ _ _ Wire Valid).
Qed.

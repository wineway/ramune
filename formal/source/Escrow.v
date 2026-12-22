Require Export LocalLog.
Local Opaque ids Quorum.

(* The vote or probe may wait through both draining and hard-state I/O.
   State the guarantee at release, including arbitrary intervening activity. *)
Definition reply_on_disk s c xs :=
  gate_reply (c_barrier c) = empty_message \/
  (owed (gate_reply (c_barrier c)) /\
   forall z, coherent z -> future s z ->
    stable_hard z (here c) = c_hard c -> local_disk z (here c) = xs ->
    certified z (gate_reply (c_barrier c))).

Inductive escrow (s : world) c xs : Prop :=
| clear_gate :
    open_gate c -> gate_reply (c_barrier c) = empty_message -> escrow s c xs
| draining_gate :
    draining c -> reply_on_disk s c xs -> escrow s c xs
| vote_gate :
    closed_gate c -> io_type (active_write c) = operation_hard ->
    reply_on_disk s c xs -> escrow s c xs
| batch_gate :
    closed_gate c -> (io_type (active_write c) = operation_append \/
                       io_type (active_write c) = operation_replace) ->
    c_durable c < c_last c -> gate_reply (c_barrier c) = empty_message -> escrow s c xs
| transfer_gate snap tag :
    closed_gate c -> io_type (active_write c) = operation_install ->
    io_checkpoint (active_write c) = Some snap ->
    restorable c snap (io_retain_suffix (active_write c)) ->
    c_state c = phase_follower -> c_leader c <> 0 ->
    gate_reply (c_barrier c) = ack c (c_leader c) tag (snap_index snap) -> escrow s c xs
| checkpoint_gate snap :
    closed_gate c -> io_type (active_write c) = operation_publish ->
    io_checkpoint (active_write c) = Some snap -> checked_image c snap = false ->
    gate_reply (c_barrier c) = empty_message -> escrow s c xs.

Lemma future_trans s z f : future s z -> future z f -> future s f.
Proof.
  intros [P X] [Q Y];constructor;[exact (onward_trans _ _ _ P Q)|exact (incl_tran X Y)].
Qed.
Lemma later_reply s z c xs : future s z -> reply_on_disk s c xs -> reply_on_disk z c xs.
Proof.
  intros F [Empty|[A Proof]];[now left|]. right;split;[exact A|].
  intros u C G;apply Proof;[exact C|exact (future_trans _ _ _ F G)].
Qed.
Lemma later_escrow s z c xs : future s z -> escrow s c xs -> escrow z c xs.
Proof.
  intros F E. destruct E;[now apply clear_gate|apply draining_gate|apply vote_gate|
    now apply batch_gate|eapply transfer_gate|eapply checkpoint_gate];
    eauto using later_reply.
Qed.
Lemma escrow_mode s c xs : escrow s c xs -> known_gate c.
Proof. intros E. destruct E;unfold known_gate;auto. Qed.
Lemma escrow_blank s c xs : escrow s c xs -> open_gate c -> gate_reply (c_barrier c) = empty_message.
Proof. intros E O. destruct E;try assumption;unfold open_gate,draining,closed_gate,gate_phase_open,WriteGate_Draining,WriteGate_Submitted,operation_hard,operation_install in *;congruence. Qed.
Lemma escrow_drain s c xs : escrow s c xs -> draining c -> reply_on_disk s c xs.
Proof. intros E O. destruct E;try assumption;unfold open_gate,draining,closed_gate,gate_phase_open,WriteGate_Draining,WriteGate_Submitted,operation_hard,operation_install in *;congruence. Qed.
Lemma escrow_hard s c xs : escrow s c xs -> closed_gate c ->
  io_type (active_write c) = operation_hard -> reply_on_disk s c xs.
Proof.
  intros E Gate Hard. destruct E;try assumption;try (left;assumption);
    unfold open_gate,draining,closed_gate,gate_phase_open,WriteGate_Draining,WriteGate_Submitted,operation_hard,operation_install in *;congruence.
Qed.
Lemma escrow_known s c xs :
  escrow s c xs -> closed_gate c -> pending_or_empty (c_barrier c) /\ submitted_kind c.
Proof.
  intros E Gate. destruct E;try solve [exfalso;apply (no_queue _ Gate);auto].
  - split;[|now apply hard_kind]. unfold reply_on_disk in *. unfold pending_or_empty;tauto.
  - split;[now left|apply tail_kind;[assumption|lia]].
  - split;[|eapply install_kind;eassumption].
    right. match goal with E:gate_reply _ = ack _ _ _ _ |- _ => rewrite E end.
    split;[assumption|split;reflexivity].
  - split;[now left|eapply publish_kind;eassumption].
Qed.

(* Executed and abort_read are the only local updates, besides
   notifications, permitted while an exclusive operation is outstanding. *)
Lemma held_frame s c d xs :
  escrow s c xs -> c_barrier d = c_barrier c -> c_opt d = c_opt c -> c_hard d = c_hard c ->
  c_last d = c_last c -> c_durable d = c_durable c -> c_base d = c_base c ->
  c_log d = c_log c -> c_applied c <= c_applied d ->
  (c_dispatched c = 0 -> c_dispatched d = 0) ->
  (closed_gate c -> c_state d = c_state c /\ c_leader d = c_leader c) ->
  escrow s d xs.
Proof.
  intros E B O H L D Base Log A Disp Role.
  assert (W : active_write d = active_write c) by (unfold active_write;now rewrite B).
  assert (Hard : term d = term c) by (unfold term;now rewrite H).
  assert (Start : src_core_start d = src_core_start c) by (rewrite !start_index,Base;reflexivity).
  assert (Read : forall k, src_core_term_at d k = src_core_term_at c k).
  { intro k. unfold src_core_term_at. now rewrite L,Start,Base,Log. }
  assert (Cfg : forall k, prefix_config d k = prefix_config c k).
  { intro k. unfold prefix_config,contents;now rewrite O,Base,Start,Log. }
  assert (Proof : reply_on_disk s c xs -> reply_on_disk s d xs)
    by (unfold reply_on_disk,here;now rewrite B,O,H).
  destruct E as [Gate Empty|Gate Held|Gate Kind Held|Gate Kind Full Empty|
    snap tag Gate Kind Data Ready Leader NZ Eq|snap Gate Kind Data Check Empty].
  - apply clear_gate;unfold open_gate;now rewrite B.
  - apply draining_gate;[unfold draining;now rewrite B|auto].
  - apply vote_gate;[unfold closed_gate;now rewrite B|now rewrite W|auto].
  - apply batch_gate;[unfold closed_gate;now rewrite B|now rewrite W|now rewrite D,L|now rewrite B].
  - destruct (Role Gate) as [State Owner].
    apply (transfer_gate _ _ _ snap tag);try (unfold closed_gate;now rewrite B);
      try (now rewrite W);try (now rewrite State);try (now rewrite Owner).
    + destruct Ready as [R Above Idle Stable Keep]. constructor.
      * apply (same_storage c);auto.
      * now rewrite Start.
      * auto.
      * now rewrite L,D.
      * rewrite W,L,Read,Cfg;exact Keep.
    + rewrite B,Eq,Owner. unfold ack,src_core_packet. now rewrite O,H.
  - apply (checkpoint_gate _ _ _ snap);try (unfold closed_gate;now rewrite B);try (now rewrite W).
    apply PublishBounds in Check. apply PublishBounds. rewrite Start,D,Read,O,Hard,Cfg.
    intuition lia.
Qed.

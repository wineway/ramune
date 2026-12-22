Require Export ReleaseStep.
Local Opaque ids Quorum identity.

(* This is the barrier substep. A successful exclusive completion calls
   write_barrier::release before the rest of release_barrier runs. The
   observer can be any function of the output transcript. For stale or
   failed callbacks even the full transcript is unchanged. Ordinary
   append notifications use DiskProjection instead. *)
Definition barrier_work c :=
  filter (fun i => truth (slot_length (metadata c i)))
    (seq (S (c_durable c)) (c_last c - c_durable c)).
Definition reply_code h m :=
  if truth (msg_to m) then
    if msg_type m =? rpc_voted then TBarrierGrant h else
    if msg_type m =? rpc_confirmed then TBarrierConfirm h else
    if msg_type m =? rpc_ack then TBarrierAck h else TBarrierRetry h
  else TBarrierQuiet h.

Definition gate_view (s : scene) c v w :=
  let active := io_id (active_write c) in
  let stable := stable_hard s (here c) in
  let saved := if existsb (ticket_eq active) (reached v) then identity active else 0 in
  barrier_state (gate_state (c_barrier c)) (length (barrier_work c))
    (identity active) saved (reply_code s (gate_reply (c_barrier c))) (stopped c)
    (hard_term stable) (hard_vote stable) (hard_term (c_hard c)) (hard_vote (c_hard c)) w.

Definition after_callback s c v t ok (audit : list message_t -> watch) :=
  if src_write_barrier_matches (c_barrier c) t && ok then
    let '(b,q,_) := src_write_barrier_release (c_barrier c) empty_effects in
    gate_view s (set_c_barrier c b) v (audit (out_sends q))
  else
    let '(d,q,_) := src_core_handle_persisted c (mk_persisted t ok) empty_effects in
    gate_view s d v (audit (out_sends q)).

Lemma empty_work c : no_tickets c -> barrier_work c = [].
Proof.
  intros Empty. apply (proj1 (length_zero_iff_nil _)).
  destruct (barrier_work c) as [|i tail] eqn:E;[reflexivity|].
  assert (Member : In i (barrier_work c)) by (rewrite E;now left).
  unfold barrier_work in Member. apply filter_In in Member as [I Active].
  apply in_seq in I. rewrite (proj1 (Empty i ltac:(lia))) in Active. discriminate.
Qed.

Lemma exclusive_test s c xs v t :
  registry s -> journal s c xs v ->
  (src_write_barrier_matches (c_barrier c) t = true <-> classify c t = Exclusive).
Proof.
  intros R J. rewrite current_exclusive. split;[|tauto]. intro Match. split;[|exact Match].
  apply exclusive_guard in Match as [Gate Id].
  pose proof (JournalRelation _ _ _ _ R J) as W.
  destruct (wal_exclusive _ _ _ W Gate) as [w [I Eq]].
  assert (Issued : In t (issued (mount s (c_opt c) v))).
  { rewrite Id,<-Eq. exact (in_map io_id _ w I). }
  destruct (wal_bounded _ _ _ W t Issued) as [Fresh Positive]. apply generation;split;[lia|exact Fresh].
Qed.

Lemma gate_stale (s : scene) c v t ok (audit : list message_t -> watch) :
  src_write_barrier_matches (c_barrier c) t = false -> classify c t = Stale ->
  TBarrierTicketOutcome s (gate_view s c v (audit [])) (after_callback s c v t ok audit)
    (identity t) ok.
Proof.
  intros No Kind. unfold after_callback. rewrite No,CallbackSource.
  unfold callback. rewrite Kind. cbn [andb].
  split;[intro;reflexivity|]. split.
  - intros [Mode [Same _]].
    change (identity t = identity (io_id (active_write c))) in Same.
    apply identity_injective in Same.
    rewrite (proj2 (exclusive_guard c t) (conj Mode Same)) in No;discriminate.
  - intros [E F]. change (closed_gate c) in E. change (open_gate c) in F.
    exfalso. exact (no_barrier _ (or_introl F) E).
Qed.

Lemma gate_error (s : scene) c v t (audit : list message_t -> watch) :
  src_write_barrier_matches (c_barrier c) t = true -> classify c t = Exclusive ->
  TBarrierTicketOutcome s (gate_view s c v (audit [])) (after_callback s c v t false audit)
    (identity t) false.
Proof.
  intros Yes Kind. unfold after_callback. rewrite Yes,CallbackSource.
  unfold callback. rewrite Kind. cbn [andb negb].
  destruct (exclusive_tag _ _ Kind) as [Gate Eq].
  split.
  - intros [N|N];exfalso;apply N;[exact Gate|rewrite Eq;reflexivity].
  - split;[intro;split;reflexivity|].
    intros [_ F]. change (open_gate c) in F. exfalso. exact (no_barrier _ (or_introl F) Gate).
Qed.
Lemma gate_success (s : world) c xs v t (audit : list message_t -> watch) :
  journal s c xs v -> escrow s c xs -> classify c t = Exclusive ->
  settled v -> In t (reached v) ->
  TBarrierTicketOutcome s (gate_view s c v (audit [])) (after_callback s c v t true audit)
    (identity t) true.
Proof.
  intros J E Kind Ready Arrival.
  destruct (delivered _ _ _ _ _ J Kind Ready Arrival) as [b [ys Delivered]].
  destruct (exclusive_tag _ _ Kind) as [Gate Eq].
  pose proof (proj1 (escrow_known _ _ _ E Gate)) as Reply.
  pose proof (release_stable _ _ _ _ _ _ _ Delivered) as Stable.
  pose proof (empty_work _ (proj1 (device_closed _ _ _ _ J Gate))) as Empty.
  assert (Reached : existsb (ticket_eq (io_id (active_write c))) (reached v) = true).
  { apply existsb_exists. exists t. split;[exact Arrival|now apply ticket_equal]. }
  unfold after_callback. rewrite (proj2 (proj1 (current_exclusive _ _) Kind)).
  cbn [andb]. rewrite (proj1 (proj2 (ReleaseSource _ empty_effects Gate Reply))).
  split.
  - intros [N|N];exfalso;apply N;[exact Gate|rewrite Eq;reflexivity].
  - split;[intros [_ [_ Bad]];contradiction|].
    intros _. split;[reflexivity|]. split;[rewrite Eq;reflexivity|].
    cbn [gate_view ticket_active ticket_busy ticket_saved ticket_pending ticket_proposed
      ticket_stable ticket_choice].
    rewrite Reached,Stable,Empty,Eq. repeat split;reflexivity.
Qed.

Theorem TicketDiscipline s pool goals c xs v t ok (audit : list message_t -> watch) :
  coherent s -> replica s pool goals c xs v -> settled v ->
  callback_allowed c v (OnPersisted (mk_persisted t ok)) ->
  classify c t <> Ordinary ->
  TBarrierTicketOutcome s (gate_view s c v (audit [])) (after_callback s c v t ok audit)
    (identity t) ok.
Proof.
  intros C R Ready Allowed Exclusive.
  pose proof (replica_journal _ _ _ _ _ _ R) as J.
  pose proof (exclusive_test _ _ _ _ t (archive_ok _ C) J) as Test.
  destruct (classify c t) eqn:Kind;[| |contradiction].
  - apply gate_stale;[|exact Kind]. destruct (src_write_barrier_matches _ _);[pose proof (proj1 Test eq_refl);discriminate|reflexivity].
  - destruct ok.
    + apply (gate_success _ _ xs);[exact J|exact (replica_escrow _ _ _ _ _ _ R)|exact Kind|exact Ready|].
      cbn [callback_allowed done_success done_id] in Allowed. now rewrite Kind in Allowed.
    + apply gate_error;[apply Test;reflexivity|exact Kind].
Qed.

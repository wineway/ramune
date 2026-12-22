Require Export Contiguous Step Pending.

Inductive completion := Stale | Exclusive | Ordinary.
Definition wrong_generation c t :=
  negb (truth (tkt_serial t)) || negb (tkt_incarnation t =? opt_incarnation (c_opt c)).
Definition outside c i := (i <=? c_durable c) || (c_last c <? i).
Definition obsolete s t :=
  negb (truth (slot_length s)) || negb (slot_serial s =? tkt_serial t) || slot_complete s.

Definition classify c t :=
  if wrong_generation c t then Stale
  else if src_write_barrier_matches (c_barrier c) t then Exclusive
  else if outside c (tkt_first t) then Stale
  else if obsolete (metadata c (tkt_first t)) t then Stale
  else Ordinary.

Lemma generation c t : wrong_generation c t = false <->
  tkt_serial t <> 0 /\ tkt_incarnation t = opt_incarnation (c_opt c).
Proof. unfold wrong_generation. now rewrite orb_false_iff, !negb_false_iff, truth_spec,Nat.eqb_eq. Qed.

Lemma outside_range c i : outside c i = false <-> c_durable c < i <= c_last c.
Proof. unfold outside. now rewrite orb_false_iff,Nat.leb_gt,Nat.ltb_ge. Qed.

Lemma obsolete_slot s t : obsolete s t = false <->
  0 < slot_length s /\ slot_serial s = tkt_serial t /\ slot_complete s = false.
Proof.
  unfold obsolete. rewrite !orb_false_iff,!negb_false_iff,truth_spec,Nat.eqb_eq. intuition lia.
Qed.

Lemma exclusive_guard c t :
  src_write_barrier_matches (c_barrier c) t = true <->
  gate_state (c_barrier c) = gate_phase_submitted /\ t = io_id (gate_request (c_barrier c)).
Proof. unfold src_write_barrier_matches. rewrite andb_true_iff,Nat.eqb_eq,ticket_equal.
  intuition congruence.
Qed.

Lemma ordinary_guard c t : classify c t = Ordinary ->
  live_slot c (tkt_first t) /\ active_id c (tkt_first t) = t /\
  slot_complete (metadata c (tkt_first t)) = false.
Proof.
  unfold classify. destruct (wrong_generation c t) eqn:G; [discriminate|].
  destruct (src_write_barrier_matches _ _);[discriminate|].
  destruct (outside c _) eqn:I; [discriminate|].
  destruct (obsolete _ _) eqn:S;[discriminate|].
  apply generation in G as [N T]. apply outside_range in I.
  apply obsolete_slot in S as [L [Serial Done]]. intro.
  split; [now split|]. split; [|auto].
  unfold active_id. rewrite Serial, <-T. destruct t;reflexivity.
Qed.

Lemma current_exclusive c t : classify c t = Exclusive <->
  wrong_generation c t = false /\ src_write_barrier_matches (c_barrier c) t = true.
Proof.
  unfold classify. destruct (wrong_generation c t), (src_write_barrier_matches _ _),
    (outside c (tkt_first t)), (obsolete (metadata c (tkt_first t)) t);intuition discriminate.
Qed.

Lemma classify_live c t : classify c t <> Stale -> live_write c t.
Proof.
  destruct (classify c t) eqn:E; [contradiction| |].
  - intro. left. apply exclusive_guard. now apply current_exclusive in E.
  - intro. destruct (ordinary_guard _ _ E) as [L [Key Bit]].
    right. exists (tkt_first t). intuition congruence.
Qed.

Theorem CompletionIdentity c h t : representation c h ->
  (classify c t <> Stale <-> live_write c t).
Proof.
  intro Rel. split;[apply classify_live|].
  pose proof (local_wal _ _ Rel) as W.
  assert (G : In t (issued (storage_state h)) -> wrong_generation c t = false).
  { intro InLedger. apply generation. destruct (wal_bounded _ _ _ W t InLedger) as [E [A _]].
    split;auto;lia. }
  intros [[Submitted Id]|[i [Live [Id NotDone]]]].
  - pose proof (proj2 (exclusive_guard _ _) (conj Submitted Id)) as X.
    destruct (wal_exclusive _ _ _ W Submitted) as [w [InWal Slot]].
    assert (Issued : In t (issued (storage_state h))).
    { rewrite Id,<-Slot. apply (in_map io_id) in InWal. exact InWal. }
    unfold classify. rewrite (G Issued),X. discriminate.
  - destruct (wal_batches _ _ _ W i Live) as [End [Issued Bit]].
    rewrite <- Id in Issued. specialize (G Issued).
    unfold classify. rewrite G. destruct (src_write_barrier_matches _ _);[discriminate|].
    rewrite Id. change (tkt_first (active_id c i)) with i.
    rewrite (proj2 (outside_range _ _) (proj1 Live)),
      (proj2 (obsolete_slot (metadata c i) (active_id c i)) (conj (proj2 Live) (conj eq_refl NotDone))).
    discriminate.
Qed.

Definition notified c i := set_meta c i (set_slot_complete (metadata c i) true).
Definition finish_io c t o :=
  match classify c t with
  | Stale => (c,o)
  | Exclusive => src_core_release_barrier c o
  | Ordinary => src_core_complete_appends (notified c (tkt_first t)) o
  end.

Definition callback c t (success : bool) o :=
  match classify c t with
  | Stale => (c,o,status_invalid)
  | _ => if negb success then (set_c_state c phase_failed,o,status_failed)
         else let '(d,q) := finish_io c t o in (d,q,status_ok)
  end.

Theorem CallbackSource c t success o :
  src_core_handle_persisted c (mk_persisted t success) o = callback c t success o.
Proof.
  unfold src_core_handle_persisted,callback,finish_io,classify.
  cbn beta iota zeta delta [done_id done_success].
  fold (wrong_generation c t) (outside c (tkt_first t)).
  change (src_log_ring_metadata (c_log c) (mk_log_index (tkt_first t))) with (metadata c (tkt_first t)).
  fold (obsolete (metadata c (tkt_first t)) t).
  destruct (wrong_generation c t);[reflexivity|].
  destruct (src_write_barrier_matches (c_barrier c) t);[reflexivity|].
  destruct (outside c (tkt_first t)), (obsolete (metadata c (tkt_first t)) t);reflexivity.
Qed.
(* Completion is exactly a write to the complete flag. It cannot resurrect
   another operation, including at a ring offset used by an earlier epoch. *)
Lemma notify_at c i : metadata (notified c i) i = set_slot_complete (metadata c i) true.
Proof. apply set_meta_same. Qed.

Lemma notify_other c i j : retained c ->
  src_core_start c < i <= c_last c -> src_core_start c < j <= c_last c ->
  j <> i -> metadata (notified c i) j = metadata c j.
Proof. intros. apply set_meta_other. now apply slot_distinct. Qed.

Record completion_bounds c : Prop := {
  completion_ring : retained c;
  completion_range : src_core_start c <= c_durable c <= c_last c;
  completion_heads : well_formed_heads c;
  completion_span : forall i, live_slot c i ->
    (i-1) + slot_length (metadata c i) <= c_last c
}.

Lemma represented_heads c h : representation c h -> well_formed_heads c ->
  completion_bounds c.
Proof.
  intros R H. constructor;[exact (local_ring _ _ R)|exact (local_durable _ _ R)|exact H|].
  intros i L. exact (proj1 (wal_batches _ _ _ (local_wal _ _ R) i L)).
Qed.

Lemma notify_correct c t : completion_bounds c ->
  classify c t = Ordinary -> well_formed_heads (notified c (tkt_first t)).
Proof.
  intros [R Range Good Span] Ordinary j J Done.
  destruct (ordinary_guard c t Ordinary) as [Live _].
  change (c_durable c < j <= c_last c) in J.
  change (c_last (notified c (tkt_first t))) with (c_last c).
  destruct (Nat.eq_dec j (tkt_first t)) as [->|Diff].
  - rewrite notify_at. split;[exact (proj2 Live)|].
    exact (Span _ Live).
  - rewrite notify_other in * by (try exact R;unfold live_slot in Live;lia).
    auto.
Qed.

Lemma notify_heads c h t : representation c h -> well_formed_heads c ->
  classify c t = Ordinary -> well_formed_heads (notified c (tkt_first t)).
Proof. intros R H. exact (notify_correct _ _ (represented_heads _ _ R H)). Qed.

Lemma callback_safe c t success o :
  completion_bounds c ->
  (classify c t = Exclusive -> success = true -> req_core_release_barrier c o) ->
  req_core_handle_persisted c (mk_persisted t success) o.
Proof.
  intros B ExclusiveSafe.
  pose proof (completion_ring _ B) as R.
  pose proof (valid_ring _ R) as Ring.
  unfold req_core_handle_persisted.
  cbn beta iota zeta delta [done_id done_success].
  fold (wrong_generation c t) (outside c (tkt_first t)).
  change (src_log_ring_metadata (c_log c) (mk_log_index (tkt_first t))) with (metadata c (tkt_first t)).
  fold (obsolete (metadata c (tkt_first t)) t).
  destruct (wrong_generation c t) eqn:G;[exact I|]. split; [exact I|].
  destruct (src_write_barrier_matches (c_barrier c) t) eqn:X.
  - destruct success; [apply ExclusiveSafe; [apply current_exclusive;auto|auto]|exact I].
  - cbn [negb]. destruct (outside c (tkt_first t)) eqn:Outside;[exact I|].
    pose proof (proj1 (outside_range _ _) Outside) as Bound.
    pose proof (proj2 (access_defined _ (tkt_first t) Ring ltac:(lia))) as Access.
    split; [exact Access|].
    destruct (obsolete (metadata c (tkt_first t)) t) eqn:Obsolete;[exact I|].
    destruct success;[|exact I]. split;[exact Access|]. split;[apply offset_defined;auto;lia|].
    split; [rewrite (slots_size _ Ring);apply offset_lt;auto|].
    split;[exact Access|].
    assert (Ord : classify c t = Ordinary) by (unfold classify;now rewrite G,X,Outside,Obsolete).
    exact (proj1 (CompleteAppendsSource _ o (meta_retained c _ _ R)
      (notify_correct _ _ B Ord) (proj2 (completion_range _ B)))).
Qed.

Theorem CallbackDefined c h t success o :
  representation c h -> well_formed_heads c ->
  (classify c t = Exclusive -> success = true -> req_core_release_barrier c o) ->
  req_core_handle_persisted c (mk_persisted t success) o.
Proof.
  intros R H. exact (callback_safe _ _ _ _ (represented_heads _ _ R H)).
Qed.

Theorem StaleGeneration c t success o :
  tkt_incarnation t <> opt_incarnation (c_opt c) ->
  req_core_handle_persisted c (mk_persisted t success) o /\
  src_core_handle_persisted c (mk_persisted t success) o = (c,o,status_invalid).
Proof.
  intro Other. unfold req_core_handle_persisted,src_core_handle_persisted.
  cbn beta iota zeta delta [done_id done_success].
  rewrite (proj2 (Nat.eqb_neq _ _) Other),orb_true_r. split;[exact I|reflexivity].
Qed.

Theorem FailureFences choose c h t old :
  representation c h -> well_formed_heads c -> stopped c = false -> live_write c t ->
  let e := OnPersisted (mk_persisted t false) in
  step_ok choose c e old /\
  step choose c e old = (set_c_state c phase_failed,empty_effects,status_failed).
Proof.
  intros H Good Live Active e.
  pose proof (proj2 (CompletionIdentity _ _ t H) Active) as Match.
  assert (Handle : handle c e empty_effects = (set_c_state c phase_failed,empty_effects,status_failed)).
  { unfold e,handle. rewrite CallbackSource. unfold callback.
    destruct (classify c t);[contradiction|reflexivity|reflexivity]. }
  apply (RunStep choose c e old _ _ _ Live eq_refl
    (CallbackDefined c h t false empty_effects H Good ltac:(discriminate)) Handle).
  discriminate.
Qed.

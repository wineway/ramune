Require Export RelateBoot.

Lemma new_serial c v log i : wal_ok c v log ->
  ~ In (fresh_ticket c i) (issued v).
Proof.
  intros W H. pose proof (proj2 (wal_bounded _ _ _ W _ H)) as L.
  change (0 < S (c_serial c) <= c_serial c) in L. lia.
Qed.

Lemma wal_notified c v log id : wal_ok c v log ->
  In id (completed v) -> In id (issued v).
Proof.
  intro W. intro H. apply (wal_submitted _ _ _ W), (wal_completed _ _ _ W), H.
Qed.

Lemma fresh_batch c h i : representation c h ->
  ~ In (fresh_ticket c i) (stable_tickets (storage_state h)) /\
  ~ In (fresh_ticket c i) (completed (storage_state h)).
Proof.
  intro R. pose proof (local_wal _ _ R) as W.
  split; intro H; apply (new_serial _ _ _ i W).
  - eapply wal_submitted; eauto.
  - eapply wal_notified; eauto.
Qed.

Lemma staged_serial c ps b : staged c ps b -> c_serial b = S (c_serial c).
Proof. intro Stage. exact (proj1 (proj2 (stage_fields _ _ _ Stage))). Qed.

Lemma propagation choose c ps d q : proposal_post choose c ps d q ->
  c_serial d = S (c_serial c) + length (data_packets c ps) /\
  (c_read d = empty_pending_read \/ c_read d = c_read c) /\
  (exists a o, offered c ps a o /\ c_replication d = c_replication a).
Proof.
  intro Post.
  destruct (proposal_actions _ _ _ _ _ Post) as [a [o [Offer [_ Progress]]]].
  pose proof (offer_frame _ _ _ _ Offer) as Base.
  assert (After : c_serial d = c_serial a /\ c_replication d = c_replication a /\
     (c_read d = empty_pending_read \/ c_read d = c_read a)).
  { destruct Progress; unfold after_read,at_commit;
      destruct (decides choose a), (read_pass _); repeat split; first [left;reflexivity|right;reflexivity]. }
  destruct After as [Ser [Peers RD]].
  split.
  - rewrite Ser,(wire_serial _ _ _ _ _ (proj2 Offer)),(staged_serial _ _ _ (proj1 Offer)).
    reflexivity.
  - split; [rewrite Base in RD; exact RD|]. exists a,o. now split.
Qed.

Lemma proposed_slots choose c ps d q : proposal_post choose c ps d q ->
  (forall i, src_core_start c < i <= c_last c -> metadata d i = metadata c i) /\
  forall j, j < length ps ->
    metadata d (c_last c + 1 + j) =
     if j =? 0 then mk_log_slot (S (c_serial c)) (length ps) false 0 0 0
               else empty_log_slot.
Proof.
  intro Post. destruct (proposal_actions _ _ _ _ _ Post) as [a [o [[[F V B A] _] _]]].
  destruct (proposal_log _ _ _ _ _ Post) as [_ L].
  split.
  - intros i I. unfold metadata. rewrite L. exact (proj2 (B i I)).
  - intros j J. unfold metadata. rewrite L. exact (proj2 (A _ _ (nth_error_nth' _ [] J))).
Qed.

Lemma proposed_pending choose c ps d q :
  src_core_start c <= c_durable c -> proposal_post choose c ps d q ->
  forall i, live_slot d i ->
    (live_slot c i /\ metadata d i = metadata c i /\ active_id d i = active_id c i) \/
    (i = c_last c + 1 /\ active_id d i = fresh_ticket c i /\
     metadata d i = mk_log_slot (S (c_serial c)) (length ps) false 0 0 0).
Proof.
  intros Start Post i [[Pos Limit] Live].
  destruct (proposed_slots _ _ _ _ _ Post) as [Old New].
  rewrite (proposal_durable _ _ _ _ _ Post) in Pos.
  rewrite (proj1 (proposal_log _ _ _ _ _ Post)) in Limit.
  assert (Opt : c_opt d = c_opt c) by (rewrite (proposal_frame _ _ _ _ _ Post);reflexivity).
  unfold active_id. rewrite Opt. destruct (le_dec i (c_last c)) as [I|I].
  - specialize (Old i ltac:(lia)). rewrite Old in Live. left. split.
    + unfold live_slot. lia.
    + now rewrite Old.
  - set (j := i - (c_last c + 1)).
    specialize (New j ltac:(unfold j;lia)).
    replace (c_last c + 1 + j) with i in New by (unfold j;lia).
    destruct (Nat.eqb_spec j 0).
    + right. rewrite New. split; [unfold j in *;lia|]. split;reflexivity.
    + rewrite New in Live. exact (False_rect _ (Nat.lt_irrefl _ Live)).
Qed.
Definition author_batch c ps := map (authored (opt_self (c_opt c))) (data_batch c ps).
Definition submit_data c ps h :=
  evidence (hidden h) (tail h ++ author_batch c ps)
    (wal_submit (data_write c ps) (storage_state h))
    (data_packets c ps ++ sent_requests h)
    (acknowledgments h) (changes_started h) (reads_started h).

Lemma new_book c ps h : book (submit_data c ps h) = book h ++ author_batch c ps.
Proof. unfold book,submit_data. cbn [hidden tail]. apply app_assoc. Qed.

Lemma old_length c h : representation c h -> length (book h) = c_last c.
Proof. intro Rel. exact (proj1 (LogicalLog c h _ (conj Rel eq_refl))). Qed.

Lemma data_serial choose c ps d q : proposal_post choose c ps d q -> S (c_serial c) <= c_serial d.
Proof. intro P. rewrite (proj1 (propagation _ _ _ _ _ P)). apply Nat.le_add_r. Qed.

Theorem PendingWriteSource choose c h ps d q :
  representation c h -> open_gate c -> proposal_post choose c ps d q ->
  let k := submit_data c ps h in wal_ok d (storage_state k) (book k).
Proof.
  intros Rel Gate Post k.
  pose proof (proposal_frame _ _ _ _ _ Post) as Frame.
  pose proof (proposal_durable _ _ _ _ _ Post) as Durable.
  pose proof (proj1 (proposal_log _ _ _ _ _ Post)) as Last.
  pose proof (data_serial _ _ _ _ _ Post) as Serial.
  pose proof (local_durable _ _ Rel) as [Start End].
  pose proof (local_wal _ _ Rel) as Wal.
  pose proof (new_serial _ _ _ (c_last c + 1) Wal) as Fresh.
  set (v := storage_state h) in *.
  set (id := fresh_ticket c (c_last c + 1)).
  assert (Ids : issued (storage_state k) = id :: issued v) by reflexivity.
  assert (Opt : c_opt d = c_opt c) by (rewrite Frame;reflexivity).
  constructor.
  - rewrite Ids. constructor;[exact Fresh|exact (wal_identity _ _ _ Wal)].
  - intros t T. rewrite Ids in T. rewrite Opt.
    destruct T as [<-|Old].
    + split; [reflexivity|]. change (0 < S (c_serial c) <= c_serial d). lia.
    + destruct (wal_bounded _ _ _ Wal _ Old). split;auto;lia.
  - rewrite Ids. intros x X. right. exact (wal_submitted _ _ _ Wal x X).
  - exact (wal_completed _ _ _ Wal).
  - rewrite Durable. unfold k at 2. rewrite new_book,firstn_app,(old_length _ _ Rel).
    replace (c_durable c - c_last c) with 0 by lia. rewrite firstn_O,app_nil_r.
    exact (wal_prefix _ _ _ Wal).
  - intro Open. rewrite Frame. exact (wal_hard _ _ _ Wal Gate).
  - intro Bad. rewrite Frame in Bad. change (gate_state (c_barrier c) = gate_phase_submitted) in Bad.
    unfold open_gate in Gate. rewrite Gate in Bad. discriminate.
  - intros i Live. cbn zeta. rewrite Ids.
    destruct (proposed_pending _ _ _ _ _ Start Post i Live) as [[Old [Meta Key]]|[Index [Key Meta]]].
    + rewrite Meta,Key. destruct (wal_batches _ _ _ Wal i Old) as [Bound [Ticket Complete]].
      split; [lia|]. split; [now right|exact Complete].
    + rewrite Key,Meta,Index. split; [cbn [slot_length];lia|]. split; [now left|].
      split; [discriminate|]. intro Bad. exact (False_rect _ (Fresh (wal_notified _ _ _ _ Wal Bad))).
Qed.

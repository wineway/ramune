Require Export Elsewhere.
Local Opaque ids Quorum.

Definition receipt_from_ack m :=
  acknowledged (msg_term m) (msg_from m) (msg_seq m) (msg_index m) (msg_index m).
Definition ack_history c pool :=
  map receipt_from_ack (filter (fun m => msg_type m =? rpc_ack) (addressed c pool)).
Definition round_from_call (s : world) (p : nat * read_mark) :=
  let m := snd p in let a := caller_of m in
  probing (period a) (fst p) (fst (at_position s a (shape_at m))) (position (proof_decision m)).
Definition project_history (s : world) pool goals c xs v :=
  evidence (firstn (cut (c_base c)) xs) (skipn (cut (c_base c)) xs)
    (mount s (c_opt c) v) pool (ack_history c pool) goals
    (map (round_from_call s) (invocations s)).

Lemma projected_log s pool goals c xs v :
  book (project_history s pool goals c xs v) = xs.
Proof. apply firstn_skipn. Qed.
Lemma projected_match s pool goals c xs v :
  serving s pool goals c xs -> match_history c (project_history s pool goals c xs v).
Proof.
  intros A i I. cbn zeta.
  destruct (observed_replies _ _ (leads_packets _ _ _ _ _ A) _ I) as
    [Z|[f [r [m [_ [_ [M [T [[K [From _]] [At Tag]]]]]]]]]];[now left|].
  right;split.
  - pose proof (send_position _ _ _ (leads_order _ _ _ _ _ A _ I));lia.
  - exists (receipt_from_ack m);split.
    + apply in_map. apply filter_In. split;[exact M|now apply Nat.eqb_eq].
    + unfold supports. cbn [receipt_from_ack receipt_term receipt_from receipt_sequence
        receipt_position receipt_durable]. unfold term in T. rewrite At;auto 7.
Qed.

Lemma projected_read s pool goals c xs v :
  authority s pool goals c xs -> read_history c (project_history s pool goals c xs v).
Proof.
  intros A NZ. destruct (Nat.eq_dec (c_state c) phase_leader) as [Leader|Other].
  2: { rewrite (proj1 (phase_idle _ _ _ _ _ A Other)) in NZ;contradiction. }
  pose proof (phase_serving _ _ _ _ _ A Leader) as L.
  destruct (leads_read _ _ _ _ _ L NZ) as [m [U [Barrier [Pos [Cfg _]]]]].
  split.
  - apply in_map_iff;exists (pending_round (c_read c),m). split;[|exact (proj1 U)].
    unfold round_from_call,read_key. cbn [fst snd]. rewrite (proj2 U),Barrier,Cfg.
    reflexivity.
  - split;[exact Pos|exact (leads_tags _ _ _ _ _ L _ _ U)].
Qed.

Lemma projected_change s pool goals c xs v :
  authority s pool goals c xs -> change_history c (project_history s pool goals c xs v).
Proof.
  intros A Active. destruct (Nat.eq_dec (c_state c) phase_leader) as [Leader|Other].
  - exact (leads_goal _ _ _ _ _ (phase_serving _ _ _ _ _ A Leader) Active).
  - rewrite (proj1 (proj2 (phase_idle _ _ _ _ _ A Other))) in Active;contradiction.
Qed.

Theorem ProjectReplica s pool goals c xs v :
  coherent s -> replica s pool goals c xs v ->
  (open_gate c -> c_resend c = false) ->
  let h := project_history s pool goals c xs v in
  R c h (abstract_of c h) /\ book h = xs.
Proof.
  intros C A Idle h. pose proof (ReplicaBounds _ _ _ _ _ _ C A) as B.
  destruct A as [L P J E H Role]. pose proof (site_log _ _ _ L) as D.
  pose proof (archive_ok _ C) as Reg.
  assert (Eq : book h = xs) by apply projected_log.
  split;[split;[|reflexivity]|exact Eq].
  constructor.
  - exact (state_options _ B).
  - exact (state_log _ B).
  - exact (state_cursors _ B).
  - exact (state_durable _ B).
  - exact (state_cache _ B).
  - exact (state_quorum _ B).
  - exact (state_target _ B).
  - exact (state_window _ B).
  - exact (display_base _ _ D).
  - exact (eq_sym (shown_suffix _ _ D)).
  - rewrite Eq;exact (proj2 (proj2 (readable _ _ _ Reg (site_source _ _ _ L)))).
  - rewrite Eq;exact (JournalRelation _ _ _ _ Reg J).
  - intro Leader. exact (active_requests _ _ (leads_packets _ _ _ _ _
      (phase_serving _ _ _ _ _ Role Leader))).
  - intro Leader. apply projected_match. exact (phase_serving _ _ _ _ _ Role Leader).
  - exact (projected_change _ _ _ _ _ _ Role).
  - exact (projected_read _ _ _ _ _ _ Role).
  - exact Idle.
Qed.

Theorem ProjectReceipt s pool goals c xs v i :
  coherent s -> authentic s pool -> replica s pool goals c xs v ->
  c_state c = phase_leader -> node i ->
  current_signature s (key_here c) (matched (c_replication c) i) i.
Proof.
  intros C A R Leader I.
  pose proof (phase_serving _ _ _ _ _ (replica_office _ _ _ _ _ _ R) Leader) as L.
  destruct (observed_replies _ _ (leads_packets _ _ _ _ _ L) _ I)
    as [Z|[f [r [m [_ [_ [M [T [[K [From _]] [At Tag]]]]]]]]]];[now left|].
  apply addressed_to in M as [M To].
  pose proof (sent_packet _ _ _ A M) as Proof. unfold certified in Proof.
  rewrite K in Proof. cbn [rpc_ack] in Proof. unfold target_key in Proof.
  rewrite To,T,From in Proof. rewrite At. exact (proj1 Proof).
Qed.

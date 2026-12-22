Require Export Escrow.
Local Opaque ids Quorum.

Definition earlier_wins (s : scene) n :=
  forall a, In a (elections s) -> nominee a = n -> period a <= hard_term (stable_hard s n).

Definition inactive c :=
  c_read c = empty_pending_read /\ c_change c = empty_membership_change /\ c_resend c = false.

(* A candidate may have published a checkpoint after its hard vote.
   Neither publishing nor an intervening callback changes that ballot. *)
Record standing (s : scene) c xs : Prop := {
  wants_period : 0 < term c;
  wants_grant : hard_vote (c_hard c) = here c;
  wants_full : c_durable c = c_last c;
  wants_space : fits c 1;
  wants_fresh : ~In (key_here c) (elections s);
  wants_log : sourced s (term c - 1) xs;
  wants_drain : draining c -> hard_term (stable_hard s (here c)) < term c;
  wants_proof : open_gate c \/ (closed_gate c /\ io_type (active_write c) = operation_publish) ->
    candidacy s (key_here c) (describes xs);
  wants_votes : forall n, In n (ids (c_votes c)) -> ballot s (key_here c) (describes xs) n;
  wants_clear : gate_reply (c_barrier c) = empty_message
}.

Definition owns (h : ledger) a k :=
  exists d, In d (decisions h) /\ custodian d = a /\ position d = k.
Definition led_commit h a k := inherited h a < k -> owns h a k.
Definition goal_kept c goals := chg_target (c_change c) <> 0%N ->
  exists goal, In (learning c goal) goals /\ 0 < goal <= c_last c /\
    (chg_through (c_change c) = 0 \/ chg_through (c_change c) = goal).

(* Configuration identity is stronger than equality of quorums. It also
   gives the exact pending-round projection used by the state relation. *)
Definition read_backed s c := pending_round (c_read c) <> 0 ->
  exists m, used s (key_here c) (pending_round (c_read c)) m /\
    pending_barrier (c_read c) = position (proof_decision m) /\
    pending_barrier (c_read c) <= c_commit c /\
    c_config c = fst (at_position s (key_here c) (shape_at m)) /\
    forall n, In n (ids (pending_replies (c_read c))) -> during s m n.

Record serving (s : world) pool goals c xs : Prop := {
  leads_log : leader_history s (key_here c) xs;
  leads_cut : cutoff s (key_here c) (c_commit c);
  leads_decision : led_commit s (key_here c) (c_commit c);
  leads_order : pipeline c;
  leads_packets : traffic c pool;
  leads_policy : target_ok c;
  leads_target : word (chg_target (c_change c));
  leads_goal : goal_kept c goals;
  leads_tags : current_tags s (key_here c) (c_serial c);
  leads_mask : word (pending_replies (c_read c));
  leads_read : read_backed s c
}.

Record authority (s : world) pool goals c xs : Prop := {
  phase_valid : c_state c <= phase_leader;
  phase_window : rep_ok (c_replication c);
  phase_mask : word (c_votes c);
  phase_idle : c_state c <> phase_leader -> inactive c;
  phase_campaign : c_state c = phase_candidate -> standing s c xs;
  phase_serving : c_state c = phase_leader -> serving s pool goals c xs
}.

Record replica (s : world) pool goals c xs v : Prop := {
  replica_log : local_log s c xs;
  replica_positions : positions s c xs;
  replica_journal : journal s c xs v;
  replica_escrow : escrow s c xs;
  replica_history : earlier_wins s (here c);
  replica_office : authority s pool goals c xs
}.

Lemma inactive_empty c : inactive c ->
  target_ok c /\ word (chg_target (c_change c)) /\ word (pending_replies (c_read c)).
Proof.
  intros [R [G _]]. unfold target_ok. rewrite G,R. split;[intros A;contradiction|split;reflexivity].
Qed.
Lemma policy_masks s pool goals c xs : authority s pool goals c xs ->
  target_ok c /\ word (chg_target (c_change c)) /\ word (pending_replies (c_read c)).
Proof.
  intros [_ _ _ Idle _ Leader]. destruct (Nat.eq_dec (c_state c) phase_leader).
  - specialize (Leader e). destruct Leader;auto.
  - now apply inactive_empty,Idle.
Qed.
Lemma site_running s pool goals c xs v : replica s pool goals c xs v -> stopped c = false.
Proof.
  intro R. pose proof (phase_valid _ _ _ _ _ (replica_office _ _ _ _ _ _ R)) as B.
  unfold stopped;apply Nat.eqb_neq. unfold phase_leader,phase_failed in *. lia.
Qed.

Theorem ReplicaBounds s pool goals c xs v :
  coherent s -> replica s pool goals c xs v -> operable c.
Proof.
  intros C [L P J E H A].
  pose proof (site_log _ _ _ L) as D. pose proof (site_durable _ _ _ P) as B.
  destruct (policy_masks _ _ _ _ _ A) as [Policy [Target Pending]].
  destruct A as [State Window Votes Idle Candidate Leader].
  constructor;try assumption.
  - exact (site_options _ _ _ L).
  - exact (display_log _ _ D).
  - exact (site_application _ _ _ P).
  - exact (display_cache _ _ D).
  - exact (local_index _ _ _ L).
  - exact (local_quorum_ok _ _ _ (archive_ok _ C) L).
  - intro K;exact (leads_order _ _ _ _ _ (Leader K)).
  - intro K;destruct (Candidate K);now split.
  - exact (local_upper _ _ _ L).
  - unfold phase_leader,phase_failed in *;lia.
  - exact (escrow_mode _ _ _ E).
  - intro O;rewrite (escrow_blank _ _ _ E O);reflexivity.
  - exact (escrow_known _ _ _ E).
  - exact (ticket_safety _ _ _ (display_log _ _ D) B (device_tickets _ _ _ _ J)).
Qed.

Lemma serving_sender (s : world) pool goals c xs :
  local_log s c xs -> positions s c xs -> serving s pool goals c xs -> sender s c xs.
Proof.
  intros L P A. destruct (leads_log _ _ _ _ _ A) as [Owner Log].
  constructor.
  - exact (site_log _ _ _ L).
  - exact (site_origin _ _ _ L).
  - split;[exact Owner|rewrite Log;apply prefix_self].
  - exact (site_committed _ _ _ P).
  - exact (proj1 (cursors_limit _ (site_application _ _ _ P))).
Qed.
Lemma ready_owner s pool goals c xs :
  coherent s -> local_log s c xs -> positions s c xs -> serving s pool goals c xs ->
  src_core_ready c = true -> owns s (key_here c) (c_commit c).
Proof.
  intros C L P A Ready.
  unfold src_core_ready in Ready. rewrite andb_true_iff,truth_spec,Nat.eqb_eq in Ready.
  destruct Ready as [NZ K]. pose proof (cursors_limit _ (site_application _ _ _ P)) as B.
  pose proof (site_log _ _ _ L) as D.
  apply (leads_decision _ _ _ _ _ A).
  apply (latest_term _ _ _ _ (archive_ok _ C) (leads_log _ _ _ _ _ A)).
  - rewrite (display_length _ _ D);lia.
  - rewrite <-(shown_term _ _ _ D B);exact K.
Qed.
Lemma serving_probe s pool goals c xs : serving s pool goals c xs -> probe_owner s c.
Proof.
  intros L NZ. destruct (leads_read _ _ _ _ _ L NZ) as [m [U _]]. now exists m.
Qed.
Lemma candidate_authority s pool goals c xs :
  authority s pool goals c xs -> c_state c = phase_candidate ->
    standing s c xs /\ inactive c.
Proof. intros A State. split;[apply (phase_campaign _ _ _ _ _ A State)|
  apply (phase_idle _ _ _ _ _ A);rewrite State;discriminate]. Qed.

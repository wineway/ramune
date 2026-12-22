Require Export ReadResult.
Local Opaque ids Quorum.

Lemma replica_sender s pool goals c xs v :
  replica s pool goals c xs v -> c_state c = phase_leader -> sender s c xs.
Proof.
  intros [L P J E H A] K. exact (serving_sender _ _ _ _ _ L P (phase_serving _ _ _ _ _ A K)).
Qed.
Lemma replica_targets s pool goals c xs v :
  coherent s -> replica s pool goals c xs v -> Forall node (recipients c).
Proof.
  intros C R. pose proof (ReplicaBounds _ _ _ _ _ _ C R) as B.
  exact (voters_valid _ (state_quorum _ B) (state_target _ B)).
Qed.
Lemma sent_step s pool larger goals c xs v d :
  replica s pool goals c xs v -> c_state c = phase_leader ->
  d = with_flights c (c_serial d) (c_replication d) ->
  c_serial c <= c_serial d ->
  rep_ok (c_replication d) -> pipeline d -> traffic d larger ->
  replica s larger goals d xs v.
Proof.
  intros R Role Frame Serial W Pipe Pack.
  assert (F : local_frame c d).
  { constructor;try exact Serial;rewrite Frame;auto. }
  apply (same_replica _ _ _ _ _ _ _ _ _ R F);try (rewrite Frame;reflexivity).
  - left;rewrite Frame;reflexivity.
  - pose proof (replica_office _ _ _ _ _ _ R) as A.
    pose proof (phase_serving _ _ _ _ _ A Role) as L.
    apply leader_authority;[rewrite Frame;exact Role|exact W|rewrite Frame;exact (phase_mask _ _ _ _ _ A)|].
    apply (serving_same _ _ _ _ _ _ _ L);try assumption;try (rewrite Frame;reflexivity).
    + rewrite Frame;exact (leads_mask _ _ _ _ _ L).
    + rewrite Frame;exact (leads_read _ _ _ _ _ L).
Qed.
Lemma sent_handler s pool goals c xs v d q :
  coherent s -> replica s pool goals c xs v -> c_state c = phase_leader ->
  d = with_flights c (c_serial d) (c_replication d) -> c_serial c <= c_serial d ->
  rep_ok (c_replication d) -> pipeline d -> traffic d (stream pool q) ->
  q = set_out_sends empty_effects (out_sends q) -> authentic s (out_sends q) ->
  handler_post s pool goals c v 0 d q.
Proof.
  intros C R Role Frame Seq Rep Pipe Traffic E A.
  apply (plain_handler _ _ _ _ _ _ _ xs);try assumption;try (rewrite E;reflexivity).
  - rewrite Frame;repeat split.
  - rewrite (emit_idle v q ltac:(rewrite E;reflexivity)).
    exact (sent_step _ _ _ _ _ _ _ _ R Role Frame Seq Rep Pipe Traffic).
Qed.

Theorem PulseReplica s pool goals c xs v d q status :
  coherent s -> replica s pool goals c xs v -> open_gate c ->
  pulse_action c d q status -> handler_post s pool goals c v 0 d q.
Proof.
  intros C R Open Action.
  pose proof (replica_office _ _ _ _ _ _ R) as A.
  pose proof (site_log _ _ _ (replica_log _ _ _ _ _ _ R)) as D.
  pose proof (phase_valid _ _ _ _ _ A) as Valid.
  unfold pulse_action in Action. destruct (c_state c) as [|[|[|[|n]]]] eqn:Role.
  - injection Action as -> -> ->. exact (no_action _ _ _ _ _ _ C R).
  - injection Action as -> -> ->. apply (keep_handler _ _ _ _ _ _ _ C R);try reflexivity.
    apply (election_messages _ _ _ _ D);[contradiction|constructor].
  - injection Action as -> -> ->. apply (keep_handler _ _ _ _ _ _ _ C R);try reflexivity.
    apply (election_messages _ _ _ _ D);[|constructor].
    intro;exact (wants_proof _ _ _ (phase_campaign _ _ _ _ _ A Role) (or_introl Open)).
  - destruct Action as [Beat _]. pose proof (phase_serving _ _ _ _ _ A Role) as L.
    apply (sent_handler _ _ _ _ _ _ _ _ C R Role (beat_frame _ _ _ _ _ Beat)
      (proj1 (beat_serial _ _ _ _ _ Beat)) (beat_window _ _ _ _ _ Beat)
      (beat_pipe _ _ _ _ _ Beat) (traffic_pulse c pool empty_effects _ _ _
        (leads_packets _ _ _ _ _ L) Beat) (beat_out _ _ _ _ _ Beat)).
    exact (PulsePackets _ _ _ empty_effects _ _ _ (replica_sender _ _ _ _ _ _ R Role)
      (phase_window _ _ _ _ _ A) (leads_order _ _ _ _ _ L) (serving_probe _ _ _ _ _ L)
      (replica_targets _ _ _ _ _ _ C R) (Forall_nil _) (beat_path _ _ _ _ _ Beat)).
  - unfold phase_leader in Valid;lia.
Qed.

Theorem ReplyReplica s pool goals c xs v m d q :
  coherent s -> replica s pool goals c xs v -> c_state c = phase_leader ->
  envelope m (c_opt c) -> msg_term m = term c -> In m pool ->
  response_action_post c m empty_effects d q ->
  handler_post s pool goals c v 0 d q.
Proof.
  intros C R Role Env Time Mem Step.
  pose proof (replica_office _ _ _ _ _ _ R) as A.
  pose proof (phase_serving _ _ _ _ _ A Role) as L.
  pose proof (replica_sender _ _ _ _ _ _ R Role) as Sender.
  pose proof (display_log _ _ (sending_log _ _ _ Sender)) as Log.
  pose proof (leads_order _ _ _ _ _ L) as Order.
  pose proof (rpc_sender _ _ Env) as I.
  pose proof (TrafficReply _ _ _ _ _ (leads_packets _ _ _ _ _ L) Log
    (phase_window _ _ _ _ _ A) Order I Time (rpc_to _ _ Env) Mem Step) as Evidence.
  destruct Step as [E Path]. destruct (after_reply c m) as [w more].
  destruct Path as [Move [_ T]].
  pose proof (wire_frame _ _ _ _ _ T) as Frame.
  pose proof (wire_out _ _ _ _ _ T) as Out.
  pose proof (move_valid _ _ _ _ Move) as W.
  pose proof (sender_window _ _ _ w Sender) as B.
  assert (Serial : c_serial c <= c_serial d) by (rewrite (wire_serial _ _ _ _ _ T);apply Nat.le_add_r).
  pose proof (IssueOrder _ _ _ _ _ (display_log _ _ (sending_log _ _ _ B)) W
    (transition_order _ _ _ _ Move Order) T) as OrderAfter.
  apply (sent_handler _ _ _ _ _ _ _ _ C R Role Frame Serial (wire_ready _ _ _ _ _ T) OrderAfter Evidence).
  - rewrite Out;reflexivity.
  - apply (append_out s _ _ (requested m more) empty_effects d q B W);[unfold requested;destruct more;now constructor|constructor|exact T].
Qed.

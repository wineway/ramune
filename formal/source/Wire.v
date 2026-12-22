Require Export Transmit.
Local Opaque ids Quorum.

Definition probe_owner s c :=
  pending_round (c_read c) <> 0 -> exists call, used s (key_here c) (pending_round (c_read c)) call.

Lemma sender_window s c xs w : sender s c xs -> sender s (set_c_replication c w) xs.
Proof. intros [D G A Index Low]. constructor;try assumption. apply (display_same c);auto. Qed.

Lemma sent_more s o m : authentic s (out_sends o) -> certified s m -> authentic s (out_sends (send o m)).
Proof. intros H E. apply Forall_app. split;[exact H|now constructor]. Qed.
Lemma retry_proved s c i o :
  probe_owner s c -> authentic s (out_sends o) -> authentic s (out_sends (retry_probe c i o)).
Proof.
  intros Probe Sent. unfold retry_probe. destruct (need_probe c i) eqn:N;[|exact Sent].
  apply sent_more;[exact Sent|]. apply andb_true_iff in N.
  exact (Probe (proj1 (truth_spec _) (proj1 N))).
Qed.

Theorem PulsePackets (s : world) c xs o ns d q :
  sender s c xs -> rep_ok (c_replication c) -> pipeline c ->
  probe_owner s c -> Forall node ns -> authentic s (out_sends o) ->
  pulse_path c o ns d q -> authentic s (out_sends q).
Proof.
  intros Sender W P Probe Nodes Initial Path. revert Sender W P Probe Nodes Initial.
  induction Path as [c o|c o i ns d u z q b v Move Match Sent Tail IH];
    intros Sender W P Probe Nodes Initial;[exact Initial|].
  inversion Nodes;subst.
  pose proof (sender_window _ _ _ (c_replication b) Sender) as Window.
  assert (Tx : sender s b xs) by exact Window.
  assert (PB : pipeline b) by exact (transition_order _ _ _ _ Move P).
  pose proof (move_valid _ _ _ _ Move) as V.
  pose proof (wire_frame _ _ _ _ _ Sent) as Frame.
  assert (All : authentic s (out_sends u)).
  { exact (append_out s b xs [i] _ _ _ Tx V ltac:(now constructor) Initial Sent). }
  apply IH.
  - rewrite Frame;now apply sender_flights.
  - exact (wire_ready _ _ _ _ _ Sent).
  - exact (IssueOrder _ _ _ _ _ (display_log _ _ (sending_log _ _ _ Tx)) V PB Sent).
  - rewrite Frame;exact Probe.
  - assumption.
  - apply retry_proved;[rewrite Frame;exact Probe|]. unfold v. destruct (idle_heartbeat b i);[|exact All].
    apply sent_more;[exact All|]. apply (heartbeat_authentic s c xs _ Sender P);auto.
Qed.

Theorem LearnerPackets (s : world) c xs o ns d q :
  sender s c xs -> rep_ok (c_replication c) -> pipeline c ->
  Forall node ns -> authentic s (out_sends o) ->
  learner_path c o ns d q -> authentic s (out_sends q).
Proof.
  intros Sender W P Nodes Initial Path. revert Sender W P Nodes Initial.
  induction Path as [c o|c o i ns d u z q b Empty Sent Tail IH];
    intros Sender W P Nodes Initial;[exact Initial|].
  inversion Nodes;subst.
  assert (I : node i) by assumption.
  destruct (learner_order _ _ W P I) as [_ [V [PB _]]].
  assert (Tx : sender s b xs) by (apply sender_window;exact Sender).
  apply IH.
  - rewrite (wire_frame _ _ _ _ _ Sent);now apply sender_flights.
  - exact (wire_ready _ _ _ _ _ Sent).
  - exact (IssueOrder _ _ _ _ _ (display_log _ _ (sending_log _ _ _ Tx)) V PB Sent).
  - assumption.
  - exact (append_out s b xs [i] _ _ _ Tx V ltac:(now constructor) Initial Sent).
Qed.

Lemma election_messages (s : world) c xs o :
  displays c xs ->
  (c_state c <> phase_pre_candidate -> candidacy s (key_here c) (describes xs)) ->
  authentic s (out_sends o) -> authentic s (out_sends (election_mail c o)).
Proof.
  intros D Next Sent. apply Forall_app;split;[exact Sent|].
  apply Forall_map,Forall_forall. intros i I.
  unfold solicit. destruct (Nat.eqb_spec (c_state c) phase_pre_candidate);[exact Logic.I|].
  change (candidacy s (key_here c) (log_version (log_term c) (c_last c))).
  rewrite (shown_end _ _ D),<-(display_length _ _ D). exact (Next n).
Qed.

Lemma probe_messages s c ns :
  (exists call, used s (key_here c) (pending_round (c_read c)) call) ->
  authentic s (map (read_probe c) ns).
Proof. intro M. apply Forall_map,Forall_forall. intros;exact M. Qed.

Theorem SendSignature s c xs v a k seq :
  coherent s -> journal s c xs v -> open_gate c ->
  period a = term c -> anchored_at s a xs k -> k <= c_durable c ->
  certified s (ack c (nominee a) seq k).
Proof.
  intros C J O Time Proof Limit.
  assert (Key : target_key (ack c (nominee a) seq k) = a).
  { change (campaign_id (term c) (nominee a) = a). rewrite <-Time;destruct a;reflexivity. }
  unfold certified;cbn [ack msg_type rpc_ack]. rewrite Key.
  split;[|exact (proj1 Proof)].
  apply (PresentSignature s a k (here c) (archive_ok _ C)).
  - rewrite (device_stable _ _ _ _ J O);exact (eq_sym Time).
  - exact (same_anchor _ _ _ _ _ Proof (short_share _ _ _ _ (device_prefix _ _ _ _ J) Limit)).
Qed.

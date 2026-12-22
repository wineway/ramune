Require Export BorrowedMessage.
Local Opaque ids Quorum.

Theorem ProposalLifetimes c ps d q status :
  retained c -> proposal_action c ps d q status -> buffers d q.
Proof.
  intros Log [_ [Admit Action]]. destruct (Nat.eqb_spec status status_ok) as [Accepted|Bad].
  2: { destruct Action as [_ ->]. apply buffer_free;exact independent_empty. }
  destruct Action as [Stage Wire]. eapply transmitted_buffers;[exact Wire|].
  split;[constructor|].
  set (b := stage_data c ps) in *.
  change (borrowed b (c_last c + 1) (data_batch c ps)).
  pose proof (stage_frame _ _ _ Stage) as Frame.
  assert (Base : src_core_start b = src_core_start c) by (rewrite Frame;reflexivity).
  assert (Opt : c_opt b = c_opt c) by (rewrite Frame;reflexivity).
  assert (Last : c_last b = c_last c + length ps) by (rewrite Frame;reflexivity).
  pose proof (proposal_size _ _ (proj1 Admit Accepted)) as Size. pose proof (live_range _ Log) as R.
  right. unfold data_batch. rewrite Base,Last,Opt,length_map.
  split;[lia|]. split;[lia|]. split;[lia|].
  intros j J. rewrite length_map in J. rewrite nth_error_map.
  destruct (nth_error ps j) as [p|] eqn:P.
  - rewrite (proj1 (stage_after _ _ _ Stage j p P)). reflexivity.
  - apply nth_error_None in P;lia.
Qed.

Lemma read_free c d q s : opening c d q s -> independent q.
Proof.
  unfold opening,begin_result. destruct (negb _);[intro E;injection E as _ -> _;exact independent_empty|].
  destruct (blocked_read _);intro E;injection E as _ -> _;[exact independent_empty|].
  split;[|reflexivity]. cbn [out_sends set_out_sends empty_effects app].
  rewrite Forall_map,Forall_forall;intros;reflexivity.
Qed.

Lemma checkpoint_free c ev d q s : checkpointed c ev d q s -> independent q.
Proof.
  unfold checkpointed,checkpoint_result.
  destruct (checkpoint_value ev) as [snap|];[|intro E;injection E as _ -> _;exact independent_empty].
  destruct (checked_image c snap);[intro E;injection E as _ -> _;exact independent_empty|].
  destruct (src_core_writing c);intro E;injection E as _ -> _;split;[constructor|reflexivity|constructor|reflexivity].
Qed.

Lemma pre_free c d q s : pre_action c d q s -> independent q.
Proof.
  unfold pre_action. destruct (Nat.eqb _ _);[|intro E;injection E as _ -> _;exact independent_empty].
  destruct (won _);[apply campaign_free|].
  intro E;injection E as _ -> _;apply independent_election;exact independent_empty.
Qed.

Lemma pulse_safe_buffers c d q s : pulse_action c d q s -> buffers d q.
Proof.
  unfold pulse_action. destruct (c_state c) as [|[|[|[|p]]]];
    try solve [intro E;injection E as _ -> _;apply buffer_free;exact independent_empty];
    try solve [intro E;injection E as _ -> _;apply buffer_free,independent_election;exact independent_empty].
  intros [P _]. eapply pulse_buffers;[exact (beat_path _ _ _ _ _ P)|apply buffer_free;exact independent_empty].
Qed.

Lemma change_buffers c goal d q status : reconfigured c goal d q status -> buffers d q.
Proof.
  intros [_ Action]. destruct (Nat.eqb _ _).
  - destruct Action as [Learners _].
    eapply learner_buffers;[exact (learner_trace _ _ _ _ _ Learners)|apply buffer_free;exact independent_empty].
  - destruct Action as [_ ->]. apply buffer_free;exact independent_empty.
Qed.

Theorem HandlerLifetimes c e d q status :
  operable c -> event_action c e d q status -> buffers d q.
Proof.
  intros S Action. pose proof (state_log _ S) as Log. destruct e;cbn [event_action] in Action.
  - destruct Action as [_ [-> _]];apply buffer_free;exact independent_empty.
  - exact (ProposalLifetimes _ _ _ _ _ Log Action).
  - destruct Action as [-> _];apply buffer_free;exact independent_empty.
  - apply buffer_free;exact (pre_free _ _ _ _ Action).
  - apply buffer_free;exact (campaign_free _ _ _ _ Action).
  - exact (pulse_safe_buffers _ _ _ _ Action).
  - exact (change_buffers _ _ _ _ _ Action).
  - apply buffer_free;exact (read_free _ _ _ _ Action).
  - apply buffer_free;exact (checkpoint_free _ _ _ _ _ Action).
  - destruct Action as [_ [-> _]];apply buffer_free;exact independent_empty.
  - exact (MessageLifetimes _ _ _ _ _ Log Action).
  - exact (PersistenceLifetimes _ _ _ _ _ _ S Action).
Qed.

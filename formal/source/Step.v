Require Export Issue.

Inductive event :=
| OnPump
| OnProposals (e : proposals_t)
| OnExecuted (e : executed_t)
| OnPreElection
| OnCampaign
| OnPulse
| OnReconfigure (e : reconfigure_t)
| OnReadRequest
| OnCheckpoint (e : checkpoint_t)
| OnAbortRead (e : abort_read_t)
| OnMessage (e : message_t)
| OnPersisted (e : persisted_t).

Definition crosses e :=
  match e with OnExecuted _ | OnPersisted _ | OnAbortRead _ => true | _ => false end.

Definition handle c e o :=
  match e with
  | OnPump => src_core_handle_pump c tt o
  | OnProposals v => src_core_handle_proposals c v o
  | OnExecuted v => src_core_handle_executed c v o
  | OnPreElection => src_core_handle_pre_election c tt o
  | OnCampaign => src_core_handle_campaign c tt o
  | OnPulse => src_core_handle_pulse c tt o
  | OnReconfigure v => src_core_handle_reconfigure c v o
  | OnReadRequest => src_core_handle_read_request c tt o
  | OnCheckpoint v => src_core_handle_checkpoint c v o
  | OnAbortRead v => src_core_handle_abort_read c v o
  | OnMessage v => src_core_handle_message c v o
  | OnPersisted v => src_core_handle_persisted c v o
  end.

Definition handle_ok c e o :=
  match e with
  | OnPump => req_core_handle_pump c tt o
  | OnProposals v => req_core_handle_proposals c v o
  | OnExecuted v => req_core_handle_executed c v o
  | OnPreElection => req_core_handle_pre_election c tt o
  | OnCampaign => req_core_handle_campaign c tt o
  | OnPulse => req_core_handle_pulse c tt o
  | OnReconfigure v => req_core_handle_reconfigure c v o
  | OnReadRequest => req_core_handle_read_request c tt o
  | OnCheckpoint v => req_core_handle_checkpoint c v o
  | OnAbortRead v => req_core_handle_abort_read c v o
  | OnMessage v => req_core_handle_message c v o
  | OnPersisted v => req_core_handle_persisted c v o
  end.

Definition step choose c e o :=
  match e with
  | OnPump => src_core_step_pump choose c tt o
  | OnProposals v => src_core_step_proposals choose c v o
  | OnExecuted v => src_core_step_executed choose c v o
  | OnPreElection => src_core_step_pre_election choose c tt o
  | OnCampaign => src_core_step_campaign choose c tt o
  | OnPulse => src_core_step_pulse choose c tt o
  | OnReconfigure v => src_core_step_reconfigure choose c v o
  | OnReadRequest => src_core_step_read_request choose c tt o
  | OnCheckpoint v => src_core_step_checkpoint choose c v o
  | OnAbortRead v => src_core_step_abort_read choose c v o
  | OnMessage v => src_core_step_message choose c v o
  | OnPersisted v => src_core_step_persisted choose c v o
  end.

Definition step_ok choose c e o :=
  match e with
  | OnPump => req_core_step_pump choose c tt o
  | OnProposals v => req_core_step_proposals choose c v o
  | OnExecuted v => req_core_step_executed choose c v o
  | OnPreElection => req_core_step_pre_election choose c tt o
  | OnCampaign => req_core_step_campaign choose c tt o
  | OnPulse => req_core_step_pulse choose c tt o
  | OnReconfigure v => req_core_step_reconfigure choose c v o
  | OnReadRequest => req_core_step_read_request choose c tt o
  | OnCheckpoint v => req_core_step_checkpoint choose c v o
  | OnAbortRead v => req_core_step_abort_read choose c v o
  | OnMessage v => req_core_step_message choose c v o
  | OnPersisted v => req_core_step_persisted choose c v o
  end.

Definition stopped c := c_state c =? phase_failed.
Definition excluded c e := if crosses e then false else src_write_barrier_blocked (c_barrier c).

Definition finish choose d q s :=
  if stopped d then (d,empty_effects,status_failed)
  else let '(u,w) := src_core_advance choose d q in (u,w,s).

Definition transition choose c e :=
  if stopped c then (c,empty_effects,status_failed)
  else if excluded c e then (c,empty_effects,status_busy)
  else let '(d,q,s) := handle c e empty_effects in finish choose d q s.

Definition transition_ok choose c e :=
  if stopped c then True
  else if excluded c e then True
  else handle_ok c e empty_effects /\
       let '(d,q,_) := handle c e empty_effects in
       if stopped d then True else req_core_advance choose d q.

(* No branch on the handler's status. Independent protocol work can follow
   rejection. Failure clears all outputs, including work already staged. *)
Theorem StepSource choose c e o : step choose c e o = transition choose c e.
Proof. destruct e; reflexivity. Qed.

Local Lemma and_true_l (P : Prop) : True /\ P <-> P. Proof. tauto. Qed.

Theorem StepObligations choose c e o :
  step_ok choose c e o <-> transition_ok choose c e.
Proof.
  destruct e;
    cbv beta iota zeta delta [step_ok req_core_step_pump req_core_step_proposals req_core_step_executed
         req_core_step_pre_election req_core_step_campaign req_core_step_pulse
         req_core_step_reconfigure req_core_step_read_request req_core_step_checkpoint
         req_core_step_abort_read req_core_step_message req_core_step_persisted
         req_effects_reset req_write_barrier_blocked];
    rewrite !and_true_l; unfold transition_ok, stopped; destruct (c_state c =? phase_failed);
    try reflexivity; now rewrite and_true_l.
Qed.

Theorem RunStep choose c e o d q s :
  stopped c = false -> excluded c e = false ->
  handle_ok c e empty_effects -> handle c e empty_effects = (d,q,s) ->
  (stopped d = false -> req_core_advance choose d q) ->
  step_ok choose c e o /\ step choose c e o = finish choose d q s.
Proof.
  intros Live Accept Checked E Advance. rewrite StepSource, StepObligations.
  unfold transition_ok, transition. rewrite Live, Accept, E.
  split; [split; auto; destruct (stopped d); auto|reflexivity].
Qed.

Theorem StepFailure choose c e o : stopped c = true ->
  step_ok choose c e o /\ step choose c e o = (c,empty_effects,status_failed).
Proof.
  intro Failed. rewrite StepSource, StepObligations.
  unfold transition_ok, transition. rewrite Failed. auto.
Qed.

Theorem StepBlocked choose c e o : stopped c = false -> ~open_gate c -> crosses e = false ->
  step_ok choose c e o /\ step choose c e o = (c,empty_effects,status_busy).
Proof.
  intros Live Blocked Ordinary. rewrite StepSource, StepObligations.
  unfold transition_ok, transition, excluded, src_write_barrier_blocked.
  unfold open_gate in Blocked. rewrite Live, Ordinary, (proj2 (Nat.eqb_neq _ _) Blocked). split; [exact I|reflexivity].
Qed.

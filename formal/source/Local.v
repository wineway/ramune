Require Export Messages.
Require Import Contracts Threshold.

(* Each handler has a relational postcondition. In particular a non-ok
   status does not make the handler or its continuation a stuttering step. *)
Definition event_action c e :=
  match e with
  | OnPump => pumped c
  | OnProposals p => proposal_action c (proposal_values p)
  | OnExecuted k => execution_action c (executed_through k)
  | OnPreElection => pre_action c
  | OnCampaign => campaign_action c
  | OnPulse => pulse_action c
  | OnReconfigure g => reconfigured c (change_voters g)
  | OnReadRequest => opening c
  | OnCheckpoint v => checkpointed c v
  | OnAbortRead r => canceled c r
  | OnMessage m => message_action c m
  | OnPersisted w => persistence c (done_id w) (done_success w)
  end.

Theorem HandlerSource c e :
  startable c e -> handled c e (event_action c e).
Proof.
  destruct e as [|[ps]|[k]| | | |g| |v|r|m|[t ok]].
  - apply HandlePump.
  - apply HandleProposals.
  - apply HandleExecution.
  - apply HandlePreElection.
  - apply HandleCampaign.
  - apply HandlePulse.
  - apply HandleReconfigure.
  - apply HandleRead.
  - apply HandleCheckpoint.
  - apply HandleCancel.
  - apply HandleMessage.
  - apply HandlePersisted.
Qed.

Inductive local_transition choose c e : core_t -> effects_t -> nat -> Prop :=
| failed_before : stopped c = true -> local_transition choose c e c empty_effects status_failed
| blocked_before : stopped c = false -> excluded c e = true ->
    local_transition choose c e c empty_effects status_busy
| failed_during d q s : startable c e -> handle c e empty_effects = (d,q,s) ->
    event_action c e d q s -> stopped d = true ->
    local_transition choose c e d empty_effects status_failed
| step_taken b r d q s : startable c e -> handle c e empty_effects = (b,r,s) ->
    event_action c e b r s -> stopped b = false ->
    src_core_advance choose b r = (d,q) ->
    movement choose b r d q -> local_transition choose c e d q s.

Theorem LocalSource choose c e o :
  nth_element choose -> operable c -> input_range c e ->
  step_ok choose c e o /\
  let '(d,q,s) := step choose c e o in local_transition choose c e d q s.
Proof.
  intros Law S Range. rewrite StepObligations,StepSource.
  unfold transition_ok,transition.
  destruct (stopped c) eqn:Live;[split;[exact I|now apply failed_before]|].
  destruct (excluded c e) eqn:Gate;[split;[exact I|now apply blocked_before]|].
  assert (Start : startable c e) by (unfold startable;auto).
  destruct (HandlerSource _ _ Start) as [Safe Result].
  destruct (handle c e empty_effects) as [[b r] s] eqn:Call.
  destruct Result as [Event Forward]. unfold finish.
  destruct (stopped b) eqn:Active.
  - split;[auto|exact (failed_during choose c e b r s Start Call Event Active)].
  - destruct (AdvanceSource choose _ r Law (Forward Active)) as [Def Post].
    destruct (src_core_advance choose b r) as [d q] eqn:Advance. split;[auto|].
    exact (step_taken choose c e b r d q s Start Call Event Active Advance Post).
Qed.

(* Timer requests are observable bits of the output. Erasing that bit
   identifies no distinct safety actions, because any future event,
   including another election, is already permitted at the next step. *)
Definition safety_output o := set_out_reset_timeout o false.
Lemma hide_reset o b : safety_output (set_out_reset_timeout o b) = safety_output o.
Proof. reflexivity. Qed.

Theorem ResetErasure choose c e x y :
  step choose c e x = step choose c e y /\
  let '(_,q,_) := step choose c e x in
  (out_io (safety_output q),out_sends (safety_output q),out_apply (safety_output q),
    out_restore (safety_output q),out_readable (safety_output q)) =
  (out_io q,out_sends q,out_apply q,out_restore q,out_readable q).
Proof.
  rewrite !StepSource. split;[reflexivity|].
  destruct (transition choose c e) as [[d q] s]. reflexivity.
Qed.
Theorem RecoveredState o v :
  options_ok o -> disk_ok o v ->
  let c := src_core_core o (erase_disk v) in
  operable c /\ stopped c = false /\ open_gate c.
Proof.
  intros Opt Valid c. pose proof (proj2 (RestartSource _ _ Opt (proj1 Valid))) as Rest.
  fold c in Rest. pose proof (proj1 (proj1 (proj2 (RestartRelation _ _ Opt Valid)))) as R.
  fold c in R. pose proof (restart_frame _ _ _ Rest) as Frame.
  assert (Dur : c_durable c = c_last c) by (rewrite Frame;reflexivity).
  split.
  - constructor;[exact (local_options _ _ R)|exact (local_ring _ _ R)|exact (local_cursors _ _ R)|
      exact (local_cache _ _ R)|exact (restart_index _ _ _ Rest)|exact (local_durable _ _ R)|
      exact (local_quorum _ _ R)|exact (local_window _ _ R)|rewrite Frame;reflexivity|
      exact (local_target _ _ R)|rewrite Frame;reflexivity|rewrite Frame;intro;contradiction|
      rewrite Frame;discriminate|rewrite Frame;discriminate| |rewrite Frame;change (0 <= 4);lia|
      left;exact (restart_gate _ _ _ Rest)|rewrite Frame;reflexivity|rewrite Frame;unfold closed_gate;discriminate|].
    + rewrite Frame. exact (proj1 (proj1 (proj1 (proj1 Valid)))).
    + constructor;[exact (local_ring _ _ R)|exact (local_durable _ _ R)| |].
      * unfold well_formed_heads. intros i I. lia.
      * unfold live_slot. intros i [I _]. lia.
  - rewrite Frame;now split.
Qed.

Corollary InitialTransition choose o e old :
  nth_element choose -> options_ok o ->
  let c := src_core_core o empty_recovery in
  input_range c e ->
  req_core_core o empty_recovery /\ step_ok choose c e old /\
  let '(d,q,s) := step choose c e old in local_transition choose c e d q s.
Proof.
  intros Law Opt c Input.
  destruct (RecoveredState _ _ Opt (blank_disk _ Opt)) as [State _].
  split;[exact (proj1 (InitialSource _ Opt))|].
  exact (LocalSource choose c e old Law State Input).
Qed.

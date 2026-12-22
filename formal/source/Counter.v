Require Export CoreRefinement.
Require Import Contracts Threshold.
Local Opaque ids Quorum.

(* Serial exhaustion is a caller precondition. The generated predicate
   visits only actual increments, including conditional sends within a
   single broadcast. Arithmetic on all other fields is proved separately. *)
Definition no_wrap choose c e o :=
  match e with
  | OnPump => ticks_core_step_pump choose c tt o
  | OnProposals v => ticks_core_step_proposals choose c v o
  | OnExecuted v => ticks_core_step_executed choose c v o
  | OnPreElection => ticks_core_step_pre_election choose c tt o
  | OnCampaign => ticks_core_step_campaign choose c tt o
  | OnPulse => ticks_core_step_pulse choose c tt o
  | OnReconfigure v => ticks_core_step_reconfigure choose c v o
  | OnReadRequest => ticks_core_step_read_request choose c tt o
  | OnCheckpoint v => ticks_core_step_checkpoint choose c v o
  | OnAbortRead v => ticks_core_step_abort_read choose c v o
  | OnMessage v => ticks_core_step_message choose c v o
  | OnPersisted v => ticks_core_step_persisted choose c v o
  end.
Definition defined_step choose c e o := step_ok choose c e o /\ no_wrap choose c e o.
Definition defined_boot o r := req_core_core o r /\ ticks_core_core o r.

Theorem FollowerCounter choose c o :
  c_state c = phase_follower -> no_wrap choose c OnPump o.
Proof.
  intro F. unfold no_wrap,ticks_core_step_pump. cbn beta zeta.
  rewrite F. cbn [phase_follower phase_failed Nat.eqb].
  destruct (src_write_barrier_blocked (c_barrier c)) eqn:Blocked;[exact I|].
  change (if stopped c then True else ticks_core_advance choose c empty_effects).
  unfold ticks_core_advance,stopped,src_write_barrier_state.
  rewrite F,(block_open _ Blocked). exact I.
Qed.
Theorem TicketCounter c op first n o :
  ticks_core_issue c op first n o <-> c_serial c < max_serial.
Proof. reflexivity. Qed.
Theorem ReplicationCounter c i o :
  ticks_core_replicate c i false o <->
    (ready_to_send c i = true -> c_serial c < max_serial).
Proof.
  unfold ticks_core_replicate;cbn beta iota zeta.
  fold (ready_to_send c i);destruct (ready_to_send c i);intuition discriminate.
Qed.
Theorem DefinedTransition s pool goals c xs v e old choose :
  nth_element choose -> coherent s -> authentic s pool -> resident s pool goals c xs v ->
  settled v -> callback_allowed c v e -> supplied c pool e -> no_wrap choose c e old ->
  defined_step choose c e old /\
  let '(d,q,status) := step choose c e old in
  local_transition choose c e d q status /\ advanced_state choose s pool goals c v e d q status.
Proof.
  intros Law C Sent R Ready Allowed Source Limit.
  destruct (CoreRefinement _ _ _ _ _ _ _ old _ Law C Sent R Ready Allowed Source) as [Safe Step].
  split;[now split|exact Step].
Qed.

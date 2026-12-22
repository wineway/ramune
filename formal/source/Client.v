Require Export Handle.
Require Import Cpp Masks.
Local Opaque ids cpp_bit take_ids.

Lemma transmitted_ready c d :
  operable c -> open_gate c -> c_state c = phase_leader ->
  d = with_flights (set_c_change c (c_change d)) (c_serial d) (c_replication d) ->
  c_serial d <= c_serial c + 64 -> rep_ok (c_replication d) -> pipeline d ->
  word (chg_target (c_change d)) -> target_ok d -> proceed d.
Proof.
  intros S Open Leader Frame Limit W P T H _.
  assert (Log : retained d) by (apply (same_storage c);[rewrite Frame;reflexivity|
    rewrite Frame;reflexivity|rewrite Frame;reflexivity|rewrite Frame;reflexivity|exact (state_log _ S)]).
  pose proof (state_cursors _ S) as K.
  apply drive_leader;[rewrite Frame;exact Open|rewrite Frame;exact Leader|].
  constructor;[rewrite Frame;exact (state_options _ S)|exact Log|rewrite Frame;keep_cursors K|
    rewrite Frame;exact (proj2 (state_durable _ S))|exact W|exact P|rewrite Frame;exact (state_quorum _ S)|
    exact T|exact H|rewrite Frame;exact (state_pending _ S)].
Qed.

Lemma transmit_unchanged c d :
  operable c -> open_gate c -> c_state c = phase_leader ->
  d = with_flights c (c_serial d) (c_replication d) ->
  c_serial d <= c_serial c + 64 -> rep_ok (c_replication d) -> pipeline d -> proceed d.
Proof.
  intros S Open Leader Frame Limit W P.
  apply (transmitted_ready _ _ S Open Leader);try assumption.
  - rewrite Frame. destruct c;reflexivity.
  - rewrite Frame. exact (state_target _ S).
  - rewrite Frame. exact (state_policy _ S).
Qed.

Definition pulse_action c d q s :=
  match c_state c with
  | 0 => (d,q,s) = (c,empty_effects,status_not_leader)
  | 1 | 2 => (d,q,s) = (c,election_mail c empty_effects,status_ok)
  | 3 => pulse_post c empty_effects (recipients c) d q /\ s = status_ok
  | _ => (d,q,s) = (c,empty_effects,status_failed)
  end.

Theorem HandlePulse c : startable c OnPulse -> handled c OnPulse (pulse_action c).
Proof.
  intro Start. pose proof (stay _ _ Start) as Still.
  pose proof (may_start _ _ Start eq_refl) as Gate.
  destruct Start as [S [Live _]].
  pose proof (recipient_bound _ (state_quorum _ S) (state_target _ S)) as Size.
  destruct (PulseSource c empty_effects (state_role _ S) (state_log _ S) (state_quorum _ S)
    Gate (state_term _ S) ltac:(intro Leader;split;[exact (state_window _ S)|];
       split;[exact (state_pipeline _ S Leader)|exact (state_target _ S)]))
    as [Def Post].
  split;[exact Def|]. cbn [handle]. destruct (src_core_handle_pulse c tt empty_effects) as [[d q] s].
  split;[exact Post|]. destruct (c_state c) as [|[|[|[|t]]]] eqn:Role;
    try solve [injection Post;intros;subst;exact Still].
  destruct Post as [Beat _]. pose proof (beat_serial _ _ _ _ _ Beat).
  exact (transmit_unchanged _ _ S Gate Role (beat_frame _ _ _ _ _ Beat)
    ltac:(lia) (beat_window _ _ _ _ _ Beat) (beat_pipe _ _ _ _ _ Beat)).
Qed.

Definition reconfigured c goal d q s :=
  s = change_status c goal /\
  if s =? status_ok
  then enrolled (catch_up c goal) empty_effects (learners c goal) d q /\
       c_change d = mk_membership_change goal (c_last c)
  else d = c /\ q = empty_effects.

Theorem HandleReconfigure c ev :
  startable c (OnReconfigure ev) -> handled c (OnReconfigure ev) (reconfigured c (change_voters ev)).
Proof.
  intro Start. pose proof (stay _ _ Start) as Still.
  pose proof (may_start _ _ Start eq_refl) as Gate.
  destruct Start as [S [Live [_ Width]]].
  pose proof (learner_bound c _ Width) as Size.
  destruct (ReconfigureSource c ev empty_effects (state_log _ S) (state_quorum _ S)
    (state_target _ S) Width ltac:(intro Leader;split;[exact (state_window _ S)|];
      exact (state_pipeline _ S Leader))) as [Def Post].
  split;[exact Def|]. cbn [handle]. destruct (src_core_handle_reconfigure c ev empty_effects) as [[d q] s].
  split;[exact Post|]. destruct Post as [Status Post]. destruct (Nat.eqb_spec s status_ok) as [Ok|No].
  2: { now destruct Post as [-> _]. }
  rewrite Ok in Status. symmetry in Status. pose proof (state_log _ S) as Log.
  pose proof (proj1 (proj1 (ChangeAdmission _ _ Log) Status)) as Leader.
  pose proof (new_target _ _ Log (state_quorum _ S) (state_target _ S) Status) as Target.
  destruct Post as [Peers Change]. pose proof (learner_frame _ _ _ _ _ Peers) as Frame.
  pose proof (learner_serial _ _ _ _ _ Peers) as Bound.
  apply (transmitted_ready _ _ S Gate Leader);[rewrite Change;exact Frame|
    change (c_serial (catch_up c (change_voters ev))) with (c_serial c) in Bound;lia|exact (learner_window _ _ _ _ _ Peers)|
    exact (learner_pipe _ _ _ _ _ Peers)|rewrite Change;exact Width|rewrite Frame;exact Target].
Qed.
Lemma offer_order c ps d q :
  operable c -> open_gate c -> admissible c ps -> offered c ps d q -> proceed d.
Proof.
  intros S Gate Can Offer _.
  pose proof (proposal_role _ _ Can) as Role.
  pose proof (offer_frame _ _ _ _ Offer) as Frame.
  destruct Offer as [Stage Sent].
  set (b := stage_data c ps) in *.
  pose proof (stage_valid _ _ _ Stage) as Log.
  pose proof (stage_frame _ _ _ Stage) as Base.
  pose proof (state_cursors _ S) as [A B C Busy].
  assert (L : c_last c <= c_last b) by (rewrite Base;apply Nat.le_add_r).
  assert (K : cursors b) by (constructor;[rewrite Base;exact A|rewrite Base;exact B|
    change (c_commit b <= c_last b);apply Nat.le_trans with (m:=c_last c);[rewrite Base;exact C|exact L]|
    rewrite Base;exact Busy]).
  assert (D : c_durable b <= c_last b).
  { apply Nat.le_trans with (m:=c_last c);[rewrite Base;exact (proj2 (state_durable _ S))|exact L]. }
  assert (Primary : leader_state b).
  { constructor;[rewrite Base;exact (state_options _ S)|exact Log|exact K|exact D|
      rewrite Base;exact (state_window _ S)| |rewrite Base;exact (state_quorum _ S)|
      rewrite Base;exact (state_target _ S)|rewrite Base;exact (state_policy _ S)|
      rewrite Base;exact (state_pending _ S)].
    apply (pipeline_next c b (state_pipeline _ S Role));[rewrite Base;reflexivity|exact L]. }
  pose proof (proj1 (proj2 (stage_fields _ _ _ Stage))) as Serial.
  unfold data_packets in Sent. fold b in Sent. rewrite <-Serial in Sent.
  apply drive_leader;[rewrite Frame;exact Gate|rewrite Frame;exact Role|
    exact (primary_sent _ _ _ _ _ Primary Sent)].
Qed.

Definition proposal_action c ps d q s :=
  s = rejection c ps /\ (s = status_ok <-> admissible c ps) /\
    if s =? status_ok then offered c ps d q else d = c /\ q = empty_effects.

Theorem HandleProposals c ps :
  startable c (OnProposals (mk_proposals ps)) ->
  handled c (OnProposals (mk_proposals ps)) (proposal_action c ps).
Proof.
  intro Start. pose proof (stay _ _ Start) as Still.
  pose proof (may_start _ _ Start eq_refl) as Gate. destruct Start as [S _].
  destruct (ProposalHandler c ps empty_effects (state_send _ S) Gate eq_refl) as [Def Post].
  split;[exact Def|]. cbn [handle]. destruct (src_core_handle_proposals c _ _) as [[d q] s].
  destruct Post as [Status Post]. assert (Can : s = status_ok <-> admissible c ps)
    by (rewrite Status;apply proposal_criteria).
  split;[unfold proposal_action;auto|]. destruct (Nat.eqb_spec s status_ok) as [Ok|Rejected].
  - exact (offer_order _ _ _ _ S Gate (proj1 Can Ok) Post).
  - now destruct Post as [-> _].
Qed.

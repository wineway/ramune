Require Import Safety Library Trial ThreeReplicas.

(* Keep voter 2's replies in the network. Voters 1 and 3 can commit both
   slots. A retry to voter 2 will start at the newly compacted boundary. *)
Definition checkpoint_one := mk_snapshot 1 1 (mk_configuration 7 0) 0 [].
Definition publish_one := ballots ++ removelast pipeline_two ++
  [persist 1;complete 1;persist 1;complete 1;
   call 1 (OnExecuted (mk_executed 1));call 1 (OnExecuted (mk_executed 2));
   call 1 (OnCheckpoint (mk_checkpoint (Some checkpoint_one)));persist 1;complete 1].
Definition transfer_one := publish_one ++ [call 1 OnPulse;deliver 0].
Definition restore_one := transfer_one ++ [persist 2;complete 2;restart 2 (after_loss 2)].
Definition apply_tail := restore_one ++ [deliver 0;deliver 0;call 2 (OnExecuted (mk_executed 2))].
Definition second_at script := engine (machines (snd (sample script)) 2).
Definition last_effect script :=
  match rev (fst (sample script)) with
  | run_core _ _ _ _ _ _ q _ :: _ => q
  | _ => empty_effects
  end.

Local Transparent log_limit max_capacity.
Lemma transfer_enabled : executable (initial_group three) apply_tail.
Proof.
  lazy. pose proof high_limit.
  repeat first [match goal with |- options_ok ?o => apply (after_loss_ok (opt_self o)) end|split];
    cbn [opt_self];try solve [lia|now left|discriminate].
  all: try solve [intros w tail E;try discriminate;
    injection E as <- <-;cbn [io_id];intros Cases;
    repeat destruct Cases as [Fail|Cases];try discriminate;contradiction].
  all: try solve [intros t Cases;repeat destruct Cases as [<-|Cases];try discriminate;contradiction].
Qed.
Definition replay_log := fst (sample apply_tail).
Definition replay_group := snd (sample apply_tail).

Theorem MatchingTransfer :
  let before := second_at publish_one in let issued := last_effect transfer_one in
  let restored := second_at restore_one in let after := second_at apply_tail in
  execution three replay_log replay_group /\
  c_commit before = 0 /\ c_durable before = 2 /\
  io_type (out_io issued) = operation_install /\ out_sends issued = [] /\
  io_retain_suffix (out_io issued) = true /\ io_checkpoint (out_io issued) = Some checkpoint_one /\
  c_base restored = Some checkpoint_one /\ c_applied restored = 1 /\
  c_last restored = 2 /\ c_durable restored = 2 /\ src_core_view restored 2 1 = [chosen] /\
  c_commit after = 2 /\ c_applied after = 2 /\
  labels_of replay_log =
    [(1,span_out (mk_application 1 [first_term]));(1,executed_out 1);
     (1,span_out (mk_application 2 [chosen]));(1,executed_out 2);
     (2,restore_out checkpoint_one);(2,restore_out checkpoint_one);
     (2,span_out (mk_application 2 [chosen]));(2,executed_out 2)].
Proof.
  intros before issued restored after. split.
  - unfold replay_log,replay_group,sample. exact (Realizable three apply_tail transfer_enabled).
  - lazy;repeat split.
Qed.

(* The restored replica applies the command submitted immediately after
   the election, even though that proposal predates the checkpoint. *)
Theorem RecoveredProposal :
  let a := campaign_id 1 1 in
  exists s events, simulates three 1 7 replay_log replay_group s events /\
    history_safety s replay_log replay_group events /\
    authored_data s a 2 chosen /\
    forall k, input_at replay_log a 2 chosen k <-> k = length ballots.
Proof.
  intro a.
  destruct (SourceSafety _ _ _ _ _ common_setup (proj1 MatchingTransfer))
    as [_ [_ [s [events [Sim [_ [_ [_ Safe]]]]]]]].
  destruct (exact_inputs _ _ _ _ Safe a 2 chosen) as [[_ From] Unique].
  assert (At : input_at replay_log a 2 chosen (length ballots)).
  { exists (fst (at_core (snd (sample ballots)) 1 (OnProposals (mk_proposals [[17;0;255]])))).
    split;[lazy;reflexivity|]. lazy;split;[reflexivity|].
    exists 0,[17;0;255]. lazy;repeat split. }
  exists s,events. split;[exact Sim|]. split;[exact Safe|].
  split;[exact (From (ex_intro _ _ At))|]. intros k. split;[intro Other;exact (Unique _ _ Other At)|].
  intros ->. exact At.
Qed.

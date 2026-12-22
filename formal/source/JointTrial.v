Require Import Safety Library Trial ThreeReplicas.

(* The old and new voter sets are disjoint. The learner first persists
   a newer term. A repeated delivery then starts log replication. *)
Definition solo n := set_opt_initial (three n) 1.
Definition learn := [call 1 OnCampaign;persist 1;complete 1;persist 1;complete 1;
  call 1 (OnExecuted (mk_executed 1));call 1 (OnReconfigure (mk_reconfigure 2))].
Definition trial events := run (initial_group solo) events.
Local Transparent log_limit max_capacity.
Definition build_joint := learn ++
  [deliver 0;persist 2;complete 2;deliver 1;persist 2;complete 2;deliver 0;
   persist 1;complete 1;deliver 0;persist 2;complete 2;call 1 OnReadRequest;deliver 0].
(* The queued confirmation from the old family arrives only after the
   joint ACK has started an exclusive final append. *)
Definition joint_ack := build_joint ++ [deliver 2].
Definition transfer := joint_ack ++
  [persist 1;complete 1;deliver 1;deliver 0;persist 2;complete 2;deliver 0].
Definition outcome_at e := engine (machines (snd (trial e)) 1).
Definition ack_output :=
  match rev (fst (trial joint_ack)) with
  | run_core _ _ _ _ _ _ q _ :: _ => q
  | _ => empty_effects
  end.
Definition removed_log := fst (trial transfer).
Definition removed_group := snd (trial transfer).
Lemma solo_ok : group_options solo 1 1.
Proof.
  constructor;try reflexivity.
  - unfold quorum_ok,founding,word. cbn [cfg_voters cfg_next];repeat split;discriminate.
  - intros n N. destruct (three_ok _ N).
    constructor;try assumption;split;[unfold word;reflexivity|discriminate].
Qed.

Lemma removal_enabled : executable (initial_group solo) transfer.
Proof.
  lazy. pose proof high_limit.
  repeat split;try solve [lia|now left|discriminate].
Qed.
Definition joint_entry := mk_entry 1 kind_joint (mk_configuration 1 2) [].
Definition final_entry := mk_entry 1 kind_final (mk_configuration 2 0) [].

Theorem OneAcknowledgment :
  let before := outcome_at build_joint in let after := outcome_at joint_ack in
  c_config before = mk_configuration 1 2 /\ c_commit before = 1 /\
  pending_round (c_read before) = 6 /\
  c_commit after = 2 /\ c_durable after = 2 /\ c_last after = 3 /\
  closed_gate after /\ c_config_index after = 3 /\ c_config after = mk_configuration 2 0 /\
  c_read after = empty_pending_read /\ out_readable ack_output = empty_read_barrier /\
  out_apply ack_output = empty_application /\ io_type (out_io ack_output) = operation_append /\
  io_id (out_io ack_output) = mk_ticket 1 7 3 /\ io_batch (out_io ack_output) = [final_entry].
Proof. lazy;repeat split. Qed.

Theorem LeaderRemoval :
  let c := outcome_at transfer in
  execution solo removed_log removed_group /\
  c_state c = phase_follower /\ c_applied c = 1 /\ c_dispatched c = 2 /\ c_commit c = 3 /\
  queries removed_log = [read_at (campaign_id 1 1) 6 1 2] /\
  commitments removed_log =
    [committed_at (campaign_id 1 1) 1 1 [1];committed_at (campaign_id 1 1) 2 2 [1;2];
     committed_at (campaign_id 1 1) 3 3 [2]] /\
  labels_of removed_log =
    [(1,span_out (mk_application 1 [first_term]));(1,executed_out 1);
     (2,span_out (mk_application 1 [first_term]));(1,span_out (mk_application 2 [joint_entry]))].
Proof.
  intro c;split.
  - unfold removed_log,removed_group,trial. exact (Realizable solo transfer removal_enabled).
  - lazy;repeat split.
Qed.

Theorem RemovedHistory :
  exists s events, simulates solo 1 1 removed_log removed_group s events /\
    history_safety s removed_log removed_group events /\
    rev (map verdict_id (decisions s)) =
      [committed_at (campaign_id 1 1) 1 1 [1];committed_at (campaign_id 1 1) 2 2 [1;2];
       committed_at (campaign_id 1 1) 3 3 [2]].
Proof.
  destruct LeaderRemoval as [Run [_ [_ [_ [_ [_ [Decisions _]]]]]]].
  destruct (SourceSafety _ _ _ _ _ solo_ok Run) as [_ [_ [s [events [Sim [_ [_ [_ Safe]]]]]]]].
  exists s,events. split;[exact Sim|]. split;[exact Safe|].
  rewrite <-(proj2 (calls_agree _ _ _ _ Safe)). exact Decisions.
Qed.

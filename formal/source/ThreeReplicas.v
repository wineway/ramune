Require Import Safety Library Trial.

(* The leader's own two log writes are still pending when both followers
   acknowledge. Only the hard-state ballot is durable on the leader. *)
Definition three n := mk_options 1 n 7 1 8 4 4 2 1 64 false.
Definition after_loss n := set_opt_incarnation (three n) 2.
Definition ballots := [call 1 OnCampaign;persist 1;complete 1;
    deliver 0;persist 2;complete 2;deliver 2;persist 3;complete 3;deliver 0].
Definition pipeline_two := [call 1 (OnProposals (mk_proposals [[17;0;255]]));
    deliver 2;deliver 3;deliver 0;deliver 1;
    persist 2;complete 2;persist 2;complete 2;
    persist 3;complete 3;persist 3;complete 3;
    deliver 0;deliver 2].
Definition finish_read := [call 1 (OnExecuted (mk_executed 1));call 1 (OnExecuted (mk_executed 2));
    call 1 OnReadRequest;deliver 0;deliver 0].
Definition power_cut := [restart 1 (after_loss 1);restart 2 (after_loss 2);restart 3 (after_loss 3)].
Definition fast_path := ballots ++ pipeline_two ++ finish_read.
Definition sample cmds := run (initial_group three) cmds.
Definition at_cut := sample fast_path.
Definition recovered := sample (fast_path ++ power_cut).

Lemma three_ok n : node n -> options_ok (three n).
Proof.
  intros N. pose proof machine_bounds.
  constructor;try exact N;try solve [split;[unfold word;reflexivity|discriminate]].
  all: cbn [three opt_group opt_incarnation opt_capacity opt_batch opt_window opt_pipeline
            opt_apply_budget opt_snapshot_limit];lia.
Qed.
Lemma common_setup : group_options three 1 7.
Proof.
  constructor;try reflexivity;[|apply three_ok]. unfold quorum_ok,founding,word.
  cbn [cfg_voters cfg_next];repeat split;discriminate.
Qed.

Lemma high_limit : 64 <= max_serial.
Proof. pose proof machine_bounds;lia. Qed.

Local Transparent log_limit max_capacity.

Lemma after_loss_ok n : node n -> options_ok (after_loss n).
Proof.
  intro N. destruct (three_ok _ N). constructor;try assumption. cbn [after_loss set_opt_incarnation opt_incarnation];lia.
Qed.

Theorem ScriptEnabled : executable (initial_group three) (fast_path ++ power_cut).
Proof.
  lazy. pose proof high_limit.
  repeat first [match goal with |- options_ok ?o => apply (after_loss_ok (opt_self o)) end|split];cbn [opt_self];try solve [lia|now left|discriminate].
  all: try solve [intros w tail E;try discriminate;
    injection E as <- <-;cbn [io_id];intros Cases;
    repeat destruct Cases as [Fail|Cases];try discriminate;contradiction].
  all: intros t Cases;repeat destruct Cases as [<-|Cases];try discriminate;contradiction.
Qed.
Definition chosen := mk_entry 1 kind_data empty_configuration [17;0;255].
Definition first_term := mk_entry 1 kind_noop empty_configuration [].
Definition applied_trace :=
  [(1,span_out (mk_application 1 [first_term]));(1,executed_out 1);
   (1,span_out (mk_application 2 [chosen]));(1,executed_out 2);
   (1,read_out 1 (mk_read_barrier 8 2) 2)].
Definition before_power_loss := engine (machines (snd at_cut) 1).
Definition from_media n := engine (machines (snd recovered) n).

Theorem FastPath :
  c_commit before_power_loss = 2 /\ c_applied before_power_loss = 2 /\
  c_durable before_power_loss = 0 /\
  commitments (fst at_cut) = [committed_at (campaign_id 1 1) 2 2 [2;3]] /\
  queries (fst at_cut) = [read_at (campaign_id 1 1) 8 2 2] /\
  labels_of (fst at_cut) = applied_trace.
Proof. lazy;repeat split. Qed.

Theorem GroupPowerCut :
  execution three (fst recovered) (snd recovered) /\
  labels_of (fst recovered) = applied_trace /\
  c_last (from_media 1) = 0 /\
  src_core_view (from_media 2) 1 2 = [first_term;chosen] /\
  src_core_view (from_media 3) 1 2 = [first_term;chosen].
Proof.
  split.
  - unfold recovered,sample. exact (Realizable three (fast_path ++ power_cut) ScriptEnabled).
  - lazy;repeat split.
Qed.

Theorem ReachableHistory :
  exists s events, simulates three 1 7 (fst recovered) (snd recovered) s events /\
    history_safety s (fst recovered) (snd recovered) events /\
    length (decisions s) = 1 /\ length (invocations s) = 1.
Proof.
  destruct (SourceSafety _ _ _ _ _ common_setup (proj1 GroupPowerCut)) as
    [_ [_ [s [events [Sim [_ [_ [_ Safe]]]]]]]].
  exists s,events. split;[exact Sim|]. split;[exact Safe|].
  destruct (calls_agree _ _ _ _ Safe) as [Q C].
  assert (Calls : length (queries (fst recovered)) = 1) by (lazy;reflexivity).
  assert (D : length (commitments (fst recovered)) = 1) by (lazy;reflexivity).
  rewrite Q,length_rev,length_map in Calls. rewrite C,length_rev,length_map in D.
  now split.
Qed.

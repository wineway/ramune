Require Export SiteModels BufferSafety PowerSafety OfferOrder Initialization.
Local Opaque ids Quorum tip.

(* These are the conclusions of Safety!ProtocolSafety, specialized to
   the application, power and read projections of an execution. All
   inputs to the TLA+ implications are separately proved below. *)
Record history_safety (s : world) actions cluster events : Prop := {
  local_variables_safe : definite_assignment local_accesses;
  history_inputs : THistoryInputs s;
  local_rules : TLocalRules s;
  global_rules : TRules s;
  exact_contents : TLogContents s (command_at s);
  elections_safe : forall t, TConsensus s t;
  committed_prefixes : forall d f, In d (decisions s) -> In f (decisions s) ->
    position d <= position f -> TSame s (custodian d) (custodian f) (position d);
  log_matching : forall a b k, In a (elections s) -> In b (elections s) ->
    1 <= k <= tip s a -> k <= tip s b ->
    period (who s a k) = period (who s b k) -> TSame s a b k;
  observations_safe : forall d f a b k, In d (decisions s) -> In f (decisions s) ->
    TObserve s a k d -> TObserve s b k f -> TSame s a b k;
  rsm_refinement : TSpec s (playback s events) /\ TRsmSpec s (playback s events) /\
    forall i, TRsmSafety s (playback s events i);
  local_models : forall n, node n -> let b := machines cluster n in
    site_models s (engine b) (backend b) (network cluster);
  public_queries : forall n, node n -> query_contract s (engine (machines cluster n));
  borrowed_ranges : Forall application_call actions;
  borrowed_messages_and_writes : Forall checked_buffers actions;
  all_outputs : forall i n event, nth_error (labels_of actions) i = Some (n,event) ->
    exists d, output_witness s events i n event d;
  all_batches : forall i n a j e p m b q f,
    nth_error (labels_of actions) i = Some (n,span_out a) -> nth_error (app_batch a) j = Some e ->
    nth_error (labels_of actions) p = Some (m,span_out b) -> nth_error (app_batch b) q = Some f ->
    app_first a + j = app_first b + q -> e = f;
  admitted_inputs : Forall checks_inputs actions;
  exact_inputs : forall a i e,
    (authored_data s a i e <-> exists k, input_at actions a i e k) /\
    (forall j k, input_at actions a i e j -> input_at actions a i e k -> j = k);
  inputs_precede_application : forall prefix emit more n span j e,
    actions = prefix ++ emit :: more -> In (n,span_out span) (output_labels emit) ->
    nth_error (app_batch span) j = Some e -> entry_type e = kind_data ->
    prior_input s actions prefix (app_first span + j) e;
  all_reads : forall i n epoch r k,
    nth_error (labels_of actions) i = Some (n,read_out epoch r k) ->
    exists m voters, used s (campaign_id epoch n) (rd_round r) m /\
      rd_round r <> 0 /\ rd_index r = position (proof_decision m) /\
      evidence_read s m voters k /\ TTiming s (reported m voters k) /\
      successful_read s (reported m voters k);
  calls_agree : queries actions = rev (map mark_id (invocations s)) /\
    commitments actions = rev (map verdict_id (decisions s));
  invocation_precedes_response : forall prefix more n epoch r k,
    actions = prefix ++ more -> In (n,read_out epoch r k) (labels_of prefix) ->
    ordered_read s prefix n epoch r k;
  all_images : forall d, In d (decisions s) ->
    power_run s d /\ Quorum (TCF s d) (signers d) = true /\
      forall n, In n (signers d) -> backed_image s cluster n d
}.

Theorem ProtocolSafety setup gid g actions cluster s events :
  simulates setup gid g actions cluster s events -> history_safety s actions cluster events.
Proof.
  intro Sim.
  destruct (now_related _ _ _ _ _ _ _ Sim) as [Group Play].
  pose proof (archive_ok _ (group_world _ _ _ Group)) as R.
  destruct (RegistryProjection _ R) as [Inputs [Bytes Timing]].
  destruct (HistoryProjection _ Inputs) as [Local Global].
  pose proof (input_laws _ Inputs) as H.
  constructor.
  - exact LocalInitialization.
  - exact Inputs.
  - exact Local.
  - exact Global.
  - exact Bytes.
  - exact (ElectionSafety _ H).
  - intros;now apply CommittedPrefixes.
  - intros;now apply LogMatching.
  - intros;exact (StateMachineSafety _ _ _ _ _ _ H H0 H1 H2 H3).
  - pose proof (ApplicationProjection _ _ (endpoints _ (known_origins _ H)) (proj1 (proj2 Play))) as App.
    pose proof (AbstractRefines _ _ H App) as Rsm.
    split;[exact App|split;[exact Rsm|exact (AbstractSafe _ _ Rsm)]].
  - intros n N. exact (SiteModels _ _ _ _ Group N).
  - intros n N. exact (QuerySafety _ _ _ _ _ _ _ _ Sim N).
  - exact (ApplicationLifetimes _ _ _ _ _ _ _ Sim).
  - apply BufferLifetimes. exact (proj1 (proj2 (PrefixVerified _ _ _ _ _ _ _ Sim))).
  - intros i n event At. exact (OutputProjection _ _ _ _ _ _ R Play At).
  - intros i n a j e p m b q f. exact (SameApplicationBytes _ _ _ _ _ _ _ _ _ _ _ _ _ R Play).
  - exact (AcceptedInputs _ _ _ _ _ _ _ Sim).
  - intros a i e. exact (InputHistory _ _ _ _ _ _ _ a i e Sim).
  - intros prefix emit more n span j e ->. exact (ProposalOrder _ _ _ _ _ _ _ _ _ _ _ _ _ Sim).
  - intros i n t r k At. exact (SuccessfulRead _ _ _ _ _ _ _ _ R Play At).
  - exact (RawRecords _ _ _ _ _ _ _ Sim).
  - intros prefix more n epoch r k ->. exact (ReadOrder _ _ _ _ _ _ _ _ _ _ _ _ Sim).
  - intros d D. exact (GroupSurvival _ _ _ _ _ _ _ _ Sim D).
Qed.

(* No invariant, log consistency, election, history or read certificate
   occurs in the hypotheses. The caller supplies only a concrete run. *)
Theorem SourceSafety setup gid g actions cluster :
  group_options setup gid g -> execution setup actions cluster ->
  (forall n, node n -> defined_boot (setup n) empty_recovery) /\
  Forall call_verified actions /\
  exists s events, simulates setup gid g actions cluster s events /\
    genesis_mask s = g /\ related_group gid s cluster /\
    playback_of s (labels_of actions) events /\ history_safety s actions cluster events.
Proof.
  intros Boot Run.
  destruct (ExecutionRefinement _ _ _ _ _ Boot Run) as [s [events Sim]].
  destruct (PrefixVerified _ _ _ _ _ _ _ Sim) as [_ [Calls Genesis]].
  destruct (now_related _ _ _ _ _ _ _ Sim) as [Group Play].
  split;[exact (proj1 (InitializeGroup _ _ _ Boot))|]. split;[exact Calls|].
  exists s,events. split;[exact Sim|]. split;[exact Genesis|]. split;[exact Group|].
  split;[exact Play|exact (ProtocolSafety _ _ _ _ _ _ _ Sim)].
Qed.

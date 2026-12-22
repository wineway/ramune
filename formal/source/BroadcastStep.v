Require Export PrimaryStep.
Local Opaque ids Quorum.

Lemma send_effects s pool goals v c o d q xs ns :
  replica s (stream pool o) goals c xs (emit_io v o) -> c_state c = phase_leader ->
  authentic s (out_sends o) -> Forall node ns ->
  transmitted c o (packets c (c_serial c) ns) d q ->
  effects_state s pool goals v d q xs.
Proof.
  intros R Role Auth N T. pose proof (replica_office _ _ _ _ _ _ R) as A.
  pose proof (phase_window _ _ _ _ _ A) as W.
  pose proof (phase_serving _ _ _ _ _ A Role) as L.
  pose proof (local_retained _ _ _ (replica_log _ _ _ _ _ _ R)) as Log.
  split.
  - replace (emit_io v q) with (emit_io v o) by (rewrite (wire_out _ _ _ _ _ T);reflexivity).
    apply (sent_step _ _ _ _ _ _ _ _ R Role (wire_frame _ _ _ _ _ T)).
    + rewrite (wire_serial _ _ _ _ _ T);apply Nat.le_add_r.
    + exact (wire_ready _ _ _ _ _ T).
    + exact (IssueOrder _ _ _ _ _ Log W (leads_order _ _ _ _ _ L) T).
    + exact (traffic_wire c pool o ns d q (leads_packets _ _ _ _ _ L) Log W T).
  - exact (append_out _ _ _ _ _ _ _ (replica_sender _ _ _ _ _ _ R Role) W N Auth T).
Qed.

Definition plain_effects o :=
  out_sends o = [] /\ out_apply o = empty_application /\ out_readable o = empty_read_barrier /\
  out_restore o = None.
Lemma handler_after_write s pool goals c xs v es b o d q ns input :
  coherent s -> replica s pool goals c xs v -> c_state c = phase_leader -> open_gate c ->
  primary_append c b es -> Forall (ordinary_in (key_here c)) es ->
  plain_effects o -> out_io o = owner_write c es -> Forall node ns ->
  transmitted b o (packets b (c_serial b) ns) d q ->
  records_data s (batch_writes s (key_here c) es) input ->
  handler_with s pool goals c v 0 d q None input.
Proof.
  intros C R Role O App Plain [Sends [Apply [Read Restore]]] IO Names T NewData.
  destruct (WriteOrdinary _ _ _ _ _ _ _ _ C R Role O App Plain)
    as [Z [By [Dec New]]].
  set (z := carry s (batch_writes s (key_here c) es)) in *.
  pose proof (primary_record _ _ _ App) as B.
  assert (Device : emit_io v o = enqueue v (owner_write c es)) by (apply emit_given;[exact IO|discriminate]).
  assert (Pool : stream pool o = pool) by (unfold stream;now rewrite Sends).
  split.
  - rewrite (wire_frame _ _ _ _ _ T),(wire_out _ _ _ _ _ T).
    apply unchanged_application;[rewrite B;repeat split|exact Apply|exact Read|exact Restore].
  - exists z,(xs ++ author_entries (key_here c) es). split;[exact Z|]. split;[exact By|].
    split;[split;[exact Dec|split;[reflexivity|exact NewData]]|].
    apply (send_effects _ _ _ _ b o _ _ _ ns);[now rewrite Pool,Device|rewrite B;exact Role|
      rewrite Sends;constructor|exact Names|exact T].
Qed.

Lemma compose_handler s z pool goals c b v d q :
  coherent z -> changes_at (here c) s z -> movement_record s z None -> same_application c b ->
  handler_post z pool goals b v 0 d q -> handler_post s pool goals c v 0 d q.
Proof.
  intros C By [Dec [Mark NoData]] Same Post.
  destruct (handler_shift _ _ _ _ _ _ _ _ _ Same Post)
    as [Before [f [ys [Valid [After [[Votes [Marks Added]] State]]]]]].
  split;[exact Before|]. exists f,ys. split;[exact Valid|].
  split;[exact (change_trans _ _ _ _ By After)|]. split;[|exact State].
  split;[exact (eq_trans Votes Dec)|]. split;[exact (eq_trans Marks Mark)|].
  exact (no_offers _ _ (no_data_trans _ _ _ NoData (without_offers _ _ Added))).
Qed.

Lemma data_stage c ps d : retained c -> staged c ps d -> 0 < length ps ->
  primary_append c d (data_batch c ps).
Proof.
  intros Log A Positive. pose proof (staged_ticket _ _ _ A Positive) as Ticket.
  destruct A as [F Valid Prior New].
  constructor.
  - replace (c_last d) with (c_last c + length ps) by (rewrite F;reflexivity);exact F.
  - exact Valid.
  - apply (suffix_grow _ _ _ Log).
    + rewrite F;reflexivity.
    + rewrite F. unfold data_batch;rewrite length_map;reflexivity.
    + intros i I;exact (proj1 (Prior _ I)).
    + intros j e E. unfold data_batch in E. rewrite nth_error_map in E.
      destruct (nth_error ps j) as [p|] eqn:At;[|discriminate].
      injection E as <-;exact (proj1 (New _ _ At)).
  - unfold data_write in Ticket;rewrite Nat.add_1_r in Ticket;exact Ticket.
Qed.
Lemma data_ordinary c ps :
  admissible c ps -> Forall (ordinary_in (key_here c)) (data_batch c ps).
Proof.
  intro A. pose proof (payload_safe c ps (proposal_data _ _ A)) as Valid.
  rewrite Forall_forall in Valid|- *. intros e E. specialize (Valid _ E).
  apply in_map_iff in E as [p [<- _]]. split;[reflexivity|split;[exact Valid|]].
  split;[left;reflexivity|reflexivity].
Qed.

Theorem ProposalReplica s pool goals c xs v ps d q status :
  coherent s -> replica s pool goals c xs v -> open_gate c ->
  proposal_action c ps d q status ->
  handler_with s pool goals c v 0 d q None (source_offer c (OnProposals (mk_proposals ps)) status).
Proof.
  intros C R O [_ [Good E]]. cbn [source_offer proposal_values].
  destruct (Nat.eqb_spec status status_ok) as [Accept|Reject].
  2: { destruct E as [-> ->];exact (no_action _ _ _ _ _ _ C R). }
  apply Good in Accept. destruct E as [Staged Sent].
  pose proof (data_stage _ _ _ (local_retained _ _ _ (replica_log _ _ _ _ _ _ R)) Staged
    (proj1 (proposal_size _ _ Accept))) as App.
  apply (handler_after_write _ _ _ _ _ _ _ _ (set_out_io empty_effects (data_write c ps)) _ _
    (recipients c) _ C R (proposal_role _ _ Accept) O App (data_ordinary _ _ Accept)).
  - repeat split.
  - change (data_write c ps = owner_write c (data_batch c ps)). unfold data_write;now rewrite Nat.add_1_r.
  - exact (replica_targets _ _ _ _ _ _ C R).
  - rewrite (proj1 (proj2 (stage_fields _ _ _ Staged))). exact Sent.
  - destruct (leads_log _ _ _ _ _ (phase_serving _ _ _ _ _
      (replica_office _ _ _ _ _ _ R) (proposal_role _ _ Accept))) as [A Tape].
    assert (Length : tip s (key_here c) = c_last c).
    { unfold tip. rewrite Tape. exact (local_length _ _ _ (replica_log _ _ _ _ _ _ R)). }
    rewrite <-Length. exact (BatchOrigins _ _ ps (archive_ok _ C) A).
Qed.

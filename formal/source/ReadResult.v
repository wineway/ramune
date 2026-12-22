Require Export OpenRead.
Local Opaque ids Quorum.

Theorem ConfirmationWitness s c m d :
  coherent s -> read_backed s c -> certified s m -> msg_to m = here c ->
  msg_type m = rpc_confirmed -> confirmation_action c m d -> read_backed s d.
Proof.
  intros C Back Valid To Kind [Frame [_ [Tag [Cut [_ Add]]]]] Active.
  rewrite Tag in Active. destruct (Back Active) as [r [U [End [Before [Cfg Signed]]]]].
  exists r. rewrite Frame. cbn [c_read set_c_read]. rewrite Tag,Cut.
  split;[exact U|]. split;[exact End|]. split;[exact Before|]. split;[exact Cfg|].
  intros i I. apply Add in I as [Old|[Check ->]];[auto|].
  unfold counts,Round_Counts in Check. rewrite !andb_true_iff,!Nat.eqb_eq in Check.
  unfold certified in Valid;rewrite Kind in Valid. cbn [rpc_confirmed] in Valid.
  unfold target_key in Valid. rewrite To,(proj2 (proj1 Check)),(proj2 Check) in Valid.
  destruct Valid as [m' [Call When]]. rewrite (call_unique _ C _ _ _ _ U Call). exact When.
Qed.

Theorem ConfirmReplica s pool goals c xs v m d :
  coherent s -> replica s pool goals c xs v -> c_state c = phase_leader ->
  certified s m -> msg_to m = here c -> msg_type m = rpc_confirmed -> confirmation_action c m d ->
  handler_post s pool goals c v 0 d empty_effects.
Proof.
  intros C R Leader Valid To K E.
  pose proof (replica_office _ _ _ _ _ _ R) as A.
  pose proof (phase_serving _ _ _ _ _ A Leader) as L.
  pose proof (ConfirmationWitness _ _ _ _ C (leads_read _ _ _ _ _ L) Valid To K E) as Read.
  destruct E as [Frame [Width _]].
  apply (plain_handler _ _ _ _ _ _ _ xs);try reflexivity;
    [rewrite Frame;repeat split|exact C| |constructor].
  change (replica s pool goals d xs v).
  apply (same_replica _ _ _ _ _ _ _ _ _ R);try (rewrite Frame;reflexivity).
  - rewrite Frame;constructor;auto.
  - left;rewrite Frame;reflexivity.
  - apply leader_authority.
    + rewrite Frame;exact Leader.
    + rewrite Frame;exact (phase_window _ _ _ _ _ A).
    + rewrite Frame;exact (phase_mask _ _ _ _ _ A).
    + apply (serving_same _ _ _ _ _ _ _ L);try assumption;try (rewrite Frame;reflexivity).
      * rewrite Frame;exact (leads_order _ _ _ _ _ L).
      * apply (traffic_frame c _ _ _ (leads_packets _ _ _ _ _ L) (incl_refl _));rewrite Frame;reflexivity.
Qed.

Definition reported_read s c o :=
  out_readable o = empty_read_barrier \/
  exists m voters, used s (key_here c) (rd_round (out_readable o)) m /\
    rd_round (out_readable o) <> 0 /\ rd_index (out_readable o) = position (proof_decision m) /\
    evidence_read s m voters (c_applied c).

Lemma read_report s c d o q :
  reported_read s c o -> key_here d = key_here c -> c_applied d = c_applied c ->
  out_readable q = out_readable o -> reported_read s d q.
Proof. unfold reported_read;intros H Key A Read;now rewrite Read,A,Key. Qed.

Theorem AnswerReplica s pool goals c xs v o :
  coherent s -> replica s (stream pool o) goals c xs (emit_io v o) ->
  c_state c = phase_leader -> out_readable o = empty_read_barrier ->
  (read_pass c = true <-> grants_read (c_read c) (c_applied c) (c_config c)) ->
  let d := after_read c in let q := answer_read c o in
  replica s (stream pool q) goals d xs (emit_io v q) /\ reported_read s d q.
Proof.
  intros C R Role Clear Pass. unfold after_read,answer_read. destruct (read_pass c).
  2: { split;[exact R|now left]. }
  split.
  - apply (same_replica _ _ _ _ _ _ _ _ _ R);try reflexivity;[constructor;auto|now left|].
    apply (same_authority _ _ _ _ _ _ _ (replica_office _ _ _ _ _ _ R) (incl_refl _));
      try reflexivity;[constructor;auto|now right].
  - destruct (proj1 Pass eq_refl) as [NZ [Limit Q]].
    pose proof (phase_serving _ _ _ _ _ (replica_office _ _ _ _ _ _ R) Role) as L.
    destruct (leads_read _ _ _ _ _ L NZ) as [m [U [End [_ [Cfg Replies]]]]].
    right. exists m,(ids (pending_replies (c_read c))). split;[exact U|].
    split;[exact NZ|]. split;[exact End|]. split;[exact (used_ready _ _ _ _ C U)|].
    split;[|split;[exact Replies|rewrite <-End;exact Limit]].
    unfold electorate. change (Quorum (family (fst (at_position s (caller_of m) (shape_at m))))
      (ids (pending_replies (c_read c))) = true).
    rewrite (proj2 U),<-Cfg;exact Q.
Qed.

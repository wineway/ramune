Require Export Checkpoint.

Definition wrong_snapshot c m s :=
  negb (snap_index s =? msg_index m) || negb (snap_term s =? msg_log_term m) ||
  negb (src_valid_snapshot s (c_opt c) (term c)).
Definition prior_snapshot c s :=
  (snap_index s <=? c_durable c) &&
  ((snap_index s <? src_core_start c) || (src_core_term_at c (snap_index s) =? snap_term s)).
Definition keep_suffix c s :=
  (snap_index s <=? c_last c) && (src_core_term_at c (snap_index s) =? snap_term s).
Definition frozen c :=
  set_c_last (set_c_durable (set_c_learned c (c_commit c)) (c_commit c)) (c_commit c).
Definition freeze c := src_core_refresh (frozen c).
Definition installation c m s keep o :=
  let w := snapshot_write c s operation_install keep in
  let r := ack c (msg_from m) (msg_seq m) (snap_index s) in
  (queue_reply (submit_write c w) r, set_out_io o w).

Definition install_result c m s o :=
  if wrong_snapshot c m s then (c,o)
  else if snap_index s <=? c_commit c then
    (c, if prior_snapshot c s && truth (msg_seq m)
        then send o (ack c (msg_from m) (msg_seq m) (snap_index s)) else o)
  else if src_core_writing c || truth (c_dispatched c) then (c,o)
  else if keep_suffix c s then
    if wrong_origin c s then (c,o) else installation c m s true o
  else installation (freeze c) m s false o.

Lemma frozen_log c : retained c -> cursors c ->
  req_core_refresh (frozen c) /\ freeze c = refreshed (frozen c) /\
  retained (freeze c) /\ cache_ok (freeze c) /\
  c_last (freeze c) = c_commit c /\ c_durable (freeze c) = c_commit c /\
  c_learned (freeze c) = c_commit c /\
  (forall i, src_core_start c < i <= c_commit c -> contents (freeze c) i = contents c i).
Proof.
  intros [V L H Size Cap Mirror] [Low K High Busy].
  assert (R : retained (frozen c)).
  { constructor;[exact V| | | |exact Cap|exact Mirror].
    - change (src_core_start c <= c_commit c). lia.
    - change (c_commit c < log_limit). lia.
    - change (c_commit c - src_core_start c <= ring_capacity (c_log c)). lia. }
  destruct (RefreshSource _ R) as [Def [Result [Cache _]]].
  split;[auto|]. split;[exact Result|]. split.
  - unfold freeze. rewrite Result. now apply (same_storage (frozen c)).
  - split;[exact Cache|]. unfold freeze. rewrite Result. repeat split;reflexivity.
Qed.

Definition queued_install c m s keep o :=
  let w := snapshot_write c s operation_install keep in
  let d := submit_write c w in
  let r := ack c (msg_from m) (msg_seq m) (snap_index s) in
  let '(barrier,q) := src_write_barrier_reply (c_barrier d) r (set_out_io o w) in
  (set_c_barrier d barrier,q).
Definition queue_checks c m s keep o :=
  let w := snapshot_write c s operation_install keep in
  let d := submit_write c w in
  req_write_barrier_submit (c_barrier c) w /\
  req_core_packet d (msg_from m) rpc_ack /\
  req_write_barrier_reply (c_barrier d) (ack c (msg_from m) (msg_seq m) (snap_index s)) (set_out_io o w).

Lemma queue_install c m s keep o :
  open_gate c -> msg_to (gate_reply (c_barrier c)) = 0 ->
  node (msg_from m) ->
  queue_checks c m s keep o /\ queued_install c m s keep o = installation c m s keep o.
Proof.
  intros Open Blank From.
  set (w := snapshot_write c s operation_install keep).
  set (d := submit_write c w). set (r := ack c (msg_from m) (msg_seq m) (snap_index s)).
  assert (Owed : owed r) by (split;[change (msg_from m <> 0);unfold node in From;lia|split;reflexivity]).
  destruct (ReplySource (c_barrier d) r (set_out_io o w) Owed Blank) as [Def Result].
  split.
  - split;[apply snapshot_submit;[auto|discriminate]|]. split;[exact I|exact Def].
  - unfold queued_install. cbn beta zeta. fold w d r. rewrite Result. reflexivity.
Qed.
Theorem InstallSource c m s o :
  retained c -> cache_ok c -> cursors c ->
  msg_to (gate_reply (c_barrier c)) = 0 -> node (msg_from m) ->
  msg_checkpoint m = Some s ->
  req_core_install c m o /\ src_core_install c m o = install_result c m s o.
Proof.
  intros R Cache K Blank From Image.
  pose proof (term_defined c (snap_index s) R) as Term.
  unfold req_core_install,src_core_install,install_result.
  rewrite Image. cbn beta zeta iota delta [present or_default].
  fold (term c) (wrong_snapshot c m s) (prior_snapshot c s) (keep_suffix c s).
  destruct (wrong_snapshot c m s);[split;[split;[reflexivity|split;[intro;exact I|exact I]]|reflexivity]|].
  destruct (Nat.leb_spec (snap_index s) (c_commit c)).
  - destruct (prior_snapshot c s) eqn:Prior.
    + unfold prior_snapshot in Prior. rewrite andb_true_iff,Nat.leb_le in Prior.
      destruct (AcknowledgeSource c (msg_from m) (msg_seq m) (snap_index s) o (proj1 Prior))
        as [Def Out]. rewrite Out.
      split;[|reflexivity]. split;[reflexivity|]. split;[intro;exact I|].
      split;[intro;split;[apply start_defined|auto]|exact Def].
    + split;[|reflexivity]. split;[reflexivity|]. split;[intro;exact I|].
      split;[intro;split;[apply start_defined|auto]|exact I].
  - destruct (src_core_writing c || truth (c_dispatched c)) eqn:Busy.
    + split;[split;[reflexivity|split;[intro;exact I|split;exact I]]|reflexivity].
    + rewrite orb_false_iff in Busy. pose proof (idle_gate _ (proj1 Busy)) as Open.
      destruct (keep_suffix c s) eqn:Keep.
      * unfold keep_suffix in Keep. rewrite andb_true_iff,Nat.leb_le in Keep.
        destruct (ConfigurationAt c (snap_index s) 0 R Cache
          ltac:(pose proof (cursor_base _ K);pose proof (cursor_commit _ K);lia)) as [Def Result].
        rewrite Result. cbn [config_result]. fold (wrong_origin c s).
        destruct (queue_install c m s true o Open Blank From) as [D Q].
        split.
        -- split;[reflexivity|]. split;[intro;exact I|]. split;[exact I|].
           split;[auto|]. split;[exact Def|]. destruct (wrong_origin c s);[exact I|exact D].
        -- destruct (wrong_origin c s);[reflexivity|exact Q].
      * destruct (frozen_log _ R K) as [Def [Result _]].
        assert (F : freeze c = refreshed (frozen c)) by exact Result.
        destruct (queue_install (freeze c) m s false o
           ltac:(rewrite F;exact Open)
           ltac:(rewrite F;exact Blank) From) as [D Q].
        split;[|exact Q]. split;[reflexivity|]. split;[intro;exact I|]. split;[exact I|].
        split;[auto|]. split;[exact Def|exact D].
Qed.

Theorem InstallDeferred c m s keep o :
  let '(d,q) := installation c m s keep o in
  out_io q = snapshot_write c s operation_install keep /\
  out_sends q = out_sends o /\ out_restore q = out_restore o /\
  gate_state (c_barrier d) = gate_phase_submitted /\
  active_write d = out_io q /\
  gate_reply (c_barrier d) = ack c (msg_from m) (msg_seq m) (snap_index s) /\
  c_commit d = c_commit c /\ c_durable d = c_durable c /\ c_last d = c_last c /\
  c_log d = c_log c /\ c_base d = c_base c.
Proof. repeat split;reflexivity. Qed.

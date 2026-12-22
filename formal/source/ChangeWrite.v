Require Export Publish.

Definition splice c (joint : bool) :=
  let d := append_one c (config_entry c joint) in
  if joint then set_c_change d empty_membership_change else d.
Definition config_write c joint :=
  new_write c operation_append (S (c_last c)) [config_entry c joint].
Definition changing_to c joint := submit_write (splice c joint) (config_write c joint).
Definition change_blocked c := src_core_writing c || negb (src_core_space c 1 0).
Definition change_check c o joint :=
  req_core_writing c /\ (negb (src_core_writing c) = true -> req_core_space c 1 0) /\
  if change_blocked c then True else
  req_core_append_entry c (config_entry c joint) /\
  req_core_issue (splice c joint) operation_append (c_last (splice c joint)) 1 o.
Definition attempt_change c o joint :=
  if change_blocked c then (c,o) else
  let d := splice c joint in
  let '(z,q) := src_core_issue d operation_append (c_last d) 1 o in (z,q).
Definition try_publish c o joint :=
  if change_blocked c then (c,o)
  else (changing_to c joint,set_out_io o (config_write c joint)).

Lemma config_delta c joint : retained c -> fits c 1 ->
  req_core_append_entry c (config_entry c joint) /\
  log_delta c [config_entry c joint] (splice c joint).
Proof.
  intros R Fit. destruct (append_result c (config_entry c joint) R Fit
    ltac:(destruct joint;unfold bounded;cbn;lia)) as [Def Delta].
  split;[exact Def|]. destruct joint;[|exact Delta].
  destruct Delta as [V L O A H Same Added].
  constructor;[|exact L|exact O|exact A|exact H|exact Same|exact Added].
  now apply (same_storage (append_one c (config_entry c true))).
Qed.

Theorem ConfigWriteSource c joint o :
  retained c -> options_ok (c_opt c) -> c_durable c <= c_last c ->
  fresh_io o ->
  change_check c o joint /\ attempt_change c o joint = try_publish c o joint.
Proof.
  intros R Opt D Free. unfold change_check,attempt_change,try_publish.
  pose proof (space_defined c 1 0 Opt R D ltac:(lia)) as Space.
  destruct (change_blocked c) eqn:Busy.
  - split;[split;[exact I|auto]|reflexivity].
  - unfold change_blocked in Busy. rewrite orb_false_iff,negb_false_iff in Busy.
    destruct (config_delta c joint R (space_fits _ _ _ (proj2 Busy))) as [Def Delta].
    destruct (one_issue _ _ _ o Opt R Delta ltac:(destruct joint;exact (idle_gate c (proj1 Busy)))
      Free) as [Ready [Effect _]].
    assert (Eq : c_config_index (splice c joint) = c_last (splice c joint))
      by (destruct joint;reflexivity).
    rewrite Eq,Nat.eqb_refl in Effect. rewrite Effect. split.
    + split;[exact I|]. split;[auto|]. split;[exact Def|exact Ready].
    + destruct joint;reflexivity.
Qed.

Theorem ConfigurationAppend c joint :
  retained c -> cache_ok c -> quorum_ok (c_config c) -> word (chg_target (c_change c)) ->
  target_ok c -> c_commit c <= c_last c -> can_publish c joint ->
  change_blocked c = false ->
  let d := changing_to c joint in let e := config_entry c joint in
  log_delta c [e] d /\ cache_ok d /\ quorum_ok (c_config d) /\
  (c_config d,c_config_index d) = (entry_config e,S (c_last c)) /\
  legal_config (c_config c) e /\ publish_at c (c_config d) = true /\
  c_read d = empty_pending_read /\ c_durable d = c_durable c /\
  c_commit d = c_commit c /\ c_serial d = S (c_serial c) /\
  closed_gate d /\ active_write d = set_io_batch (config_write c joint) [].
Proof.
  intros R Cache Q Word Target Commit Allowed Space d e.
  unfold change_blocked in Space. rewrite orb_false_iff,negb_false_iff in Space.
  pose proof (space_fits _ _ _ (proj2 Space)) as Fit.
  destruct (PublishSource _ _ Q Word Target Commit Allowed) as [Legal [Window [Publish Prior]]].
  destruct (config_delta _ joint R Fit) as [Def Delta].
  assert (Shape : (c_config d,c_config_index d) = (entry_config e,S (c_last c)))
    by (unfold d,e;destruct joint;reflexivity).
  assert (Cfg : c_config d = entry_config e) by (injection Shape;auto).
  split.
  - destruct Delta as [V L O A H Old New]. constructor;[|exact L|exact O|exact A|exact H|exact Old|exact New].
    now apply (same_storage (splice c joint)).
  - split.
    + pose proof (proj2 (append_result c e R Fit ltac:(unfold e;destruct joint;unfold bounded;cbn;lia))) as E.
      apply (same_configuration (append_one c e));try (unfold d,e;destruct joint;reflexivity).
      exact (cache_extended c [e] R Cache E).
    + split;[rewrite Cfg;exact Window|]. split;[exact Shape|].
      split;[exact Legal|]. split;[rewrite Cfg;exact Publish|].
      unfold d. destruct joint;repeat split;reflexivity.
Qed.

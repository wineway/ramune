Require Export Duplicate.
Local Opaque ids Quorum.

Record edit_base c k b op : Prop := {
  edit_ready : append_base c k b;
  edit_path : (b = c /\ k = c_last c + 1 /\ op = operation_append) \/
    (b = trim_to c k /\ k <= c_last c /\ op = operation_replace)
}.

Lemma extend_base c k : retained c -> cache_ok c -> open_gate c -> k = c_last c + 1 ->
  edit_base c k c operation_append.
Proof. intros L C O K. constructor;[constructor;try reflexivity;auto;lia|left;auto]. Qed.
Lemma replace_base c k : retained c -> open_gate c -> src_core_start c < k <= c_last c ->
  edit_base c k (trim_to c k) operation_replace.
Proof.
  intros R O I. constructor;[exact (proj1 (proj2 (trim_base _ _ R O I)))|right;intuition].
Qed.

Lemma unconfigured cfg i es :
  existsb src_entry_membership es = false -> project_suffix cfg i es = cfg.
Proof.
  revert i. induction es as [|e es IH];intros i E;[reflexivity|].
  apply orb_false_iff in E as [New Tail]. cbn [project_suffix]. rewrite New;auto.
Qed.
Lemma write_exclusive c m k b op :
  append_allowed c m k -> edit_base c k b op -> c_config_index c <= c_last c ->
  exclusive (extend_from b m k) op k (length (remaining m k)) = true ->
  src_core_writing c = false.
Proof.
  intros W [Base [[-> [K ->]]|[_ [K _]]]] Index E.
  - apply (write_idle _ _ _ W);right.
    destruct (existsb src_entry_membership (remaining m k)) eqn:New;[reflexivity|].
    pose proof (AppendFrame c (remaining m k)) as F. cbn zeta in F.
    unfold exclusive,extend_from in E;rewrite F,(unconfigured _ _ _ New) in E.
    change (false || ((k <=? c_config_index c) && (c_config_index c <? k + length (remaining m k))) = true) in E.
    cbn [orb] in E. apply andb_true_iff in E as [Before _];apply Nat.leb_le in Before;lia.
  - apply (write_idle _ _ _ W);auto.
Qed.

Lemma control_base c m k b op :
  retained c -> c_state c = phase_follower -> cursors c ->
  append_allowed c m k -> edit_base c k b op ->
  let d := follower_write b m k op in
  same_application c d /\ c_state d = c_state c /\ c_leader d = c_leader c /\
  c_replication d = c_replication c /\ c_votes d = c_votes c /\
  c_change d = c_change c /\ c_resend d = c_resend c /\
  (c_read d = c_read c \/ c_read d = empty_pending_read) /\
  gate_reply (c_barrier d) = gate_reply (c_barrier c).
Proof.
  intros R F K W [Ready Path].
  pose proof (AppendFrame b (remaining m k)) as Eq. cbn zeta in Eq.
  assert (Before : b = c \/ b = refreshed (trimmed c k)).
  { destruct Path as [[-> _]|[-> [L _]]];[now left|right].
    pose proof (write_position _ _ _ W);pose proof (cursors_limit _ K).
    exact (proj1 (proj2 (trim_valid c k R ltac:(lia)))). }
  unfold follower_write,pending_io,extend_from. cbn zeta.
  destruct (exclusive _ _ _ _);rewrite Eq;destruct Before as [->| ->];
    unfold read_after;destruct (existsb _ _);repeat (split;try reflexivity);auto.
Qed.

Lemma base_control c m k b op :
  retained c -> cursors c -> c_durable c <= c_last c -> append_allowed c m k -> edit_base c k b op ->
  let d := extend_from b m k in
  c_serial d = c_serial c /\ c_hard d = c_hard c /\ c_opt d = c_opt c /\
  c_barrier d = c_barrier c /\
  (src_core_writing c = false -> c_durable b = k-1) /\
  (c_learned b = Nat.min (c_learned c) (k-1) \/ (c_learned b = c_learned c /\ c_last c = k-1)) /\
  c_durable d = c_durable b.
Proof.
  intros R K D W [Ready Path] d.
  assert (Before : (b = c /\ c_last c = k-1) \/ b = refreshed (trimmed c k)).
  { destruct Path as [[-> [Pos _]]|[-> [L _]]];[left;split;auto;lia|right].
    pose proof (write_position _ _ _ W);pose proof (cursors_limit _ K).
    exact (proj1 (proj2 (trim_valid c k R ltac:(lia)))). }
  pose proof (AppendFrame b (remaining m k)) as Eq. cbn zeta in Eq. unfold d,extend_from;rewrite Eq.
  destruct Before as [[-> L]| ->];repeat (split;try reflexivity);try solve [auto].
  intro Idle. apply writing_idle in Idle. lia.
Qed.

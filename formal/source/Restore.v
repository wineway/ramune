Require Export Install.

Definition installation_base c s (keep : bool) :=
  let k := snap_index s in
  let d := set_c_applied (set_c_commit (set_c_learned (reopen c) k) k) k in
  set_c_base (if keep then d else set_c_last (set_c_durable d k) k) (Some s).
Definition installed_snapshot c s keep := refreshed (installation_base c s keep).

Record restorable c s keep : Prop := {
  restore_source : retained c;
  restore_above : src_core_start c < snap_index s < log_limit;
  restore_idle : c_dispatched c = 0;
  restore_stable : c_durable c = c_last c;
  restore_keep : keep = true -> snap_index s <= c_last c /\
    snap_term s = src_core_term_at c (snap_index s) /\
    (snap_config s,snap_config_index s) = prefix_config c (snap_index s)
}.

Lemma installed_storage c s keep : restorable c s keep ->
  retained (installation_base c s keep) /\
  suffix (installation_base c s keep) =
    if keep then segment c (snap_index s) (c_last c) else [].
Proof.
  intros [R [Low High] Idle Stable Match]. destruct keep.
  - apply (cut_valid c _ s R);try reflexivity. split;[lia|apply Match;auto].
  - destruct R as [V L Top Size Cap Mirror]. split.
    + constructor;[exact V|apply le_n|exact High| |exact Cap|exact Mirror].
      change (snap_index s - snap_index s <= ring_capacity (c_log c)). lia.
    + change (map (contents (installation_base c s false))
        (seq (snap_index s + 1) (snap_index s - snap_index s)) = []).
      now rewrite Nat.sub_diag.
Qed.

Theorem InstallRelease c s o keep :
  closed_gate c -> pending_or_empty (c_barrier c) ->
  io_type (active_write c) = operation_install ->
  io_checkpoint (active_write c) = Some s -> io_retain_suffix (active_write c) = keep ->
  restorable c s keep ->
  req_core_release_barrier c o /\
  src_core_release_barrier c o =
    (installed_snapshot c s keep, set_out_restore (unblocked c o) (Some s)) /\
  let d := installed_snapshot c s keep in
  retained d /\ cache_ok d /\ open_gate d /\ cursors d /\
  c_durable d = c_last d /\
  c_last d = (if keep then c_last c else snap_index s) /\
  c_base d = Some s /\ c_applied d = snap_index s /\ c_commit d = snap_index s /\
  c_learned d = snap_index s /\ c_read d = empty_pending_read /\
  suffix d = if keep then segment c (snap_index s) (c_last c) else [].
Proof.
  intros Mode Reply Kind Image Retain R.
  destruct (ReleaseSource (c_barrier c) o Mode Reply) as [Def [Release _]].
  destruct (installed_storage _ _ _ R) as [Log Entries].
  destruct (RefreshSource _ Log) as [Valid [Result [Cache _]]].
  fold (installed_snapshot c s keep) in Result. rewrite Result in Cache.
  split.
  - unfold req_core_release_barrier. rewrite Release. cbn beta iota zeta.
    fold (active_write c). rewrite Kind,Image,Retain.
    split;[exact Def|]. split;[reflexivity|]. destruct keep;exact Valid.
  - split.
    + unfold src_core_release_barrier. rewrite Release. cbn beta iota zeta.
      fold (active_write c). rewrite Kind,Image,Retain.
      transitivity (src_core_refresh (installation_base c s keep),
        set_out_restore (unblocked c o) (c_base (src_core_refresh (installation_base c s keep)))).
      * destruct keep;reflexivity.
      * rewrite Result. destruct keep;reflexivity.
    + split;[now apply (same_storage (installation_base c s keep))|].
      split;[exact Cache|].
      destruct R as [_ _ Idle Stable Match]. destruct keep.
      * specialize (Match eq_refl). split;[reflexivity|].
        split;[constructor;[apply le_n|apply le_n|exact (proj1 Match)|now left]|].
        split;[exact Stable|]. do 6 (split;[reflexivity|]). exact Entries.
      * split;[reflexivity|]. split;[constructor;[apply le_n|apply le_n|apply le_n|now left]|].
        do 7 (split;[reflexivity|]). exact Entries.
Qed.
Lemma valid_install c m s :
  wrong_snapshot c m s = false <->
  snap_index s = msg_index m /\ snap_term s = msg_log_term m /\ snapshot_ok s (c_opt c) (term c).
Proof.
  unfold wrong_snapshot. rewrite !orb_false_iff,!negb_false_iff,!Nat.eqb_eq,
    (proj2 (ValidateSnapshot _ _ _)). tauto.
Qed.

Definition stage_install c (keep : bool) := if keep then c else freeze c.

Theorem InstallPending c m s o :
  retained c -> cursors c -> c_durable c <= c_last c ->
  wrong_snapshot c m s = false -> c_commit c < snap_index s ->
  src_core_writing c = false -> truth (c_dispatched c) = false ->
  (keep_suffix c s = true -> wrong_origin c s = false) ->
  let keep := keep_suffix c s in
  let '(d,q) := install_result c m s o in
  (d,q) = installation (stage_install c keep) m s keep o /\
  restorable d s keep /\ active_write d = snapshot_write c s operation_install keep /\
  c_last d = (if keep then c_last c else c_commit c) /\
  forall i, src_core_start c < i <= c_commit c -> contents d i = contents c i.
Proof.
  intros R C D Valid New Idle Free OK keep.
  pose proof (proj2 (proj2 (proj1 (valid_install _ _ _) Valid))) as Snap.
  pose proof (snapshot_position _ _ _ Snap) as Index.
  pose proof (cursor_base _ C). pose proof (cursor_commit _ C).
  assert (Stable : c_durable c = c_last c).
  { unfold src_core_writing in Idle. rewrite orb_false_iff,Nat.ltb_ge in Idle. lia. }
  pose proof (proj1 (truth_false _) Free) as NoApply.
  unfold install_result. rewrite Valid, (proj2 (Nat.leb_gt _ _) New), Idle, Free.
  cbn [orb]. unfold keep. destruct (keep_suffix c s) eqn:Keep.
  - specialize (OK eq_refl). rewrite OK. split;[reflexivity|].
    unfold keep_suffix in Keep. rewrite andb_true_iff,Nat.leb_le,Nat.eqb_eq in Keep.
    split.
    + constructor.
      * now apply (same_storage c).
      * change (src_core_start c < snap_index s < log_limit). lia.
      * exact NoApply.
      * exact Stable.
      * intro. split;[exact (proj1 Keep)|]. split;[exact (eq_sym (proj2 Keep))|].
        exact (proj1 (same_origin _ _) OK).
    + split;[reflexivity|]. split;[reflexivity|intros;reflexivity].
  - destruct (frozen_log _ R C) as [_ [Freeze _]].
    unfold stage_install. rewrite Freeze. split;[reflexivity|].
    split.
    + constructor.
      * apply (same_storage (refreshed (frozen c)));try reflexivity.
        rewrite <-Freeze. exact (proj1 (proj2 (proj2 (frozen_log _ R C)))).
      * change (src_core_start c < snap_index s < log_limit). lia.
      * exact NoApply.
      * reflexivity.
      * discriminate.
    + split;[reflexivity|]. split;[reflexivity|intros;reflexivity].
Qed.

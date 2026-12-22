Require Export RootSwitch.
Local Opaque ids Quorum.

Definition snapshot_copy s c (snap : snapshot_t) xs :=
  length xs = snap_index snap /\ anchored s (leader_at c) xs /\
  rooted (c_opt c) (Some snap) xs /\ covered s xs (snap_index snap).

Lemma snap_end c snap xs :
  length xs = snap_index snap -> rooted (c_opt c) (Some snap) xs ->
  term_of xs (snap_index snap) = snap_term snap.
Proof. intros _ H. exact (root_term _ _ _ H). Qed.

Lemma equal_boundary s c snap xs ys :
  registry s -> displays c xs -> sourced s (term c) xs -> snapshot_copy s c snap ys ->
  src_core_start c <= snap_index snap ->
  keep_suffix c snap = true -> shares_to xs ys (snap_index snap).
Proof.
  intros R D Origin [Size [A [[Root [Cfg Time]] Cert]]] Low Keep.
  unfold keep_suffix in Keep. rewrite andb_true_iff,Nat.leb_le,Nat.eqb_eq in Keep.
  destruct Keep as [High Equal]. pose proof (display_length _ _ D) as L.
  assert (Term : term_of xs (snap_index snap) = term_of ys (snap_index snap)).
  { rewrite <-(shown_term _ _ _ D (conj Low High)),Equal. exact (eq_sym Time). }
  destruct (Nat.eq_dec (snap_index snap) 0) as [->|Pos];[split;[lia|split;[lia|reflexivity]]|].
  rewrite !term_position,(proj2 (Nat.eqb_neq _ _) Pos) in Term by lia.
  apply (TermMatchView _ _ _ _ (term c) _ R Origin);[|lia|lia|exact Term].
  right. exists (leader_at c). split;[exact A|apply le_n].
Qed.

Lemma different_boundary c snap xs ys :
  displays c xs -> length ys = snap_index snap -> rooted (c_opt c) (Some snap) ys ->
  src_core_start c <= snap_index snap -> keep_suffix c snap = false ->
  length ys < length xs -> ~prefix_of ys xs.
Proof.
  intros D Size Root Low Keep Short Copy. unfold keep_suffix in Keep.
  pose proof (display_length _ _ D) as L.
  rewrite (proj2 (Nat.leb_le (snap_index snap) (c_last c)) ltac:(rewrite <-L,<-Size;lia)) in Keep.
  rewrite (shown_term c xs (snap_index snap) D ltac:(lia)) in Keep.
  assert (Eq : term_of xs (snap_index snap) = snap_term snap).
  { unfold term_of. rewrite <-Size,(proj2 Copy).
    pose proof (snap_end c _ _ Size Root) as E. now rewrite <-Size,end_position in E. }
  now rewrite Eq,Nat.eqb_refl in Keep.
Qed.

Lemma compacted_anchor s c snap xs ys :
  registry s -> displays c xs -> sourced s (term c) xs ->
  snapshot_copy s c snap ys -> covered s xs (c_commit c) ->
  snap_index snap <= c_commit c -> c_durable c <= c_last c ->
  prior_snapshot c snap = true ->
  anchored_at s (leader_at c) xs (snap_index snap).
Proof.
  intros R D Log Copy Commit Old Bound Prior.
  destruct Copy as [Size [A [Root Covered]]].
  apply (same_anchor s _ ys _ _ (anchor_only _ _ _ _ A (Nat.eq_le_incl _ _ (eq_sym Size)))).
  exact (CoveredPrefixes _ _ _ _ _ _ R Covered Commit (le_n _) Old).
Qed.

Definition install_point c (keep : bool) := if keep then c else refreshed (Install.frozen c).
Definition installing c m snap keep :=
  queue_reply (submit_write (install_point c keep) (snapshot_write c snap operation_install keep))
    (ack c (msg_from m) (msg_seq m) (snap_index snap)).
Definition while_install c (xs : list item) (keep : bool) := if keep then xs else firstn (c_commit c) xs.
Definition once_installed (xs ys : list item) (keep : bool) := if keep then xs else ys.
Lemma installation_pair c m snap keep o :
  retained c -> cursors c ->
  installation (stage_install c keep) m snap keep o =
    (installing c m snap keep,set_out_io o (snapshot_write c snap operation_install keep)).
Proof.
  intros R C. unfold stage_install. destruct keep;[reflexivity|].
  rewrite (proj1 (proj2 (frozen_log c R C))). reflexivity.
Qed.
Lemma transfer_copy (xs ys:list item) i :
  shares_to xs ys i -> shares_to (firstn i xs) ys i.
Proof.
  intros S. apply (share_trans _ xs);[|exact S].
  apply share_prefix;[apply prefix_cut|rewrite length_firstn;pose proof (proj1 S);lia].
Qed.

Theorem JournalInstall s c xs v m snap ys :
  registry s -> journal s c xs v -> displays c xs -> sourced s (term c) xs ->
  cursors c -> c_state c = phase_follower -> src_core_writing c = false ->
  covered s xs (c_commit c) -> c_commit c < snap_index snap ->
  snapshot_ok snap (c_opt c) (term c) -> snapshot_copy s c snap ys ->
  let keep := keep_suffix c snap in
  journal s (installing c m snap keep) (while_install c xs keep)
    (enqueue v (snapshot_write c snap operation_install keep)).
Proof.
  intros R J D Origin Cursor Follower Idle Commit Above Valid Copy keep.
  pose proof (display_length _ _ D) as L.
  destruct (quiet_prefix _ _ _ _ R J L Idle) as [Log [Wait [View [Full Fixed]]]].
  pose proof (stored_hard _ _ _ _ (proj1 (proj2 (device_image _ _ _ _ J)))) as Hard.
  unfold here in Fixed. rewrite Fixed in Hard.
  destruct (snapshot_position _ _ _ Valid) as [Pos Upper].
  pose proof (cursor_base _ Cursor). pose proof (cursor_commit _ Cursor). pose proof (cursor_tip _ Cursor).
  pose proof (retained_size _ (display_log _ _ D)) as Capacity.
  rewrite (capacity_agrees _ (display_log _ _ D)) in Capacity.
  pose proof (top_range _ (display_log _ _ D)).
  apply (JournalExclusive s c _ _ _ (Some snap) _ (once_installed xs ys keep)
    (device_image _ _ _ _ J) (device_serial _ _ _ _ J) Wait).
  unfold keep;destruct (keep_suffix c snap) eqn:K.
  - pose proof (equal_boundary _ _ _ _ _ R D Origin Copy ltac:(lia) K) as Match.
    destruct Copy as [Size [A [Root Index]]].
    constructor;try reflexivity.
    + now split.
    + apply no_pending. exact (eq_sym Full).
    + rewrite View. apply (snapshot_switch c operation_install snap xs);[now left|rewrite <-start_index;lia].
    + change (prospective s (here c) (c_hard c) xs).
      unfold here in *. rewrite <-Fixed,<-Log. apply image_hard;[exact R|apply fixed_self].
    + change (storage_shape (c_opt c) (c_hard c) (Some snap) xs).
      constructor;[exact Hard|exact Valid|exact (root_copy _ _ _ _ Root (share_sym _ _ _ Match))| |lia].
      change (length xs - snap_index snap <= opt_capacity (c_opt c)). lia.
    + exact (covered_copy _ _ _ _ Index (share_sym _ _ _ Match)).
    + split;[exact (device_prefix _ _ _ _ J)|apply equal_share;change (c_durable c <= length xs);lia].
    + split;[reflexivity|]. split;[exact Follower|]. split;[reflexivity|].
      exact (same_anchor _ _ _ _ _ (anchor_only _ _ _ _ A (Nat.eq_le_incl _ _ (eq_sym Size)))
        (share_sym _ _ _ Match)).
    + intros _;discriminate.
  - destruct Copy as [Size [A [Root Index]]].
    constructor;try reflexivity.
    + now split.
    + apply no_pending;reflexivity.
    + change (next_disk (current_image v) (snapshot_write c snap operation_install false) = cut_view (c_hard c) (Some snap) ys).
      unfold cut_view. cbn [cut]. rewrite skipn_all2 by lia;reflexivity.
    + change (prospective s (here c) (c_hard c) ys).
      fold (here c) in Fixed. rewrite <-Fixed.
      apply (image_replace s (here c) (leader_at c) ys R A);[rewrite Fixed;reflexivity|lia|].
      rewrite <-(disk_length _ _ R),Log. apply (different_boundary _ _ _ _ D Size Root);auto;lia.
    + change (storage_shape (c_opt c) (c_hard c) (Some snap) ys).
      constructor;[exact Hard|exact Valid|exact Root| |lia].
      change (length ys - snap_index snap <= opt_capacity (c_opt c)). lia.
    + exact Index.
    + change (shares_to (firstn (c_commit c) xs) (local_disk s (here c)) (c_commit c) /\
         shares_to (firstn (c_commit c) xs) ys (c_commit c)).
      rewrite Log. split;apply transfer_copy;[apply equal_share;lia|].
      exact (CoveredPrefixes _ _ _ _ _ _ R Commit Index (le_n _) ltac:(lia)).
    + split;[reflexivity|]. split;[exact Follower|]. split;[exact Size|].
      exact (anchor_only _ _ _ _ A (Nat.eq_le_incl _ _ (eq_sym Size))).
    + intros _;discriminate.
Qed.

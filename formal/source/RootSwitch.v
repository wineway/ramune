Require Export JournalWrite.
Local Opaque ids Quorum.

Lemma quiet_prefix s c xs v : registry s -> journal s c xs v ->
  length xs = c_last c -> src_core_writing c = false ->
  local_disk s (here c) = xs /\ waiting v = [] /\
  current_image v = cut_view (c_hard c) (c_base c) xs /\
  c_last c = c_durable c /\ stable_hard s (here c) = c_hard c.
Proof.
  intros R J Size W. destruct (proj1 (writing_idle _) W) as [Open Limit].
  pose proof (proj1 (device_prefix _ _ _ _ J)) as Bound.
  pose proof (device_stable _ _ _ _ J Open) as H.
  destruct (journal_idle _ _ _ _ R J (or_introl Open) Size ltac:(lia)) as [Eq [Idle E]].
  rewrite H in E. split;[exact Eq|]. split;[exact Idle|]. split;[exact E|]. split;[lia|exact H].
Qed.

Lemma view_write_suffix c op k xs ys es :
  op = operation_append \/ op = operation_replace ->
  cut (c_base c) <= k -> shares_to xs ys k -> es = erase (skipn k ys) ->
  next_disk (cut_view (c_hard c) (c_base c) xs) (new_write c op (S k) es) =
    cut_view (c_hard c) (c_base c) ys.
Proof.
  intros Kind Prior [Old [New Prefix]] ->.
  assert (Tail : firstn (k-cut (c_base c)) (erase (skipn (cut (c_base c)) xs)) ++
    erase (skipn k ys) = erase (skipn (cut (c_base c)) ys)).
  { rewrite (interval_right ys (cut (c_base c)) k New Prior).
    unfold interval,erase. rewrite firstn_map,firstn_skipn_comm.
    replace (cut (c_base c)+(k-cut (c_base c))) with k by lia. now rewrite Prefix. }
  destruct Kind as [->| ->];unfold next_disk,new_write,fresh_ticket,cut_view;
    cbn [recov_suffix recov_base io_state io_id io_type tkt_first io_batch operation_append operation_replace];
    rewrite Nat.sub_1_r;cbn [Nat.pred];now rewrite Tail.
Qed.

Record switched_tail c d xs ys op es : Prop := {
  suffix_idle : src_core_writing c = false;
  suffix_kind : op = operation_append \/ op = operation_replace;
  suffix_options : c_opt d = c_opt c;
  suffix_hard : c_hard d = c_hard c;
  suffix_base : c_base d = c_base c;
  suffix_serial : c_serial d = S (c_serial c);
  suffix_state : c_state d <> phase_candidate;
  suffix_positive : 0 < length ys;
  suffix_boundary : cut (c_base c) <= c_durable d;
  suffix_common : shares_to xs ys (c_durable d);
  suffix_contents : es = erase (skipn (c_durable d) ys);
  suffix_gate : closed_gate d;
  suffix_request : active_write d =
    set_io_batch (new_write c op (S (c_durable d)) es) [];
  suffix_quiet : no_tickets d;
  suffix_conflict : length ys < length xs -> ~prefix_of ys xs
}.

Theorem JournalTail s c v d xs ys op es a :
  registry s -> journal s c xs v -> length xs = c_last c ->
  switched_tail c d xs ys op es ->
  storage_shape (c_opt d) (c_hard d) (c_base d) ys ->
  covered s xs (cut (c_base c)) ->
  anchored s a ys -> period a = term c ->
  journal s d ys (enqueue v (new_write c op (S (c_durable d)) es)).
Proof.
  intros R J Size [Idle Op O Hard Base Serial Role Pos Bound Copy Data Gate Active None Conflict]
    Shape Index A Epoch.
  destruct (quiet_prefix _ _ _ _ R J Size Idle) as [Log [Wait [View [PosOld Fixed]]]].
  apply (JournalExclusive s c _ _ _ (c_base d) _ ys (device_image _ _ _ _ J)
    (device_serial _ _ _ _ J) Wait).
  constructor;try assumption.
  - now split.
  - symmetry;exact Active.
  - rewrite View,Hard,Base. exact (view_write_suffix _ _ _ _ _ _ Op Bound Copy Data).
  - unfold here in *. rewrite O,Hard,<-Fixed. apply (image_replace s (opt_self (c_opt c)) a ys R A).
    + rewrite Fixed;exact Epoch.
    + exact Pos.
    + rewrite <- (disk_length _ _ R),Log;exact Conflict.
  - rewrite Base. exact (covered_copy _ _ _ _ Index (short_share _ _ _ _ Copy Bound)).
  - unfold here in *. rewrite O,Log. split;[now apply share_sym|apply equal_share;exact (proj1 (proj2 Copy))].
  - unfold image_target. rewrite Active. destruct Op as [->| ->];split;[reflexivity|auto|reflexivity|auto].
  - contradiction.
Qed.

Lemma snapshot_switch c op snap xs :
  op = operation_install \/ op = operation_publish ->
  cut (c_base c) <= snap_index snap ->
  next_disk (cut_view (c_hard c) (c_base c) xs) (snapshot_write c snap op true) =
    cut_view (c_hard c) (Some snap) xs.
Proof.
  intros Mode Low. destruct Mode as [->| ->];unfold next_disk,cut_view,snapshot_write;
    cbn [io_type io_checkpoint io_retain_suffix io_state recov_base recov_suffix operation_install operation_publish cut];
    unfold erase;rewrite skipn_map,skipn_skipn;
    replace (snap_index snap-cut (c_base c)+cut (c_base c)) with (snap_index snap) by lia;reflexivity.
Qed.

Lemma checkpoint_log c xs snap :
  displays c xs -> checked_image c snap = false ->
  rooted (c_opt c) (Some snap) xs.
Proof.
  intros D Check. destruct (proj1 (PublishBounds _ _) Check) as [Start [_ [Top [Term [_ Cfg]]]]].
  assert (L : snap_index snap <= c_last c).
  { pose proof (display_length _ _ D).
    unfold src_core_term_at in Term.
    destruct (Nat.ltb_spec (c_last c) (snap_index snap));[|lia].
    cbn [orb] in Term. pose proof (snapshot_term_ok _ _ _
      (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 (PublishBounds _ _) Check))))))). lia. }
  split.
  - rewrite erase_length,length_firstn,(display_length _ _ D). cbn [cut];lia.
  - rewrite (shown_config c xs (snap_index snap) D ltac:(lia)) in Cfg. rewrite (shown_term c xs (snap_index snap) D ltac:(lia)) in Term.
    split;[exact (eq_sym Cfg)|exact (eq_sym Term)].
Qed.

Theorem JournalPublish s c xs v snap :
  registry s -> journal s c xs v -> displays c xs ->
  src_core_writing c = false -> checked_image c snap = false ->
  covered s xs (c_applied c) ->
  journal s (submit_write c (publish c snap)) xs (enqueue v (publish c snap)).
Proof.
  intros R J D Idle Check Index.
  destruct (quiet_prefix _ _ _ _ R J (display_length _ _ D) Idle) as [Log [Wait [View [Full Fixed]]]].
  destruct (proj1 (PublishBounds _ _) Check) as [Start [Earlier [Top [_ [Base _]]]]].
  rewrite start_index in Start.
  pose proof (buffer_shape _ _ _ _ D J (or_introl (idle_gate _ Idle))) as Stored.
  unfold here in Stored,Fixed,Log. rewrite Fixed in Stored.
  apply (JournalExclusive s c _ _ _ (Some snap) _ xs (device_image _ _ _ _ J) (device_serial _ _ _ _ J) Wait).
  constructor;try reflexivity.
  - now split.
  - apply no_pending;exact (eq_sym Full).
  - rewrite View. apply (snapshot_switch c operation_publish snap xs);[now right|lia].
  - change (prospective s (opt_self (c_opt c)) (c_hard c) xs).
    rewrite <-Fixed,<-Log. apply image_hard;[exact R|apply fixed_self].
  - constructor;[exact (stored_hard _ _ _ _ Stored)|exact Base|exact (checkpoint_log _ _ _ D Check)| |exact (stored_end _ _ _ _ Stored)].
    change (length xs - snap_index snap <= opt_capacity (c_opt c)). pose proof (stored_size _ _ _ _ Stored);lia.
  - exact (covered_down _ _ _ _ Index Earlier).
  - split;[exact (device_prefix _ _ _ _ J)|apply equal_share;exact (proj1 (device_prefix _ _ _ _ J))].
  - split;[reflexivity|]. split;[reflexivity|exact Full].
  - discriminate.
Qed.

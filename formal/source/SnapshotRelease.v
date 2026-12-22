Require Export ReleaseStep.
Local Opaque ids Quorum.

Lemma finish_publish s c xs :
  escrow s c xs -> closed_gate c -> io_type (active_write c) = operation_publish ->
  exists snap, io_checkpoint (active_write c) = Some snap /\ checked_image c snap = false /\
    gate_reply (c_barrier c) = empty_message.
Proof.
  intros E G TypeOf. destruct E;try solve [exfalso;apply (no_queue _ G);auto];
    unfold operation_append,operation_hard,operation_replace,operation_install,operation_publish in *.
  - congruence.
  - destruct H0;congruence.
  - congruence.
  - exists snap;auto.
Qed.

Lemma finish_install s c xs :
  escrow s c xs -> closed_gate c -> io_type (active_write c) = operation_install ->
  exists snap tag, io_checkpoint (active_write c) = Some snap /\
    restorable c snap (io_retain_suffix (active_write c)) /\ c_state c = phase_follower /\
    c_leader c <> 0 /\ gate_reply (c_barrier c) = ack c (c_leader c) tag (snap_index snap).
Proof.
  intros E G TypeOf. destruct E;try solve [exfalso;apply (no_queue _ G);auto];
    unfold operation_append,operation_hard,operation_replace,operation_install,operation_publish in *.
  - congruence.
  - destruct H0;congruence.
  - exists snap,tag;tauto.
  - congruence.
Qed.

Theorem CheckpointNotification s pool goals c xs v t d q :
  coherent s -> replica s pool goals c xs v -> settled v ->
  classify c t = Exclusive -> In t (reached v) ->
  io_type (active_write c) = operation_publish -> release_action c empty_effects d q ->
  handler_post s pool goals c (notify v t) 0 d q.
Proof.
  intros C [L P J G H A] Ready Kind Stored Op Act.
  destruct (delivered _ _ _ _ _ J Kind Ready Stored) as [b [ys D]].
  pose proof (release_gate _ _ _ _ _ _ _ D) as Gate.
  destruct (finish_publish _ _ _ G Gate Op) as [snap [Image [OK Empty]]].
  destruct (release_io _ _ _ _ _ _ _ D) as [w W].
  pose proof (exclusive_target _ _ _ _ _ _ _ W) as Target.
  unfold image_target in Target. unfold release_action in Act;cbn zeta in Act,Target.
  rewrite Op,Image in Act,Target. destruct Target as [-> [-> Full]].
  destruct Act as [y [E Pair]]. inversion E;subst y.
  rewrite (blank_unblocked _ _ Empty) in Pair. inversion Pair;subst d q.
  pose proof (site_log _ _ _ L) as Before.
  destruct (site_durable _ _ _ P) as [Low Upper].
  pose proof (proj2 (CheckpointRelease _ _ empty_effects (display_log _ _ Before)
    (display_cache _ _ Before) OK Upper Gate (or_introl Empty) Op Image)) as Finish.
  destruct (src_core_release_barrier c empty_effects) as [x o].
  destruct Finish as [-> [_ [Log [Cache _]]]].
  destruct (proj1 (PublishBounds _ _) OK) as [Above [Applied [Stable _]]].
  pose proof (exclusive_volume _ _ _ _ _ _ _ W) as Shape.
  apply (plain_handler _ _ _ _ _ _ _ xs);try reflexivity;[repeat split|exact C| |constructor].
  change (replica s pool goals (set_c_base (reopen c) (Some snap)) xs (notify v t)).
  constructor.
  - constructor;[exact (site_options _ _ _ L)|exact (site_origin _ _ _ L)| |
      exact (site_hard _ _ _ L)|exact (stored_base _ _ _ _ Shape)|exact (site_source _ _ _ L)].
    constructor;[exact Log|exact Cache|exact (display_length _ _ Before)|exact (stored_root _ _ _ _ Shape)|].
    intros i I. change (snap_index snap < i <= c_last c) in I.
    exact (display_contents _ _ Before i ltac:(lia)).
  - destruct P as [_ [Base Com Tip Disp] K Learn Ack].
    constructor;[exact (conj Stable Upper)|constructor;[exact Applied|exact Com|exact Tip|exact Disp]|
      exact K|exact Learn|exact Ack].
  - apply (delivered_journal _ _ _ _ _ _ _ _ (archive_ok _ C) J D);try reflexivity.
    + exact (display_length _ _ Before).
    + symmetry;exact Full.
  - apply clear_gate;reflexivity.
  - exact H.
  - apply (copy_authority _ _ _ _ _ _ _ A (incl_refl _));try reflexivity;[now left|].
    intros Role Standing. apply (standing_frame _ _ _ _ Standing);try reflexivity.
    + exact (Nat.lt_le_incl _ _ Above).
    + rewrite Empty;reflexivity.
    + intro Bad;discriminate.
    + intro;right;auto.
Qed.
Theorem RestoreNotification s pool goals c xs v t d q :
  coherent s -> replica s pool goals c xs v -> settled v ->
  classify c t = Exclusive -> In t (reached v) ->
  io_type (active_write c) = operation_install -> release_action c empty_effects d q ->
  handler_post s pool goals c (notify v t) 0 d q.
Proof.
  intros C [L P J G H A] Ready Kind Stored Op Act.
  destruct (delivered _ _ _ _ _ J Kind Ready Stored) as [b [ys D]].
  pose proof (release_gate _ _ _ _ _ _ _ D) as Gate.
  destruct (finish_install _ _ _ G Gate Op) as [snap [tag [Image [OK [Role [From Reply]]]]]].
  destruct (release_io _ _ _ _ _ _ _ D) as [w W].
  pose proof (exclusive_target _ _ _ _ _ _ _ W) as Target.
  unfold image_target in Target. unfold release_action in Act;cbn zeta in Act,Target.
  rewrite Op,Image in Act,Target. destruct Target as [-> [_ [Size Anchor]]].
  destruct Act as [y [E Pair]]. inversion E;subst y.
  unfold unblocked,release_out in Pair. rewrite Reply in Pair.
  change (msg_to (ack c (c_leader c) tag (snap_index snap))) with (c_leader c) in Pair.
  rewrite (proj2 (truth_spec _) From) in Pair. inversion Pair;subst d q.
  pose proof (proj2 (proj2 (InstallRelease _ _ empty_effects _ Gate
    (proj1 (escrow_known _ _ _ G Gate)) Op Image eq_refl OK))) as Finish.
  cbn zeta in Finish.
  destruct Finish as [Log [Cache [Open [App [Dur [Last [Base [Applied [Com [Learn [Clear Suffix]]]]]]]]]]].
  set (keep := io_retain_suffix (active_write c)) in *.
  set (d := installed_snapshot c snap keep) in *.
  assert (Opt : c_opt d = c_opt c) by (unfold d;destruct keep;reflexivity).
  assert (Hard : c_hard d = c_hard c) by (unfold d;destruct keep;reflexivity).
  assert (Serial : c_serial d = c_serial c) by (unfold d;destruct keep;reflexivity).
  assert (Len : length ys = c_last d).
  { rewrite Last. destruct keep;[rewrite Size;exact (local_length _ _ _ L)|exact Size]. }
  pose proof (exclusive_volume _ _ _ _ _ _ _ W) as Shape.
  pose proof (exclusive_index _ _ _ _ _ _ _ W) as Index.
  pose proof (delivered_journal _ _ _ _ _ _ _ _ (archive_ok _ C) J D Opt Hard Base Serial Open Len Dur) as New.
  pose proof (disk_sourced s (here c) (archive_ok _ C)) as Source.
  rewrite (release_log _ _ _ _ _ _ _ D),(release_stable _ _ _ _ _ _ _ D) in Source.
  assert (SG : src_core_start d = snap_index snap) by (unfold d;destruct keep;reflexivity).
  assert (High : snap_index snap <= c_durable d).
  { rewrite Dur,<-Len. exact (covered_size _ _ _ Index). }
  apply (handler_same _ _ _ _ _ _ _ _ ys).
  - constructor;try reflexivity;try exact Opt.
    change (0 = 0 /\ c_dispatched c = 0 /\ c_dispatched d = 0 /\ c_base d = Some snap /\
      c_applied d = snap_index snap /\ c_commit d = snap_index snap).
    pose proof (restore_idle _ _ _ OK) as Idle.
    assert (Idle' : c_dispatched d = 0) by (unfold d;destruct keep;exact Idle).
    tauto.
  - exact C.
  - refine (extra_packets _ pool _ _ _ _ _ _ (stream_contains _ _)).
    change (replica s pool goals d ys (notify v t)).
    constructor.
    + constructor.
      * rewrite Opt;exact (site_options _ _ _ L).
      * rewrite Opt;exact (site_origin _ _ _ L).
      * constructor;[exact Log|exact Cache|exact Len|rewrite Opt,Base;exact (stored_root _ _ _ _ Shape)|].
        intros i I. rewrite SG,Last in I. destruct keep.
        -- rewrite Size. pose proof (restore_above _ _ _ OK).
           exact (display_contents _ _ (site_log _ _ _ L) i ltac:(lia)).
        -- lia.
      * rewrite Hard;exact (site_hard _ _ _ L).
      * unfold term;rewrite Opt,Hard,Base;exact (stored_base _ _ _ _ Shape).
      * unfold term;rewrite Hard;exact Source.
    + constructor;[rewrite SG;split;lia|exact App|rewrite Com;exact Index|rewrite Learn;exact Index|
        now apply ack_idle].
    + exact New.
    + apply clear_gate;[exact Open|unfold d;destruct keep;reflexivity].
    + unfold here;rewrite Opt;exact H.
    + apply (follow_authority _ _ _ _ _ _ _ A Role);unfold d;destruct keep;try reflexivity;auto.
  - constructor;[|constructor].
    assert (Time : period (leader_at c) = term d) by (unfold term;rewrite Hard;reflexivity).
    pose proof (SendSignature _ _ _ _ (leader_at c) (snap_index snap) tag C New Open Time Anchor High) as Sent.
    unfold ack in Sent;rewrite Opt,Hard in Sent;exact Sent.
Qed.

Require Export AppendCompletion.
Local Opaque ids Quorum.

(* A release witness is obtained from the concrete delivered ticket. Its
   switch and media belong to the same preceding submission. *)
Record released (s : scene) c xs v t b ys : Prop := {
  release_gate : closed_gate c;
  release_io : exists w, exclusive_state s c xs v w b ys;
  release_empty : waiting v = [];
  release_stable : stable_hard s (here c) = c_hard c;
  release_log : local_disk s (here c) = ys;
  release_base : recov_base (current_image v) = b;
  release_bound : channel_bound (c_opt c) (c_serial c) (notify v t)
}.

Lemma delivered s c xs v t :
  journal s c xs v -> classify c t = Exclusive -> settled v -> In t (reached v) ->
  exists b ys, released s c xs v t b ys.
Proof.
  intros J Kind Ready Stored.
  destruct (discard_delivered _ _ _ _ _ J Kind Ready Stored) as [w [b [ys [State [E [H [L B]]]]]]].
  exists b,ys. constructor;try assumption.
  - exact (proj1 (exclusive_tag _ _ Kind)).
  - now exists w.
  - exact (channel_notification _ _ _ _ (device_serial _ _ _ _ J) Stored).
Qed.
Lemma delivered_journal s c xs v t b ys d :
  registry s -> journal s c xs v -> released s c xs v t b ys ->
  c_opt d = c_opt c -> c_hard d = c_hard c -> c_base d = b -> c_serial d = c_serial c ->
  open_gate d -> length ys = c_last d -> c_durable d = c_last d ->
  journal s d ys (notify v t).
Proof.
  intros R J [_ _ E H L B Bound] Opt Hard Base Serial O Size Dur.
  apply free_journal;try assumption;unfold here;rewrite ?Opt,?Hard,?Base,?Serial;try assumption.
  exact (device_image _ _ _ _ J).
Qed.
Lemma blank_unblocked c o : gate_reply (c_barrier c) = empty_message -> unblocked c o = o.
Proof. unfold unblocked,release_out;intros ->;reflexivity. Qed.
Lemma released_reply s c xs :
  coherent s -> reply_on_disk s c xs ->
  stable_hard s (here c) = c_hard c -> local_disk s (here c) = xs ->
  authentic s (out_sends (unblocked c empty_effects)).
Proof.
  intros C [E|[[To _] F]] H L.
  - rewrite (blank_unblocked _ _ E);constructor.
  - unfold unblocked,release_out. rewrite (proj2 (truth_spec _) To).
    constructor;[exact (F s C (same_future _) H L)|constructor].
Qed.

Lemma submitted_standing s c xs v t :
  released s c xs v t (c_base c) xs -> io_type (active_write c) = operation_hard ->
  c_state c = phase_candidate -> standing s c xs -> standing s (reopen c) xs.
Proof.
  intros [_ [w W] E _ _ _ _] TypeOf Role Candidate.
  destruct Candidate as [T V Full Room New Log _ _ Votes _].
  constructor;try assumption;[intros D;discriminate| |reflexivity].
  intro. exact (proj1 (exclusive_vote _ _ _ _ _ _ _ W Role TypeOf) E).
Qed.

Theorem VoteNotification s pool goals c xs v t d q :
  coherent s -> replica s pool goals c xs v -> settled v ->
  classify c t = Exclusive -> In t (reached v) -> io_type (active_write c) = operation_hard ->
  release_action c empty_effects d q ->
  handler_post s pool goals c (notify v t) 0 d q.
Proof.
  intros C R Ready Kind Stored Op Act. destruct R as [L P J G H A].
  destruct (delivered _ _ _ _ _ J Kind Ready Stored) as [b [ys D]].
  destruct (release_io _ _ _ _ _ _ _ D) as [w W].
  pose proof (exclusive_target _ _ _ _ _ _ _ W) as Target.
  unfold image_target in Target;cbn zeta in Target;rewrite Op in Target.
  destruct Target as [-> [-> Full]].
  pose proof (release_log _ _ _ _ _ _ _ D) as Disk.
  pose proof (release_stable _ _ _ _ _ _ _ D) as Hard.
  assert (Opened : replica s pool goals (reopen c) xs (notify v t)).
  { constructor.
    - apply (log_frame _ _ _ _ L);reflexivity.
    - apply (positions_frame _ _ _ _ P);try reflexivity;now left.
    - apply (delivered_journal _ _ _ _ _ _ _ _ (archive_ok _ C) J D);try reflexivity.
      + exact (display_length _ _ (site_log _ _ _ L)).
      + symmetry;exact Full.
    - apply clear_gate;reflexivity.
    - exact H.
    - apply (copy_authority _ _ _ _ _ _ _ A (incl_refl _));try reflexivity;[now left|].
      exact (submitted_standing _ _ _ _ _ D Op). }
  unfold release_action in Act;cbn zeta in Act. rewrite Op in Act;cbn [operation_hard] in Act.
  destruct (c_state c =? phase_candidate) eqn:Role.
  - apply Nat.eqb_eq in Role. pose proof (phase_campaign _ _ _ _ _ A Role) as Candidate.
    rewrite (blank_unblocked _ _ (wants_clear _ _ _ Candidate)) in Act.
    pose proof (local_member _ _ _ L) as N.
    apply (handler_shift s pool goals c (reopen c) _ _ _ _ ltac:(repeat split)).
    apply (CountReplica _ _ _ _ _ _ _ empty_effects _ _ C Opened eq_refl Role N);try assumption;
      [|repeat split|reflexivity].
    apply ready_ballot;[exact (archive_ok _ C)|rewrite Hard;reflexivity|
      rewrite Hard;exact (wants_grant _ _ _ Candidate)| |rewrite Disk;apply own_version].
    change (here c <> 0);unfold node in N;lia.
  - inversion Act;subst d q.
    pose proof (released_reply _ _ _ C (escrow_hard _ _ _ G (release_gate _ _ _ _ _ _ _ D) Op)
      Hard Disk) as Mail.
    unfold unblocked,release_out in *;destruct (truth _);
      apply (plain_handler _ _ _ _ _ _ _ xs);try reflexivity;try assumption;try solve [repeat split].
    exact (extra_packets _ _ _ _ _ _ _ Opened (stream_contains _ _)).
Qed.
Lemma leader_resend s pool goals c xs v flag :
  replica s pool goals c xs v -> c_state c = phase_leader ->
  replica s pool goals (set_c_resend c flag) xs v.
Proof.
  intros R Role. pose proof (replica_office _ _ _ _ _ _ R) as A.
  apply (same_replica _ _ _ _ _ _ _ _ _ R);try reflexivity;[constructor;auto|now left|].
  apply (leader_authority _ _ _ (set_c_resend c flag) _ Role (phase_window _ _ _ _ _ A) (phase_mask _ _ _ _ _ A)).
  apply (copy_leadership _ _ _ _ _ _ _ (phase_serving _ _ _ _ _ A Role) (incl_refl _));
    try reflexivity;now left.
Qed.

Lemma tail_pending s c xs : escrow s c xs -> closed_gate c ->
  (io_type (active_write c) = operation_append \/ io_type (active_write c) = operation_replace) ->
  c_durable c < c_last c /\ gate_reply (c_barrier c) = empty_message.
Proof.
  intros G Closed Op. destruct G;try solve [exfalso;apply (no_queue _ Closed);auto];
    try solve [split;assumption];destruct Op;unfold operation_append,operation_hard,
    operation_replace,operation_install,operation_publish in *;congruence.
Qed.

Theorem TailNotification s pool goals c xs v t d q :
  coherent s -> replica s pool goals c xs v -> settled v ->
  classify c t = Exclusive -> In t (reached v) ->
  (io_type (active_write c) = operation_append \/ io_type (active_write c) = operation_replace) ->
  release_action c empty_effects d q ->
  handler_post s pool goals c (notify v t) 0 d q.
Proof.
  intros C [L P J G H A] Ready Kind Stored Op Act.
  destruct (delivered _ _ _ _ _ J Kind Ready Stored) as [b [ys D]].
  destruct (release_io _ _ _ _ _ _ _ D) as [w W].
  pose proof (exclusive_target _ _ _ _ _ _ _ W) as Target.
  destruct (tail_pending _ _ _ G (release_gate _ _ _ _ _ _ _ D) Op) as [Limit Blank].
  unfold image_target in Target. unfold release_action in Act;cbn zeta in Act,Target.
  assert (Shape : b = c_base c /\ ys = xs /\ c_state c <> phase_candidate)
    by (destruct Op as [E|E];rewrite E in Target;exact Target).
  assert (Step : (d,q) = append_release c empty_effects)
    by (destruct Op as [E|E];rewrite E in Act;exact Act).
  destruct Shape as [-> [-> Other]].
  pose proof (site_acks _ _ _ P) as Ack.
  assert (New : replica s pool goals (installed_tail c) xs (notify v t)).
  { constructor.
    - apply (log_frame _ _ _ _ L);reflexivity.
    - destruct P as [Dur App Com Learn _].
      constructor;[change (src_core_start c <= c_last c <= c_last c);lia|
        apply (monotone_cursors _ _ App);try reflexivity;exact (cursor_tip _ App)|exact Com|exact Learn|intros i [I K];exfalso;apply (Nat.lt_irrefl i);exact (Nat.le_lt_trans _ _ _ K I)].
    - apply (delivered_journal _ _ _ _ _ _ _ _ (archive_ok _ C) J D);try reflexivity.
      exact (display_length _ _ (site_log _ _ _ L)).
    - apply clear_gate;reflexivity.
    - exact H.
    - apply (copy_authority _ _ _ _ _ _ _ A (incl_refl _));try reflexivity;[now left|contradiction]. }
  unfold append_release in Step. rewrite (blank_unblocked _ _ Blank) in Step.
  destruct (Nat.eqb_spec (c_state c) phase_leader) as [Role|Role].
  - inversion Step;subst d q. apply (plain_handler _ _ _ _ _ _ _ xs);try reflexivity;
      [repeat split|exact C|exact (leader_resend _ _ _ _ _ _ _ New Role)|constructor].
  - destruct (eligible_ack c (c_last c)) eqn:Eligible;inversion Step;subst d q;
      apply (plain_handler _ _ _ _ _ _ _ xs);try reflexivity;try assumption;try solve [repeat split|constructor].
    + exact (extra_packets _ _ _ _ _ _ _ New (stream_contains _ _)).
    + constructor;[|constructor].
      exact (acknowledged_send _ _ _ _ (c_durable c) (c_last c) C (replica_journal _ _ _ _ _ _ New)
        eq_refl Ack (conj Limit (le_n _)) (le_n _) Eligible).
Qed.

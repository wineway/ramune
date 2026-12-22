Require Export Arrivals.
Local Opaque ids Quorum.

Lemma tie_equal c d i : metadata d i = metadata c i -> slot_tied c d i.
Proof. intros E. unfold slot_tied. rewrite E;auto. Qed.

Record journal_frame c d : Prop := {
  journal_options : c_opt d = c_opt c;
  journal_base : c_base d = c_base c;
  journal_length : c_last d = c_last c;
  journal_durable : c_durable d = c_durable c;
  journal_tickets : forall i, c_durable c < i <= c_last c -> slot_tied c d i;
  journal_serial : c_serial c <= c_serial d;
  journal_hard : c_hard d = c_hard c;
  journal_barrier : c_barrier d = c_barrier c;
  journal_role : closed_gate c -> c_state d = c_state c /\ c_leader d = c_leader c
}.

Ltac frame_journal :=
  constructor; first [reflexivity | apply le_n | intros;apply tie_equal;reflexivity | intros;split;reflexivity].

Lemma image_frame s c d xs b ys :
  journal_frame c d -> closed_gate c -> image_target s c xs b ys -> image_target s d xs b ys.
Proof.
  intros [O Base L D Slots Seq H G Role] Closed.
  destruct (Role Closed) as [R A].
  unfold image_target,active_write,leader_at,here,term. now rewrite G,R,A,L,D,Base,H.
Qed.

Theorem JournalLocal s c d xs v :
  journal_frame c d -> journal s c xs v -> journal s d xs v.
Proof.
  intros Frame [I V T Copy Epoch Q Stable X].
  destruct Frame as [O Base L D Slots Seq H G Role].
  assert (Closed : closed_gate d -> closed_gate c) by (unfold closed_gate;now rewrite G).
  constructor.
  - rewrite O. exact I.
  - rewrite O. exact (channel_left _ _ _ _ V Seq).
  - unfold here. rewrite O.
    exact (same_tickets _ _ _ _ _ O L D Slots eq_refl eq_refl eq_refl T).
  - unfold here;now rewrite D,O.
  - unfold here;now rewrite H,O.
  - unfold open_gate,draining. rewrite O,G,Base;exact Q.
  - unfold here,open_gate. rewrite O,G,H;exact Stable.
  - intro Gate. specialize (Closed Gate). destruct (X Closed) as [None [w [b [ys Plan]]]].
    split.
    + intros i K. rewrite L,D in K. destruct (Slots i K) as [_ [B A]]. rewrite B,A;auto.
    + exists w,b,ys. destruct Plan as [Id Write Shape Cover Shares Target Vote].
      destruct (Role Closed) as [R A]. constructor.
      * unfold active_write;now rewrite G.
      * now rewrite O,H.
      * now rewrite O,H.
      * exact Cover.
      * now rewrite D.
      * eapply image_frame;[constructor;eauto|exact Closed|exact Target].
      * unfold here,active_write. rewrite R,O,H,G. exact Vote.
Qed.

Theorem JournalDrain s c d xs v :
  journal s c xs v -> open_gate c \/ draining c -> draining d ->
  c_opt d = c_opt c -> c_base d = c_base c ->
  c_last d = c_last c -> c_durable d = c_durable c ->
  c_log d = c_log c -> c_serial c <= c_serial d ->
  fixed_extends (c_hard c) (c_hard d) ->
  journal s d xs v.
Proof.
  intros [I V T Copy Epoch Q Stable X] Ready Drain O Base L D Log Seq Extended.
  constructor.
  - now rewrite O.
  - rewrite O;exact (channel_left _ _ _ _ V Seq).
  - unfold here. rewrite O. apply (same_tickets c _ v);try reflexivity;try assumption.
    intros;apply tie_equal;unfold metadata;now rewrite Log.
  - unfold here;now rewrite D,O.
  - unfold here;rewrite O. exact (fixed_after _ _ _ Epoch Extended).
  - intros _. rewrite O,Base;exact (Q Ready).
  - unfold open_gate;unfold draining in Drain;rewrite Drain;discriminate.
  - intro Closed. exfalso;exact (no_barrier _ (or_intror Drain) Closed).
Qed.

Theorem JournalCallback s c v xs t o d q :
  registry s -> journal s c xs v -> known_gate c ->
  retained c -> src_core_start c <= c_durable c ->
  settled v -> classify c t = Ordinary -> In t (reached v) ->
  ordinary_action c t o d q ->
  journal s d xs (notify v t).
Proof.
  intros R J Mode Log L Settled Ordinary Stored Step.
  assert (Free : open_gate c \/ draining c).
  { destruct Mode as [A|[B|C]];[now left|now right|].
    exfalso. exact (closed_ordinary _ _ _ _ _ J Ordinary C). }
  pose proof (device_buffer _ _ _ _ J Free) as Buffer.
  destruct (OrdinaryNotification _ _ _ _ _ _ _ _ _ Log L (device_limit _ _ _ _ R J)
    (device_serial _ _ _ _ J) Settled (device_tickets _ _ _ _ J)
    (buffer_queue _ _ _ _ _ Buffer) Ordinary Stored Step) as [Bound [After New]].
  destruct Step as [Frame Rest].
  assert (O : c_opt d = c_opt c) by (rewrite Frame;reflexivity).
  constructor;[rewrite O;exact (device_image _ _ _ _ J)|exact New| | | | | |].
  - unfold here;rewrite O;exact After.
  - unfold here;rewrite O. apply share_sym,share_prefix;[exact (buffer_prefix _ _ _ _ _ Buffer)|].
    rewrite (disk_length _ _ R);exact Bound.
  - rewrite Frame. exact (device_epoch _ _ _ _ J).
  - intros _. rewrite Frame. exact (same_buffered _ _ _ _ v (notify v t) eq_refl eq_refl Buffer).
  - rewrite Frame. exact (device_stable _ _ _ _ J).
  - rewrite Frame. intros Closed. exfalso. exact (no_barrier _ Free Closed).
Qed.

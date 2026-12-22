Require Export Journal.
Local Opaque ids Quorum.

Definition media_motion s z n :=
  by_owner n s z /\ decisions z = decisions s /\ elections z = elections s /\ tapes z = tapes s /\
  fixed_extends (stable_hard s n) (stable_hard z n).

Lemma buffer_shape s c xs v : displays c xs -> journal s c xs v ->
  open_gate c \/ draining c ->
  storage_shape (c_opt c) (stable_hard s (here c)) (c_base c) xs.
Proof.
  intros [R _ Size Root _] J Mode.
  pose proof (proj1 (proj2 (device_image _ _ _ _ J))) as Shape.
  rewrite (buffer_base _ _ _ _ _ (device_buffer _ _ _ _ J Mode)) in Shape.
  constructor;[exact (stored_hard _ _ _ _ Shape)|exact (stored_base _ _ _ _ Shape)|exact Root| |].
  - rewrite Size,<-start_index,<-(capacity_agrees _ R);exact (retained_size _ R).
  - rewrite Size;exact (top_range _ R).
Qed.

Lemma orphan_journal s c xs v w head rest :
  journal s c xs v -> waiting v = head::rest -> In w rest ->
  journal s c xs (detached v w).
Proof.
  intros [I B T P E Q H X] W Later.
  constructor;[exact I|exact (ChannelArrival _ _ _ _ B (store_later _ _ _ _ W Later))|
     |exact P|exact E| |exact H|].
  - apply (same_tickets c _ v);try reflexivity;[intros;unfold slot_tied;auto|exact T].
  - intros A;exact (same_buffered _ _ _ _ v (detached v w) eq_refl eq_refl (Q A)).
  - intro Closed. destruct (proj2 (X Closed)) as [a [b [ys S]]].
    destruct (proj2 (exclusive_switch _ _ _ _ _ _ _ S)) as [[L _]|[L _]];rewrite W in L;[|discriminate].
    injection L as _ L;subst;contradiction.
Qed.
Lemma arrive_buffered s c xs v w rest :
  registry s -> displays c xs -> journal s c xs v -> open_gate c \/ draining c ->
  waiting v = w::rest -> exists z, registry z /\ media_motion s z (here c) /\
    journal z c xs (expose v w rest).
Proof.
  intros R D J Mode Wait. pose proof (device_buffer _ _ _ _ J Mode) as Buf.
  destruct (ConnectOrdinary _ _ _ _ _ _ _ R (device_image _ _ _ _ J)
    Buf (buffer_shape _ _ _ _ D J Mode) Wait) as
    [z [Z [Owner [Dec [Vote [Log [Same [Size [Installed Now]]]]]]]]].
  change (stable_hard z (here c) = stable_hard s (here c)) in Same.
  change (durable_size z (here c) = durable_size s (here c) + width w) in Size.
  exists z. split;[exact Z|]. split.
  - split;[exact Owner|]. split;[exact Dec|]. split;[exact Vote|]. split;[exact Log|].
    rewrite Same;apply fixed_self.
  - constructor.
    + exact Installed.
    + exact (ChannelArrival _ _ _ _ (device_serial _ _ _ _ J) (store_next _ _ _ Wait)).
    + rewrite Size. exact (tickets_exposed _ _ _ _ _ _ _ Wait (buffer_queue _ _ _ _ _ Buf)
        (device_tickets _ _ _ _ J)).
    + apply share_sym,share_prefix;[exact (buffer_prefix _ _ _ _ _ Now)|].
      rewrite disk_length by auto. rewrite Size. pose proof (device_limit _ _ _ _ R J);lia.
    + rewrite Same. exact (device_epoch _ _ _ _ J).
    + intros _. exact Now.
    + intro Open. rewrite Same. exact (device_stable _ _ _ _ J Open).
    + intro Closed;exfalso. exact (no_barrier _ Mode Closed).
Qed.

Lemma arrive_exclusive s c xs v w rest :
  registry s -> journal s c xs v -> closed_gate c ->
  waiting v = w::rest -> exists z, registry z /\ media_motion s z (here c) /\
    journal z c xs (expose v w rest).
Proof.
  intros R J Gate Wait.
  destruct (device_closed _ _ _ _ J Gate) as [Empty [a [b [ys [Id Switch Shape Cover Copy Target Vote]]]]].
  destruct (ConnectExclusive _ _ _ _ _ _ _ _ _ R Switch Shape Cover Wait) as
    [z [Z [Owner [Dec [Won [Log [Epoch [Hard [Disk [Installed [Written Evidence]]]]]]]]]]].
  pose proof (extended _ _ (progress _ _ _ Owner)) as G.
  exists z. split;[exact Z|]. split.
  - split;[exact Owner|]. split;[exact Dec|]. split;[exact Won|]. split;[exact Log|exact Epoch].
  - constructor.
    + exact Installed.
    + exact (ChannelArrival _ _ _ _ (device_serial _ _ _ _ J) (store_next _ _ _ Wait)).
    + apply no_heads;exact Empty.
    + unfold here;now rewrite Disk.
    + unfold here;rewrite Hard;apply fixed_self.
    + intro Ready;exfalso. exact (no_queue _ Gate Ready).
    + intros _. exact Hard.
    + intros _. split;[exact Empty|]. exists a,b,ys. constructor;
        [exact Id|exact Written|exact Shape|exact (old_cover _ _ _ _ R G Cover)|exact Copy|
         exact (target_earlier _ _ _ _ _ _ G Target)|auto].
Qed.

Theorem JournalArrival s c xs v u :
  registry s -> displays c xs -> known_gate c -> journal s c xs v ->
  storage_event v u -> exists z, registry z /\ media_motion s z (here c) /\ journal z c xs u.
Proof.
  intros R D Mode J Event. destruct Event as [v w head rest W Late|v w rest W].
  - exists s. split;[exact R|]. split;[|exact (orphan_journal _ _ _ _ _ _ _ J W Late)].
    split;[apply stutter_owner|]. do 3 (split;[reflexivity|]). apply fixed_self.
  - destruct Mode as [Open|[Drain|Closed]].
    + exact (arrive_buffered _ _ _ _ _ _ R D J (or_introl Open) W).
    + exact (arrive_buffered _ _ _ _ _ _ R D J (or_intror Drain) W).
    + exact (arrive_exclusive _ _ _ _ _ _ R J Closed W).
Qed.

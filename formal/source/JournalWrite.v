Require Export JournalLocal.
Local Opaque ids Quorum.

Lemma journal_idle s c xs v :
  registry s -> journal s c xs v -> open_gate c \/ draining c ->
  length xs = c_last c -> c_last c = c_durable c ->
  local_disk s (here c) = xs /\ waiting v = [] /\
  current_image v = cut_view (stable_hard s (here c)) (c_base c) xs.
Proof.
  intros R J Ready Size Drained.
  pose proof (device_buffer _ _ _ _ J Ready) as Buf.
  pose proof (device_limit _ _ _ _ R J).
  destruct (buffer_complete _ _ _ _ _ R Buf ltac:(unfold here in *;lia)) as [Log Wait].
  split;[exact Log|]. split;[exact Wait|]. pose proof (proj1 (device_image _ _ _ _ J)) as Image.
  now rewrite (buffer_base _ _ _ _ _ Buf),Log in Image.
Qed.

Theorem JournalAppend s c xs v d ys w a :
  journal s c xs v -> open_gate c -> open_gate d ->
  src_core_start c <= c_durable c -> appended_ticket c d w ->
  c_hard d = c_hard c -> c_base d = c_base c ->
  prefix_of xs ys -> anchored s a ys -> period a = term c ->
  block (c_hard c) ys (length xs) (length ys) w ->
  journal s d ys (enqueue v w).
Proof.
  intros J Free Clear Range Append H B P A Term Write.
  pose proof (device_stable _ _ _ _ J Free) as Stable.
  destruct (ReserveOrdinary _ _ _ _ _ (device_serial _ _ _ _ J)
    (device_tickets _ _ _ _ J) Range Append) as [Serial Tickets].
  pose proof (append_options _ _ _ Append) as O.
  constructor;[rewrite O;exact (device_image _ _ _ _ J)|exact Serial| | | | | |].
  - unfold here. rewrite O. exact Tickets.
  - unfold here. rewrite O,(append_durable _ _ _ Append).
    apply (share_trans _ xs);[apply share_sym,share_prefix;[exact P|]|exact (device_prefix _ _ _ _ J)].
    exact (proj1 (device_prefix _ _ _ _ J)).
  - unfold here;rewrite O,H. exact (device_epoch _ _ _ _ J).
  - intros _. rewrite O,B. apply (buffered_enqueue _ _ _ _ _ _ a _ (device_buffer _ _ _ _ J (or_introl Free)) P A).
    + exact (eq_trans Term (eq_sym (f_equal hard_term Stable))).
    + unfold here in Stable. rewrite Stable;exact Write.
  - intros _. unfold here;rewrite O,H;exact Stable.
  - intro Closed. exfalso. exact (no_barrier _ (or_introl Clear) Closed).
Qed.

Record switches_to (s : scene) c v d w b xs ys : Prop := {
  switch_options : c_opt d = c_opt c;
  switch_serial : c_serial d = S (c_serial c);
  switch_request : tkt_incarnation (io_id w) = opt_incarnation (c_opt c) /\
    tkt_serial (io_id w) = S (c_serial c);
  switch_active : set_io_batch w [] = active_write d;
  switch_pending : closed_gate d;
  switch_quiet : no_tickets d;
  switch_data : next_disk (current_image v) w = cut_view (c_hard d) b ys;
  switch_valid : prospective s (here d) (c_hard d) ys;
  switch_shape : storage_shape (c_opt d) (c_hard d) b ys;
  switch_cover : covered s ys (cut b);
  switch_common : shares_to xs (local_disk s (here d)) (c_durable d) /\
    shares_to xs ys (c_durable d);
  switch_semantics : image_target s d xs b ys;
  switch_self : c_state d = phase_candidate -> io_type (active_write d) = operation_hard ->
    hard_term (stable_hard s (here d)) < term d
}.

Theorem JournalExclusive s c v d w b xs ys :
  installed s (c_opt c) (current_image v) -> channel_bound (c_opt c) (c_serial c) v ->
  waiting v = [] -> switches_to s c v d w b xs ys ->
  journal s d xs (enqueue v w).
Proof.
  intros I V Clear [O Seq [Inc Tag] Match Gate None Written Move Shape Index [Prior Copy] Target Vote].
  constructor.
  - rewrite O;exact I.
  - rewrite O,Seq;exact (proj1 (ChannelSubmission _ _ _ _ V Inc Tag)).
  - apply no_heads;exact None.
  - exact Prior.
  - destruct Move as [p [[T _] [Grant [F _]]]]. rewrite <-F. exact (conj T Grant).
  - intro Free. exfalso;exact (no_queue _ Gate Free).
  - intro Free. exfalso;exact (no_queue _ Gate (or_introl Free)).
  - intros _. split;[exact None|]. exists w,b,ys.
    constructor;[exact Match|now apply switch_queued|exact Shape|exact Index|exact Copy|exact Target|].
    intros Candidate Hard. split;[cbn [enqueue waiting];rewrite Clear;discriminate|intros;auto].
Qed.

Theorem JournalHard s c xs v :
  registry s -> journal s c xs v -> draining c -> c_last c = c_durable c ->
  displays c xs -> storage_shape (c_opt c) (c_hard c) (c_base c) xs ->
  covered s xs (src_core_start c) ->
  (c_state c = phase_candidate -> hard_term (stable_hard s (here c)) < term c) ->
  journal s (submit_write c (hard_write c)) xs (enqueue v (hard_write c)).
Proof.
  intros R J Drain Full Display Shape Index Candidate.
  pose proof (display_length _ _ Display) as Length.
  destruct (journal_idle _ _ _ _ R J (or_intror Drain) Length Full) as [Log [Wait Image]].
  apply (JournalExclusive s c _ _ _ (c_base c) _ xs (device_image _ _ _ _ J) (device_serial _ _ _ _ J) Wait).
  constructor;try reflexivity.
  - now split.
  - apply no_pending. exact (eq_sym Full).
  - rewrite Image;reflexivity.
  - change (prospective s (here c) (c_hard c) xs). rewrite <-Log.
    exact (image_hard _ _ _ R (device_epoch _ _ _ _ J)).
  - exact Shape.
  - now rewrite <-start_index.
  - split;[exact (device_prefix _ _ _ _ J)|apply equal_share;change (c_durable c <= length xs);lia].
  - split;[reflexivity|]. split;[reflexivity|exact Full].
  - intros Active _. apply Candidate;exact Active.
Qed.

Lemma discard_delivered s c xs v t :
  journal s c xs v -> classify c t = Exclusive -> settled v -> In t (reached v) ->
  exists w b ys, exclusive_state s c xs v w b ys /\
    waiting v = [] /\ stable_hard s (here c) = c_hard c /\
    local_disk s (here c) = ys /\ recov_base (current_image v) = b.
Proof.
  intros J E Clear Ready. destruct (exclusive_tag _ _ E) as [Gate Tag].
  destruct (proj2 (device_closed _ _ _ _ J Gate)) as [w [b [ys S]]].
  exists w,b,ys. split;[exact S|].
  apply (ExclusiveNotification _ _ _ _ _ _ _ (exclusive_switch _ _ _ _ _ _ _ S) Clear).
  rewrite Tag,<-(exclusive_match _ _ _ _ _ _ _ S) in Ready. exact Ready.
Qed.

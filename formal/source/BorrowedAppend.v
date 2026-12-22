Require Export BorrowedAdvance.
Local Opaque ids Quorum.

Lemma follower_borrow c m k d o op :
  length (msg_batch m) <= opt_batch (c_opt c) -> independent o ->
  matches_request c m d -> append_allowed c m k ->
  buffers d (request_io c m k op o).
Proof.
  intros Size Free Matches Choice. split;[exact (proj1 (buffer_free d _ Free))|].
  change (borrowed d k (remaining m k)). right.
  pose proof (proj1 (write_shared _ _ _ Choice)) as Start.
  pose proof (overlap_range _ _ _ _ (write_overlap _ _ _ Choice)) as Range.
  pose proof (write_position _ _ _ Choice) as Position.
  pose proof (matched_finish _ _ _ Matches) as End.
  destruct (remaining_size m k ltac:(lia)) as [Bound Len].
  split.
  - unfold src_core_start. rewrite (matched_base _ _ _ Matches). fold (src_core_start c). lia.
  - split;[lia|]. split;[rewrite (matched_opt _ _ _ Matches);lia|].
    intros j J. rewrite (matched_entries _ _ _ Matches (k+j) ltac:(lia)).
    pose proof (remaining_at m k (k+j) ltac:(lia) ltac:(lia)) as Read.
    replace (k+j-k) with j in Read by lia. exact Read.
Qed.

Lemma incoming_borrow c m k a d o q :
  length (msg_batch m) <= opt_batch (c_opt c) -> independent o ->
  choice c m k a -> received c m o k a d q -> buffers d q.
Proof.
  intros Size Free Choice. destruct Choice as [Old| |Share Matches Last|Allow Last|Allow Last].
  1,2: intros [_ ->];unfold reject_append;apply buffer_free;
    destruct (truth _);[apply independent_send;[exact Free|reflexivity]|exact Free].
  - intros [_ [_ [_ [_ [_ ->]]]]]. unfold ack_effect. apply buffer_free.
    destruct (andb _ _);[apply independent_send;[exact Free|reflexivity]|exact Free].
  - intros [Log [_ [_ [_ [_ ->]]]]]. exact (follower_borrow _ _ _ _ _ _ Size Free Log Allow).
  - intros [Log [_ [_ [_ [_ ->]]]]]. exact (follower_borrow _ _ _ _ _ _ Size Free Log Allow).
Qed.

Lemma install_free c m snap o :
  independent o -> independent (snd (install_result c m snap o)).
Proof.
  intros Free. unfold install_result.
  destruct (wrong_snapshot _ _ _);[exact Free|].
  destruct (Nat.leb _ _).
  - destruct (andb _ _);[apply independent_send;[exact Free|reflexivity]|exact Free].
  - destruct (orb _ _);[exact Free|]. destruct (keep_suffix c snap).
    + destruct (wrong_origin c snap);[exact Free|split;[exact (proj1 Free)|reflexivity]].
    + split;[exact (proj1 Free)|reflexivity].
Qed.

Lemma contact_buffers c m o d q status :
  length (msg_batch m) <= opt_batch (c_opt c) -> independent o ->
  leader_contact c m o d q status -> buffers d q.
Proof.
  intros Size Free [_ Case].
  destruct (Nat.eqb _ _).
  - apply buffer_free. destruct (src_write_barrier_blocked _);injection Case as _ ->;[exact Free|].
    apply independent_send;[exact Free|reflexivity].
  - destruct (src_write_barrier_blocked _);[injection Case as _ ->;apply buffer_free;exact Free|].
    destruct (Nat.eqb _ _).
    + destruct Case as [k [_ [Plan Receive]]]. exact (incoming_borrow _ _ _ _ _ _ _ Size Free Plan Receive).
    + destruct Case as [s [_ E]]. apply buffer_free.
      pose proof (install_free c m s o Free) as Result. rewrite <- E in Result. exact Result.
Qed.

Lemma follow_buffers c m o d q status :
  length (msg_batch m) <= opt_batch (c_opt c) -> independent o ->
  followed c m o d q status -> buffers d q.
Proof.
  intros Size Free. unfold followed. destruct (another_leader _ _).
  - intro E;injection E as _ -> _;apply buffer_free;exact Free.
  - intro F. eapply (contact_buffers _ _ (tick_reset o));[|exact Free|exact F].
    unfold follower. destruct (negb _);exact Size.
Qed.

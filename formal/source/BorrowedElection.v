Require Export BorrowedAppend.
Local Opaque ids Quorum.

Lemma independent_election c o : independent o -> independent (election_mail c o).
Proof.
  intros [Mail Io]. split;[|exact Io]. cbn [out_sends election_mail set_out_sends].
  apply Forall_app. split;[exact Mail|]. rewrite Forall_map,Forall_forall.
  intros i _. unfold solicit. destruct (Nat.eqb _ _);reflexivity.
Qed.

Lemma elected_buffers c o d q : retained c -> independent o ->
  elected_action c o d q -> buffers d q.
Proof.
  intros Log Free [Wire [_ [_ [Last [_ [Value [_ Io]]]]]]].
  pose proof (wire_frame _ _ _ _ _ Wire) as Frame.
  split.
  - rewrite (wire_out _ _ _ _ _ Wire),Frame.
    cbn [out_sends set_out_sends]. apply Forall_app.
    split;[exact (proj1 (buffer_free (elected c) _ Free))|].
    exact (packet_views (elected c) (S (c_serial c)) (recipients c)).
  - rewrite Io. change (borrowed d (S (c_last c)) [noop c]).
    assert (Base : src_core_start d = src_core_start c) by (rewrite Frame;reflexivity).
    assert (Opt : c_opt d = c_opt c) by (rewrite Frame;reflexivity).
    pose proof (ring_dimensions _ (valid_ring _ Log)) as Room. rewrite (mirror_agrees _ Log) in Room.
    pose proof (live_range _ Log) as Range. right. rewrite Base,Opt,Last.
    cbn [length]. split;[lia|]. split;[lia|]. split;[lia|].
    intros [|j] J;[|cbn [length] in J;lia]. rewrite Nat.add_0_r, Value;reflexivity.
Qed.

Lemma count_buffers c i o d q : retained c -> independent o ->
  counted c i o d q -> buffers d q.
Proof.
  intros Log Free. unfold counted. destruct (decided _).
  - intro Win. exact (elected_buffers (add_vote c i) _ _ _ ltac:(now apply (same_storage c)) Free Win).
  - intros [_ ->]. apply buffer_free. destruct (Nat.eqb _ _);[apply independent_election|];exact Free.
Qed.

Lemma append_release_free c o :
  independent (unblocked c o) -> independent (snd (append_release c o)).
Proof.
  intros U. unfold append_release. destruct (Nat.eqb _ _);[exact U|].
  destruct (eligible_ack _ _);[apply independent_send;[exact U|reflexivity]|exact U].
Qed.

Lemma release_buffers c o d q :
  retained c -> pending_or_empty (c_barrier c) -> independent o ->
  release_action c o d q -> buffers d q.
Proof.
  intros Log Reply Free. pose proof (independent_release _ _ Reply Free) as U.
  unfold release_action. destruct (io_type _) as [|[|[|[|[|op]]]]].
  - destruct (Nat.eqb _ _).
    + intro Count. exact (count_buffers (reopen c) _ (unblocked c o) _ _ ltac:(now apply (same_storage c)) U Count).
    + intro E;injection E as _ ->;apply buffer_free;exact U.
  - intro E. pose proof (append_release_free c o U) as B. rewrite <- E in B. apply buffer_free;exact B.
  - intro E. pose proof (append_release_free c o U) as B. rewrite <- E in B. apply buffer_free;exact B.
  - intros [s [_ E]];injection E as _ ->. apply buffer_free;exact U.
  - intros [s [_ E]];injection E as _ ->. apply buffer_free;exact U.
  - contradiction.
Qed.

Theorem PersistenceLifetimes c t ok d q status :
  operable c -> persistence c t ok d q status -> buffers d q.
Proof.
  intro State. unfold persistence.
  destruct (classify c t) eqn:Class.
  - intro E;injection E as _ -> _;apply buffer_free;exact independent_empty.
  - destruct ok;[|intro E;injection E as _ -> _;apply buffer_free;exact independent_empty].
    apply current_exclusive in Class as [_ Match]. apply exclusive_guard in Match.
    intros [_ Release]. exact (release_buffers _ _ _ _ (state_log _ State)
       (proj1 (state_submitted _ State (proj1 Match))) independent_empty Release).
  - destruct ok;[|intro E;injection E as _ -> _;apply buffer_free;exact independent_empty].
    intros [_ [_ [_ [_ Ack]]]]. apply buffer_free.
    destruct Ack;try exact independent_empty. apply independent_send;[exact independent_empty|reflexivity].
Qed.

Require Export BorrowedClient.

Theorem StepLifetimes choose c e d q status :
  local_transition choose c e d q status -> buffers d q.
Proof.
  intro H. destruct H as [| | |b r d q status Start Call Event Live Advance Move];
    try solve [apply buffer_free;exact independent_empty].
  exact (MovementLifetimes _ _ _ _ _ Move (HandlerLifetimes _ _ _ _ _ (proj1 Start) Event)).
Qed.

Definition range_visible c xs first batch :=
  batch <> [] ->
    src_core_start c < first /\ first + length batch <= c_last c + 1 /\
    req_core_view c first (length batch) /\ src_core_view c first (length batch) = batch /\
    interval xs (first-1) (first-1+length batch) = batch.

Lemma borrowed_interval c xs first batch :
  displays c xs -> borrowed c first batch -> range_visible c xs first batch.
Proof.
  intros Log View Live.
  pose proof (BorrowedView _ _ _ (display_log _ _ Log) View Live) as [Def Bytes].
  destruct View as [Empty|[Low [High [Limit Exact]]]];[contradiction|].
  split;[exact Low|]. split;[exact High|]. split;[exact Def|]. split;[exact Bytes|].
  rewrite <- (segment_exact _ _ (first-1) (first-1+length batch) Log ltac:(lia) ltac:(lia)).
  unfold segment. replace (first - 1 + length batch - (first - 1)) with (length batch) by lia.
  replace (first - 1 + 1) with first by lia. symmetry;now apply reflects_exact.
Qed.

Definition visible_outputs c q xs :=
  (forall m, In m (out_sends q) -> range_visible c xs (S (msg_index m)) (msg_batch m)) /\
  range_visible c xs (tkt_first (io_id (out_io q))) (io_batch (out_io q)).

Definition checked_buffers action :=
  match action with
  | run_core _ _ _ _ _ d q _ =>
      buffers d q /\ exists xs, displays d xs /\ visible_outputs d q xs
  | _ => True
  end.

Theorem BufferLifetimes actions : Forall call_verified actions -> Forall checked_buffers actions.
Proof.
  rewrite !Forall_forall. intros Calls action Present. specialize (Calls action Present).
  destruct action as [n choose c e old d q status| |];try exact I.
  destruct Calls as [_ [_ [_ [Local [_ [_ [_ [xs [Log _]]]]]]]]].
  pose proof (StepLifetimes _ _ _ _ _ _ Local) as View. split;[exact View|].
  exists xs;split;[exact Log|]. destruct View as [Messages Io]. split.
  - intros m M. apply (borrowed_interval _ _ _ _ Log). rewrite Forall_forall in Messages;apply Messages;exact M.
  - exact (borrowed_interval _ _ _ _ Log Io).
Qed.

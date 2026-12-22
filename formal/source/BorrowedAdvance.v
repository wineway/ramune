Require Export Borrowed.
Local Opaque ids Quorum.

Lemma delta_borrow c xs d i old :
  log_delta c xs d -> borrowed c i old -> borrowed d i old.
Proof.
  intros L [Empty|[Start [End [Size Bytes]]]];[left;exact Empty|].
  right. rewrite (delta_start _ _ _ L),(delta_opt _ _ _ L),(delta_last _ _ _ L).
  split;[exact Start|]. split;[lia|]. split;[exact Size|].
  intros j J. rewrite (proj1 (delta_before _ _ _ L (i+j) ltac:(lia))). apply Bytes;exact J.
Qed.

Lemma delta_messages c xs d ms :
  log_delta c xs d -> Forall (message_view c) ms -> Forall (message_view d) ms.
Proof.
  intros L. rewrite !Forall_forall. intros H m M. eapply delta_borrow;[exact L|apply H;exact M].
Qed.

Lemma config_borrow c joint :
  retained c -> change_blocked c = false ->
  let d := changing_to c joint in let e := config_entry c joint in
  log_delta c [e] d /\ journal_view d (config_write c joint).
Proof.
  intros R Space d e.
  unfold change_blocked in Space. rewrite orb_false_iff,negb_false_iff in Space.
  pose proof (proj2 (config_delta c joint R (space_fits _ _ _ (proj2 Space)))) as D.
  assert (Delta : log_delta c [e] d).
  { destruct D as [V L O A H Old New]. constructor;[|exact L|exact O|exact A|exact H|exact Old|exact New].
    now apply (same_storage (splice c joint)). }
  split;[exact Delta|]. change (borrowed d (S (c_last c)) [e]). right.
  rewrite (delta_start _ _ _ Delta),(delta_last _ _ _ Delta),(delta_opt _ _ _ Delta).
  pose proof (live_range _ R) as Bound.
  pose proof (ring_dimensions _ (valid_ring _ R)) as Room. rewrite (mirror_agrees _ R) in Room.
  cbn [length]. split;[lia|]. split;[lia|]. split;[lia|].
  intros [|j] J;[|cbn [length] in J;lia].
  pose proof (proj1 (delta_after _ _ _ Delta 0 e eq_refl)) as Eq.
  replace (S (c_last c) + 0) with (c_last c + 1 + 0) by lia;rewrite Eq;reflexivity.
Qed.

Theorem PublicationLifetimes c o d q :
  leader_state c -> publication c o d q -> buffers c o -> buffers d q.
Proof.
  intros L Pub Old.
  destruct (publication_effect _ _ _ _ Pub) as [[-> ->]|[[-> ->]|New]];try exact Old.
  destruct New as [a [joint [Decision [_ [_ [Allowed [_ [-> [-> _]]]]]]]]].
  destruct (change_permitted _ _ _ L Decision) as [Leader [Form _]].
  destruct (config_borrow _ joint (primary_log _ Leader) Allowed) as [D Io].
  split;[|exact Io]. eapply delta_messages;[exact D|].
  destruct Form as [->| ->];exact (proj1 Old).
Qed.

Lemma schedule_buffers c o d q :
  scheduled c o d q -> buffers c o -> buffers d q.
Proof. intros H B;destruct H;exact B. Qed.

Lemma commit_buffers choose c a growth o :
  elects_commit choose c a growth -> buffers c o -> buffers a o.
Proof.
  intros [E _] B. unfold commit_motion in E. injection E as -> _.
  unfold at_commit. destruct (decides _ _);exact B.
Qed.

Theorem MovementLifetimes choose c o d q :
  movement choose c o d q -> buffers c o -> buffers d q.
Proof.
  intros H B. destruct H as [Gate|Drain Different|Drain Same|d q Gate Role App|
      d q Gate Role App|a growth d q Gate Role Commit Removed App|
      a growth z r d q Gate Role Commit Stay Next App]; try exact B.
  - split;[exact (proj1 B)|left;reflexivity].
  - apply (schedule_buffers _ _ _ _ App);exact B.
  - apply (schedule_buffers _ _ _ _ App);exact B.
  - apply (schedule_buffers _ _ _ _ App);exact (commit_buffers _ _ _ _ _ Commit B).
  - apply (schedule_buffers _ _ _ _ App). pose proof (commit_buffers _ _ _ _ _ Commit B) as Before.
    destruct Next as [w [p [u [v [Wire [Ready [Pub [-> [-> _]]]]]]]]].
    pose proof (transmitted_buffers _ _ _ _ _ _ Wire Before) as Sent.
    pose proof (PublicationLifetimes _ _ _ _ Ready Pub Sent) as Out.
    unfold after_read,answer_read;destruct (read_pass u);exact Out.
Qed.

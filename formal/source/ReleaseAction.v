Require Export Election.

Definition release_action c o d q :=
  let w := active_write c in let out := unblocked c o in
  match io_type w with
  | 0 => if c_state c =? phase_candidate then counted (reopen c) (opt_self (c_opt c)) out d q
         else (d,q) = (reopen c,out)
  | 1 | 2 => (d,q) = append_release c o
  | 4 => exists s, io_checkpoint w = Some s /\
           (d,q) = (installed_snapshot c s (io_retain_suffix w),set_out_restore out (Some s))
  | 3 => exists s, io_checkpoint w = Some s /\
           (d,q) = (set_c_base (reopen c) (Some s),out)
  | _ => False
  end.

Ltac simple_return S Live :=
  let K := fresh "K" in pose proof (state_cursors _ S) as K;
  match type of S with operable ?c =>
    apply (frame_plain c _ S Live);
    [apply (same_storage c); try reflexivity;exact (state_log _ S)|
     keep_cursors K|first [apply le_n|exact (proj2 (state_durable _ S))]|reflexivity|reflexivity|
     left;reflexivity|
     reflexivity|exact (state_policy _ S)|exact (state_target _ S)|
     exact (state_pending _ S)|reflexivity|apply le_n]
  end.

Lemma durable_vote c o :
  operable c -> stopped c = false -> fresh_io o ->
  closed_gate c -> pending_or_empty (c_barrier c) -> io_type (active_write c) = operation_hard ->
  req_core_release_barrier c o /\
  let '(d,q) := src_core_release_barrier c o in release_action c o d q /\ proceed d.
Proof.
  intros S Live Free Closed Reply Kind.
  assert (Blank : fresh_io (unblocked c o)).
  { unfold unblocked,release_out. destruct (truth _);exact Free. }
  pose proof (HardRelease c o Closed Reply Kind
    (fun R => proj1 (CountAndRun _ (opt_self (c_opt c)) _
      (election_room c (reopen c) S R (or_intror eq_refl) eq_refl) Blank))) as [Safe E].
  split;[exact Safe|]. rewrite E. unfold ballot_release,release_action. cbn zeta.
  rewrite Kind. destruct (Nat.eqb_spec (c_state c) phase_candidate) as [Candidate|Other].
  - exact (proj2 (CountAndRun _ _ _ (election_room c (reopen c) S Candidate
      (or_intror eq_refl) eq_refl) Blank)).
  - split;[reflexivity|]. simple_return S Live.
Qed.

Lemma durable_tail c o :
  operable c -> stopped c = false ->
  closed_gate c -> pending_or_empty (c_barrier c) ->
  (io_type (active_write c) = operation_append \/ io_type (active_write c) = operation_replace) ->
  0 < c_last c ->
  req_core_release_barrier c o /\
  let '(d,q) := src_core_release_barrier c o in release_action c o d q /\ proceed d.
Proof.
  intros S Live Closed Reply Kind Positive.
  destruct (AppendRelease c o Closed Reply Kind (state_log _ S) Positive) as [Def E].
  split;[exact Def|]. rewrite E. unfold release_action. cbn zeta.
  assert (Post : let '(d,q) := append_release c o in (d,q) = append_release c o /\ proceed d).
  { unfold append_release.
    destruct (c_state c =? phase_leader);[|destruct (eligible_ack _ _)];
      split;try reflexivity;simple_return S Live. }
  destruct Kind as [-> | ->];exact Post.
Qed.
Lemma durable_publish c o s :
  operable c -> stopped c = false ->
  closed_gate c -> pending_or_empty (c_barrier c) -> io_type (active_write c) = operation_publish ->
  io_checkpoint (active_write c) = Some s -> checked_image c s = false ->
  req_core_release_barrier c o /\
  let '(d,q) := src_core_release_barrier c o in release_action c o d q /\ proceed d.
Proof.
  intros S Live Closed Reply Kind Image Check.
  destruct (CheckpointRelease c s o (state_log _ S) (state_cache _ S) Check (proj2 (state_durable _ S))
    Closed Reply Kind Image) as [Safe Post].
  split;[exact Safe|]. destruct (src_core_release_barrier c o) as [d q].
  destruct Post as [-> [-> [Log _]]]. split.
  - unfold release_action. cbn zeta. rewrite Kind. exists s;auto.
  - destruct (state_cursors _ S) as [_ B L Busy].
    pose proof (proj1 (proj2 (proj1 (PublishBounds _ _) Check))) as Bound.
    apply (frame_plain c _ S Live);[exact Log|constructor;[exact Bound|exact B|exact L|exact Busy]|
      exact (proj2 (state_durable _ S))|reflexivity|reflexivity|left;reflexivity|
      reflexivity|
      exact (state_policy _ S)|exact (state_target _ S)|exact (state_pending _ S)|reflexivity|apply le_n].
Qed.

Lemma durable_install c o s :
  operable c -> closed_gate c -> pending_or_empty (c_barrier c) ->
  io_type (active_write c) = operation_install -> io_checkpoint (active_write c) = Some s ->
  restorable c s (io_retain_suffix (active_write c)) -> c_state c = phase_follower ->
  req_core_release_barrier c o /\
  let '(d,q) := src_core_release_barrier c o in release_action c o d q /\ proceed d.
Proof.
  intros S Closed Reply Kind Image Restore Role.
  destruct (InstallRelease c s o _ Closed Reply Kind Image eq_refl Restore)
    as [Safe [E [R [_ [Open [K [Dur _]]]]]]].
  split;[exact Safe|]. rewrite E. split.
  - unfold release_action. cbn zeta. rewrite Kind. exists s;auto.
  - intro. destruct (io_retain_suffix (active_write c)); (apply is_following;[exact Open|left;exact Role|
      constructor;[exact R|exact K|exact (budget_ok _ (state_options _ S))]|now rewrite Dur]).
Qed.

Theorem ReleaseAndRun c o :
  operable c -> stopped c = false -> fresh_io o -> closed_gate c ->
  req_core_release_barrier c o /\
  let '(d,q) := src_core_release_barrier c o in release_action c o d q /\ proceed d.
Proof.
  intros S Live Free Closed.
  destruct (state_submitted _ S Closed) as [Reply [Hard|Kind Positive|s Kind Base R F|s Kind Base Ok]].
  - now apply durable_vote.
  - now apply durable_tail.
  - now apply (durable_install _ _ s).
  - now apply (durable_publish _ _ s).
Qed.

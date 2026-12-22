Require Export CoreState.
Require Import Cpp Masks.
Local Opaque ids cpp_bit take_ids.

Definition startable c e :=
  operable c /\ stopped c = false /\ excluded c e = false /\ input_range c e.
Definition proceed c := stopped c = false -> driveable c.
Definition handled c e (action : core_t -> effects_t -> nat -> Prop) :=
  handle_ok c e empty_effects /\
  let '(d,q,s) := handle c e empty_effects in action d q s /\ proceed d.

Lemma may_start c e : startable c e -> crosses e = false -> open_gate c.
Proof.
  intros [_ [_ [Pass _]]] E. unfold excluded,src_write_barrier_blocked in Pass.
  rewrite E, negb_false_iff,Nat.eqb_eq in Pass. exact Pass.
Qed.

Lemma stay c e : startable c e -> proceed c.
Proof. intros [S _]. exact (drive_unchanged _ S). Qed.

(* These fields are all that the subsequent advance can inspect. *)
Record ready_frame c d : Prop := {
  frame_log : retained d;
  frame_cursor : cursors d;
  frame_durable : c_durable d <= c_last d;
  frame_options : c_opt d = c_opt c;
  frame_role : c_state d = c_state c;
  frame_gate : known_gate d;
  frame_config : c_config d = c_config c;
  frame_target : target_ok d;
  frame_change : word (chg_target (c_change d));
  frame_read : word (pending_replies (c_read d));
  frame_rep : rep_ok (c_replication d);
  frame_order : c_state c = phase_leader -> pipeline d
}.

Lemma prepared c d : operable c -> stopped c = false -> ready_frame c d -> proceed d.
Proof.
  intros S Live [R K D Opt Role Gate Config T W H V P] _.
  assert (O : options_ok (c_opt d)) by (rewrite Opt;exact (state_options _ S)).
  apply drive_state;[exact Gate|rewrite Role;now apply state_active| |exact D|].
  - constructor;[exact R|exact K|exact (budget_ok _ O)].
  - intro L. constructor;try assumption.
    + apply P;congruence.
    + rewrite Config. exact (state_quorum _ S).
Qed.

Ltac keep_cursors K :=
  let A := fresh "base" in let B := fresh "applied" in
  let C := fresh "tip" in let D := fresh "outstanding" in
  destruct K as [A B C D]; constructor;[exact A|exact B|exact C|exact D].

Lemma frame_plain c d :
  operable c -> stopped c = false ->
  retained d -> cursors d -> c_durable d <= c_last d ->
  c_opt d = c_opt c -> c_state d = c_state c -> known_gate d ->
  c_config d = c_config c ->
  target_ok d -> word (chg_target (c_change d)) -> word (pending_replies (c_read d)) ->
  c_replication d = c_replication c -> c_last c <= c_last d -> proceed d.
Proof.
  intros S Live R K D Opt Role Gate Config T W H Rep L.
  apply (prepared _ _ S Live). constructor;try assumption.
  - rewrite Rep. exact (state_window _ S).
  - intro Lead. apply (pipeline_next c d (state_pipeline _ S Lead) Rep L).
Qed.

Definition delivery_done c k := set_c_dispatched (set_c_applied c k) 0.
Definition execution_action c k d q s :=
  q = empty_effects /\
  if application_done c k then
    s = status_ok /\ d = delivery_done c k /\
    c_applied c < k <= c_commit c /\ k = c_dispatched c
  else s = status_invalid /\ d = c.

Theorem HandleExecution c k :
  startable c (OnExecuted (mk_executed k)) ->
  handled c (OnExecuted (mk_executed k)) (execution_action c k).
Proof.
  intro Start. pose proof (stay _ _ Start) as Still.
  destruct Start as [S [Live _]].
  destruct (ExecutionSource c empty_effects k (state_cursors _ S)) as [Safe Post].
  split;[exact Safe|]. cbn [handle]. unfold execution_action.
  destruct (application_done c k).
  - destruct Post as [E [K Bounds]]. rewrite E. split;[auto|].
    apply (frame_plain c _ S Live);[apply (same_storage c);try reflexivity;exact (state_log _ S)|
      exact K|exact (proj2 (state_durable _ S))|reflexivity|reflexivity|exact (state_gate _ S)|
      reflexivity|
      exact (state_policy _ S)|exact (state_target _ S)|exact (state_pending _ S)|reflexivity|apply le_n].
  - rewrite Post. auto.
Qed.
Definition assign_read c n r := set_c_read (set_c_serial c n) r.
Lemma next_read c n r :
  operable c -> stopped c = false ->
  word (pending_replies r) -> proceed (assign_read c n r).
Proof.
  intros S Live W. pose proof (state_cursors _ S) as K.
  apply (frame_plain c _ S Live);[apply (same_storage c);try reflexivity;exact (state_log _ S)|
    keep_cursors K|exact (proj2 (state_durable _ S))|reflexivity|reflexivity|exact (state_gate _ S)|
    reflexivity|exact (state_policy _ S)|exact (state_target _ S)|exact W|reflexivity|apply le_n].
Qed.
Lemma same_serial c : set_c_serial c (c_serial c) = c.
Proof. destruct c;reflexivity. Qed.
Lemma updated_read c r :
  operable c -> stopped c = false ->
  word (pending_replies r) -> proceed (set_c_read c r).
Proof.
  intros S Live W.
  pose proof (next_read c (c_serial c) r S Live W) as H.
  unfold assign_read in H. now rewrite same_serial in H.
Qed.

Definition canceled c ev d q s :=
  d = (if abort_round ev =? pending_round (c_read c) then set_c_read c empty_pending_read else c) /\
  q = empty_effects /\ s = status_ok.

Theorem HandleCancel c ev : startable c (OnAbortRead ev) -> handled c (OnAbortRead ev) (canceled c ev).
Proof.
  intro Start. pose proof (stay _ _ Start) as Still. destruct Start as [S [Live _]].
  destruct (CancelReadSource c ev empty_effects) as [Def Post].
  split;[exact Def|]. cbn [handle]. rewrite Post. split;[unfold canceled;auto|].
  destruct (Nat.eqb _ _);[apply updated_read;try assumption;reflexivity|exact Still].
Qed.

Definition opening c d q s := (d,q,s) = begin_result c empty_effects.
Theorem HandleRead c : startable c OnReadRequest -> handled c OnReadRequest (opening c).
Proof.
  intro Start. pose proof (stay _ _ Start) as Still. destruct Start as [S [Live _]].
  destruct (StartReadSource c empty_effects (state_log _ S) (state_quorum _ S)) as [Def Post].
  split;[exact Def|]. cbn [handle]. rewrite Post. unfold opening,begin_result.
  destruct (negb _);[auto|]. destruct (blocked_read c);[auto|].
  split;[reflexivity|]. apply next_read;[exact S|exact Live|].
  apply bit_word.
Qed.

Definition checkpointed c ev d q s := (d,q,s) = checkpoint_result c (checkpoint_value ev) empty_effects.
Theorem HandleCheckpoint c ev :
  startable c (OnCheckpoint ev) -> handled c (OnCheckpoint ev) (checkpointed c ev).
Proof.
  intro Start. pose proof (stay _ _ Start) as Still. destruct Start as [S [Live _]].
  destruct (CheckpointSource c ev empty_effects (state_log _ S) (state_cache _ S)
    (proj2 (state_durable _ S))) as [Def Post].
  split;[exact Def|]. cbn [handle]. rewrite Post. unfold checkpointed,checkpoint_result.
  destruct (checkpoint_value ev) as [v|];[|auto].
  destruct (checked_image c v);[auto|]. destruct (src_core_writing c);[auto|].
  split;[reflexivity|intro;apply is_waiting;reflexivity].
Qed.

Definition pumped (c : core_t) d q s := d = c /\ q = empty_effects /\ s = status_ok.
Theorem HandlePump c : startable c OnPump -> handled c OnPump (pumped c).
Proof. intro H. split;[exact I|split;[repeat split|apply (stay _ _ H)]]. Qed.

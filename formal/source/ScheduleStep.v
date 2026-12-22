Require Export HandlerProof.
Local Opaque ids Quorum.

Definition quiescent c := open_gate c -> c_resend c = false.
Definition no_span c d q := out_apply q = empty_application /\ c_dispatched d = c_dispatched c.
Definition new_span c d q ys :=
  let lo := c_applied d in let hi := c_dispatched d in
  c_dispatched c = 0 /\ lo < hi <= c_commit d /\
  hi - lo <= opt_apply_budget (c_opt d) /\ can_reborrow d /\
  out_apply q = mk_application (lo + 1) (interval ys lo hi).

Record advance_frame c o d q : Prop := {
  advanced_options : c_opt d = c_opt c;
  advanced_applied : c_applied d = c_applied c;
  advanced_base : c_base d = c_base c;
  advanced_commit : c_commit c <= c_commit d;
  advanced_restore : out_restore q = out_restore o
}.
Record prior_schedule c o d q : Prop := {
  ready_frame_of : advance_frame c o d q;
  ready_cursor : c_dispatched d = c_dispatched c;
  ready_span : out_apply q = out_apply o
}.
Lemma prior_identity c o : prior_schedule c o c o.
Proof. repeat split;reflexivity. Qed.
Lemma prior_add c o b r d q :
  prior_schedule c o b r -> prior_schedule b r d q -> prior_schedule c o d q.
Proof.
  intros [[A B C D E] F G] [[H I J K L] M N];constructor;[constructor;try congruence;lia|congruence|congruence].
Qed.
Definition decision_step (s z : world) :=
  decisions z = decisions s \/ exists d, decisions z = d::decisions s.

Record scheduled_state s pool goals v d q ys : Prop := {
  scheduled_effects : effects_state s pool goals v d q ys;
  scheduled_read : reported_read s d q;
  scheduled_ready : quiescent d
}.

Definition moved s pool goals v c o d q vote :=
  exists z ys, coherent z /\ changes_at (here c) s z /\ movement_record s z vote /\
    scheduled_state z pool goals v d q ys /\
    advance_frame c o d q /\ (no_span c d q \/ new_span c d q ys).

Lemma scheduled_identity s pool goals v c o xs :
  coherent s -> effects_state s pool goals v c o xs ->
  out_apply o = empty_application -> out_readable o = empty_read_barrier -> quiescent c ->
  moved s pool goals v c o c o None.
Proof.
  intros C R Empty Read Gate. exists s,xs. split;[exact C|].
  split;[apply change_self|]. split;[apply stationary_records|]. split;[constructor;try assumption;now left|].
  split;[constructor;reflexivity|left;now split].
Qed.

Lemma dispatch_replica s pool goals c xs v k :
  replica s pool goals c xs v -> open_gate c -> c_applied c < k <= c_commit c ->
  replica s pool goals (set_c_dispatched c k) xs v.
Proof.
  intros R O Bound. assert (F : local_frame c (set_c_dispatched c k)).
  { constructor;try reflexivity;[auto|intros G;exfalso;exact (no_barrier _ (or_introl O) G)]. }
  apply (frame_replica _ _ _ _ _ _ _ _ _ R F).
  - destruct (replica_positions _ _ _ _ _ _ R) as [D [B C L _] K Learn Ack].
    constructor;[exact D|constructor;[exact B|exact C|exact L|now right]|exact K|exact Learn|exact Ack].
  - apply (same_authority _ _ _ _ _ _ _ (replica_office _ _ _ _ _ _ R) (incl_refl _) F);
      try reflexivity;now left.
Qed.
Theorem ScheduleReplica s z pool goals v c o a r xs d q vote :
  coherent z -> changes_at (here c) s z -> movement_record s z vote ->
  out_apply o = empty_application -> prior_schedule c o a r ->
  scheduled_state z pool goals v a r xs -> scheduled a r d q ->
  moved s pool goals v c o d q vote.
Proof.
  intros C By Decisions Empty [Frame Cursor Span] State Step.
  exists z,xs;split;[exact C|]. split;[exact By|]. split;[exact Decisions|].
  destruct Step as [Blocked|Free es [Count [End Range]] Room].
  - split;[exact State|]. split;[exact Frame|left;unfold no_span;now rewrite Span,Empty,Cursor].
  - unfold blocked_apply in Free;rewrite !orb_false_iff,truth_false in Free.
    destruct Free as [[Idle _] Gate].
    destruct State as [[Old Sent] Read Clear].
    pose proof (site_log _ _ _ (replica_log _ _ _ _ _ _ Old)) as Log.
    pose proof (site_application _ _ _ (replica_positions _ _ _ _ _ _ Old)) as A.
    assert (Bound : c_applied a < c_applied a + length es <= c_commit a) by lia.
    assert (Exact : es = interval xs (c_applied a) (c_applied a + length es)).
    { rewrite <-(segment_exact _ _ _ _ Log (cursor_base _ A)
        (conj (Nat.le_add_r _ _) (Nat.le_trans _ _ _ End (cursor_tip _ A)))).
      unfold segment;rewrite Nat.add_sub_swap by lia. rewrite Nat.sub_diag,Nat.add_0_l;exact Range. }
    split.
    + constructor.
      * split;[exact (dispatch_replica _ _ _ _ _ _ _ Old (block_open _ Gate) Bound)|exact Sent].
      * exact (read_report _ _ _ _ _ Read eq_refl eq_refl eq_refl).
      * exact Clear.
    + split;[destruct Frame;constructor;assumption|right].
      unfold new_span. cbn [c_applied c_dispatched c_commit c_opt set_c_dispatched out_apply set_out_apply].
      split;[congruence|]. split;[exact Bound|]. split;[lia|].
      split;[change (c_applied a + length es - c_applied a <= contiguous_room a);lia|].
      now rewrite <-Exact.
Qed.

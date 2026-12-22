Require Export IncomingLog.
Local Opaque ids Quorum.

Definition log_gate c :=
  open_gate c \/ (closed_gate c /\
   (io_type (active_write c) = operation_append \/ io_type (active_write c) = operation_replace) /\
   c_durable c < c_last c /\ gate_reply (c_barrier c) = empty_message).

Lemma learned_slot c m i :
  retained c -> src_core_start c <= c_durable c -> batch_end m <= c_last c ->
  c_durable c < i <= c_last c ->
  let d := after_learn c m in
  slot_tied c d i /\
  (metadata d i = metadata c i \/
    (batch_end m = i /\ metadata d i = with_ack (metadata c i) m)).
Proof.
  intros R A End I d.
  assert (E : metadata d i = metadata c i \/
     (batch_end m = i /\ metadata d i = with_ack (metadata c i) m)).
  { destruct ((c_durable c <? batch_end m) && truth (msg_seq m)) eqn:Change.
    - apply andb_true_iff in Change as [Bound Tag]. apply Nat.ltb_lt in Bound.
      destruct (DeferredAck _ _ R A (conj Bound End) Tag) as [New Old].
      destruct (Nat.eq_dec i (batch_end m)) as [->|Other].
      + right;split;[reflexivity|exact New].
      + left;apply Old;auto;lia.
    - left;unfold d,after_learn;rewrite Change;reflexivity. }
  split;[|exact E]. destruct E as [E|[_ E]].
  - exact (tie_equal _ _ _ E).
  - unfold slot_tied;rewrite E;repeat split.
Qed.

Lemma learned_control c m :
  let d := after_learn c m in
  c_state d = c_state c /\ c_leader d = c_leader c /\
  c_change d = c_change c /\ c_read d = c_read c /\ c_replication d = c_replication c /\
  c_resend d = c_resend c /\ c_votes d = c_votes c /\ c_applied d = c_applied c /\
  c_dispatched d = c_dispatched c /\ forall i, contents d i = contents c i.
Proof. unfold after_learn;destruct (andb _ _);repeat split. Qed.

Lemma learned_log s b c m xs :
  local_log s c xs -> matches_request b m c -> local_log s (after_learn c m) xs.
Proof.
  intros [O G D H B Source] M.
  pose proof (proj1 (Learned _ _ _ M)) as Match.
  unfold after_learn in *. destruct (andb _ _);
    constructor;try assumption;
    constructor;[exact (matched_log _ _ _ Match)|exact (matched_cache _ _ _ Match)|
      exact (display_length _ _ D)|exact (display_base _ _ D)|exact (display_contents _ _ D)|
      exact (matched_log _ _ _ Match)|exact (matched_cache _ _ _ Match)|
      exact (display_length _ _ D)|exact (display_base _ _ D)|exact (display_contents _ _ D)].
Qed.

Lemma learned_positions s b c m xs :
  local_log s c xs -> positions s c xs -> matches_request b m c ->
  anchored_at s (source_key m) xs (batch_end m) ->
  covered s xs (Nat.min (msg_commit m) (batch_end m)) ->
  positions s (after_learn c m) xs.
Proof.
  intros L [D A Commit Old Pending] M Evidence High.
  destruct (Learned _ _ _ M) as [Match [Last [Durable [Now _]]]].
  pose proof (matched_finish _ _ _ M) as End.
  pose proof (local_retained _ _ _ L) as R.
  assert (Hold : pending_acks s (after_learn c m) xs).
  { intros i I. rewrite Last,Durable in I.
    destruct (proj2 (learned_slot c m i R (proj1 D) End I)) as [Eq|[<- Eq]].
    - rewrite Eq;exact (Pending _ I).
    - rewrite Eq;intros _;exact Evidence. }
  constructor.
  - rewrite Last,Durable. unfold after_learn;destruct (andb _ _);exact D.
  - unfold after_learn;destruct (andb _ _);apply (monotone_cursors _ _ A);
      try reflexivity;exact (cursor_tip _ A).
  - unfold after_learn;destruct (andb _ _);exact Commit.
  - rewrite Now. now apply covered_max.
  - exact Hold.
Qed.

Theorem LearnReplica s pool goals b c xs v m :
  replica s pool goals c xs v -> c_state c = phase_follower ->
  matches_request b m c -> log_gate c ->
  anchored_at s (source_key m) xs (batch_end m) ->
  covered s xs (Nat.min (msg_commit m) (batch_end m)) ->
  replica s pool goals (after_learn c m) xs v.
Proof.
  intros [L P J E H A] Role M Gate Signed Bound.
  destruct (Learned _ _ _ M) as [Match [Last [Durable [Now [Serial Barrier]]]]].
  destruct (learned_control c m) as [State [Leader [Change [Read [Window [Resend [Votes _]]]]]]].
  assert (Opt : c_opt (after_learn c m) = c_opt c)
    by (rewrite (matched_opt _ _ _ Match),(matched_opt _ _ _ M);auto).
  constructor.
  - exact (learned_log _ _ _ _ _ L M).
  - exact (learned_positions _ _ _ _ _ L P M Signed Bound).
  - apply (JournalLocal _ c);[|exact J]. constructor;try assumption.
    + rewrite (matched_base _ _ _ Match),(matched_base _ _ _ M);auto.
    + intros i I. exact (proj1 (learned_slot _ _ _ (local_retained _ _ _ L)
        (proj1 (site_durable _ _ _ P)) (matched_finish _ _ _ M) I)).
    + rewrite Serial;auto.
    + rewrite (matched_hard _ _ _ Match),(matched_hard _ _ _ M);auto.
    + auto.
  - destruct Gate as [Open|[Closed [Kind [Pos Blank]]]].
    + apply clear_gate;[unfold open_gate;now rewrite Barrier|rewrite Barrier;exact (escrow_blank _ _ _ E Open)].
    + apply batch_gate;[unfold closed_gate;now rewrite Barrier|unfold active_write;now rewrite Barrier|
        now rewrite Durable,Last|now rewrite Barrier].
  - unfold here;rewrite Opt;exact H.
  - apply (follow_authority _ _ _ _ _ _ _ A Role);auto.
Qed.

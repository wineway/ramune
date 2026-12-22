Require Export Provenance.
Local Opaque ids Quorum.

Definition goals_after goals c e status :=
  match e with
  | OnReconfigure change =>
      if status =? status_ok then
        catching (term c) (change_voters change) (c_last c) :: goals
      else goals
  | _ => goals
  end.
Definition completed_at e status :=
  match e with
  | OnExecuted k => if status =? status_ok then executed_through k else 0
  | _ => 0
  end.
Definition same_application c d :=
  c_opt d = c_opt c /\ c_applied d = c_applied c /\ c_dispatched d = c_dispatched c.

(* Exactly one of completing a borrowed span, restoring a snapshot, or
   retaining the current application cursors can occur before advance. *)
Definition application_update c d completed o :=
  match out_restore o with
  | None =>
      if truth completed then c_dispatched c = completed /\ c_applied d = completed /\
        c_applied c < completed /\ c_dispatched d = 0
      else c_applied d = c_applied c /\ c_dispatched d = c_dispatched c
  | Some snap =>
      completed = 0 /\ c_dispatched c = 0 /\ c_dispatched d = 0 /\
      c_base d = Some snap /\ c_applied d = snap_index snap /\ c_commit d = snap_index snap
  end.
Record before_advance c d completed o : Prop := {
  pre_options : c_opt d = c_opt c;
  pre_apply : out_apply o = empty_application;
  pre_read : out_readable o = empty_read_barrier;
  pre_application : application_update c d completed o
}.

(* The channel passed to this predicate has already recorded any delivered
   callback. Only the final I/O field is submitted to the actual device. *)
Definition effects_state s pool goals v d q ys :=
  replica s (stream pool q) goals d ys (emit_io v q) /\ authentic s (out_sends q).
Definition handler_with s pool goals c v completed d q query input :=
  before_advance c d completed q /\
  exists z ys, coherent z /\ changes_at (here c) s z /\
    (decisions z = decisions s /\ mark_change s z query /\ records_data s z input) /\
    effects_state z pool goals v d q ys.
Definition handler_post s pool goals c v completed d q :=
  handler_with s pool goals c v completed d q None None.
Definition success_event s pool goals c v e d q status :=
  handler_with s pool (goals_after goals c e status) c (receive_completion c v e)
    (completed_at e status) d q (source_query c e status) (source_offer c e status).

Lemma unchanged_application c d q :
  same_application c d -> out_apply q = empty_application -> out_readable q = empty_read_barrier ->
  out_restore q = None -> before_advance c d 0 q.
Proof.
  intros [Opt App] A Read Restore. constructor;try assumption.
  unfold application_update;rewrite Restore;exact App.
Qed.
Lemma handler_change s z pool goals c v k d q ys query :
  before_advance c d k q -> coherent z -> changes_at (here c) s z ->
  decisions z = decisions s -> mark_change s z query -> no_new_data s z ->
  replica z (stream pool q) goals d ys (emit_io v q) -> authentic z (out_sends q) ->
  handler_with s pool goals c v k d q query None.
Proof.
  intros App C By E M Stable R A. split;[exact App|].
  exists z,ys;split;[exact C|]. split;[exact By|]. split;[split;[exact E|split;[exact M|now apply no_offers]]|now split].
Qed.
Lemma handler_same s pool goals c v k d q ys :
  before_advance c d k q -> coherent s ->
  replica s (stream pool q) goals d ys (emit_io v q) -> authentic s (out_sends q) ->
  handler_post s pool goals c v k d q.
Proof. intros App C R A. exact (handler_change _ _ _ _ _ _ _ _ _ _ None App C (change_self _ _) eq_refl eq_refl (no_data_change _) R A). Qed.
Lemma plain_handler s pool goals c v d q ys :
  same_application c d -> out_apply q = empty_application -> out_readable q = empty_read_barrier ->
  out_restore q = None -> coherent s ->
  replica s (stream pool q) goals d ys (emit_io v q) -> authentic s (out_sends q) ->
  handler_post s pool goals c v 0 d q.
Proof. intros X A R B C P S. exact (handler_same _ _ _ _ _ _ _ _ _ (unchanged_application _ _ _ X A R B) C P S). Qed.
Lemma keep_handler s pool goals c v xs q :
  coherent s -> replica s pool goals c xs v -> fresh_io q -> authentic s (out_sends q) ->
  out_apply q = empty_application -> out_readable q = empty_read_barrier -> out_restore q = None ->
  handler_post s pool goals c v 0 c q.
Proof.
  intros C R IO Sent Apply Read Restore.
  apply (plain_handler _ _ _ _ _ _ _ xs);try assumption;[repeat split|].
  unfold emit_io. unfold fresh_io in IO. rewrite IO.
  exact (extra_packets _ _ _ _ _ _ _ R (stream_contains _ _)).
Qed.
Lemma no_action s pool goals c v xs :
  coherent s -> replica s pool goals c xs v -> handler_post s pool goals c v 0 c empty_effects.
Proof.
  intros C R. apply (keep_handler _ _ _ _ _ _ _ C R);try reflexivity;constructor.
Qed.
Lemma handler_shift s pool goals c b v k d q :
  same_application c b -> handler_post s pool goals b v k d q ->
  handler_post s pool goals c v k d q.
Proof.
  intros [Opt [App Busy]] [[O A R F] Post]. split.
  - constructor;try assumption;[now rewrite O|].
    unfold application_update in *. destruct (out_restore q);
      [now rewrite <- Busy|now rewrite <-App,<-Busy].
  - unfold here in *;now rewrite <-Opt.
Qed.

Lemma emit_idle v q : fresh_io q -> emit_io v q = v.
Proof. unfold fresh_io,emit_io. intro E;now rewrite E. Qed.
Lemma emit_active v q : tkt_serial (io_id (out_io q)) <> 0 ->
  emit_io v q = enqueue v (out_io q).
Proof. intro Live. unfold emit_io;now rewrite (proj2 (truth_spec _) Live). Qed.
Lemma emit_given v q w : out_io q = w -> tkt_serial (io_id w) <> 0 ->
  emit_io v q = enqueue v w.
Proof. intros E Nonzero. unfold emit_io;now rewrite E,(proj2 (truth_spec _) Nonzero). Qed.

Theorem CompleteReplica s pool goals c xs v k d q status :
  coherent s -> replica s pool goals c xs v ->
  execution_action c (executed_through k) d q status ->
  success_event s pool goals c v (OnExecuted k) d q status.
Proof.
  intros C R [-> E]. unfold success_event. cbn [receive_completion goals_after completed_at].
  destruct (application_done c (executed_through k)) eqn:Done.
  2: { destruct E as [-> ->]. exact (no_action _ _ _ _ _ _ C R). }
  destruct E as [-> [-> [[Low High] Through]]]. rewrite Nat.eqb_refl.
  apply (handler_same s pool goals c v _ _ _ xs);[|exact C| |constructor].
  - constructor;try reflexivity. unfold application_update. cbn [empty_effects out_restore].
    rewrite (proj2 (truth_spec (executed_through k)) ltac:(lia)). split;[now symmetry|].
    split;[reflexivity|]. split;[exact Low|reflexivity].
  - change (replica s pool goals (delivery_done c (executed_through k)) xs v).
    apply (copy_replica _ _ _ _ _ _ _ _ R (incl_refl pool));try reflexivity.
    + constructor;try reflexivity;[auto|exact (Nat.lt_le_incl _ _ Low)].
    + now left.
    + destruct (replica_positions _ _ _ _ _ _ R) as [D A Com Learn Ack].
      constructor;[exact D| |exact Com|exact Learn|exact Ack].
      constructor;[apply (Nat.le_trans _ _ _ (cursor_base _ A));exact (Nat.lt_le_incl _ _ Low)|
        exact High|exact (cursor_tip _ A)|now left].
Qed.

Theorem CancelReplica s pool goals c xs v r d q status :
  coherent s -> replica s pool goals c xs v -> canceled c r d q status ->
  handler_post s pool goals c v 0 d q.
Proof.
  intros C R [-> [-> S]]. destruct (Nat.eqb _ _);[|exact (no_action _ _ _ _ _ _ C R)].
  apply (plain_handler _ _ _ _ _ _ _ xs);try reflexivity;[repeat split|exact C| |constructor].
  change (replica s pool goals (set_c_read c empty_pending_read) xs v).
  apply (same_replica _ _ _ _ _ _ _ _ _ R);try reflexivity;[constructor;auto|now left|].
  apply (same_authority _ _ _ _ _ _ _ (replica_office _ _ _ _ _ _ R) (incl_refl pool));
    try reflexivity;[constructor;auto|now right].
Qed.

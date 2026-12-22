Require Export Issue.

(* Application.Apply observes an index no higher than the known committed
   prefix. It need not reach that prefix. There is one outstanding range. *)
Record cursors c : Prop := {
  cursor_base : src_core_start c <= c_applied c;
  cursor_commit : c_applied c <= c_commit c;
  cursor_tip : c_commit c <= c_last c;
  cursor_busy : c_dispatched c = 0 \/ c_applied c < c_dispatched c <= c_commit c
}.

Definition budget c := Nat.min (opt_apply_budget (c_opt c)) (c_commit c - c_applied c).
Definition blocked_apply c :=
  truth (c_dispatched c) || (c_commit c <=? c_applied c) ||
    src_write_barrier_blocked (c_barrier c).
Definition delivery c xs :=
  0 < length xs <= opt_apply_budget (c_opt c) /\
  c_applied c + length xs <= c_commit c /\
  xs = map (contents c) (seq (c_applied c + 1) (length xs)).

(* Physical space from the first unapplied slot to the end of the
   allocation. This bound can be smaller than the application budget. *)
Definition contiguous_room c :=
  opt_capacity (c_opt c) + opt_batch (c_opt c) -
    (c_applied c mod opt_capacity (c_opt c)).
Definition can_reborrow c := c_dispatched c - c_applied c <= contiguous_room c.

Lemma physical_room c : retained c ->
  extent (ring_data (c_log c)) - offset (c_log c) (c_applied c + 1) = contiguous_room c.
Proof.
  intros [R _ _ _ C M]. unfold contiguous_room,offset,src_log_ring_offset.
  cbn [idx_value]. now rewrite (data_size _ R),C,M,Nat.add_sub.
Qed.

Lemma bounded_span c n : retained c ->
  length (src_core_view c (c_applied c + 1) n) <= contiguous_room c.
Proof.
  intro R. rewrite <-(physical_room _ R). unfold src_core_view.
  destruct (orb _ _);[apply Nat.le_0_l|].
  unfold src_log_ring_view. rewrite borrow_size. apply Nat.le_min_r.
Qed.

Inductive scheduled c o : core_t -> effects_t -> Prop :=
| Idle : blocked_apply c = true -> scheduled c o c o
| Dispatch : blocked_apply c = false -> forall xs, delivery c xs -> length xs <= contiguous_room c ->
    scheduled c o (set_c_dispatched c (c_applied c + length xs))
                  (set_out_apply o (mk_application (c_applied c + 1) xs)).

Theorem ApplicationSource c o : retained c -> cursors c -> 0 < opt_apply_budget (c_opt c) ->
  req_core_schedule_application c o /\
  let '(d,q) := src_core_schedule_application c o in scheduled c o d q.
Proof.
  intros R [Start Applied Commit Busy] Budget.
  unfold req_core_schedule_application, src_core_schedule_application.
  fold (blocked_apply c). destruct (blocked_apply c) eqn:Wait.
  - split; [split; [intro|];exact I|now apply Idle].
  - fold (budget c). cbn zeta.
    assert (Less : c_applied c < c_commit c).
    { unfold blocked_apply in Wait. rewrite !orb_false_iff, Nat.leb_gt in Wait. tauto. }
    destruct (CoreView c (c_applied c + 1) (budget c) R ltac:(lia) ltac:(lia))
      as [Safe [Len [_ [_ [Nonempty View]]]]].
    specialize (Nonempty ltac:(unfold budget; lia)).
    set (xs := src_core_view c (c_applied c + 1) (budget c)) in *.
    pose proof (top_range _ R). pose proof (proj2 machine_bounds).
    assert (Del : delivery c xs).
    { unfold budget in Len. split; [lia|]. split; [lia|]. now apply reflects_exact. }
    split; [|exact (Dispatch c o Wait xs Del (bounded_span _ _ R))].
    split; [intro; exact I|]. split; [lia|]. split; [lia|]. split; [exact Safe|].
    rewrite negb_true_iff, Nat.eqb_neq. cbn [set_c_dispatched c_applied].
    unfold delivery in Del. lia.
Qed.

Theorem ApplicationProgress c o d q : scheduled c o d q -> cursors c ->
  cursors d /\ c_applied d = c_applied c /\ c_commit d = c_commit c /\
  c_durable d = c_durable c /\ out_io q = out_io o /\ out_sends q = out_sends o /\
  out_readable q = out_readable o /\ out_restore q = out_restore o /\
  (c_dispatched c <> 0 -> (d,q) = (c,o)).
Proof.
  intros S P. destruct S as [Hold | Ready xs [[N _] [End Bytes]] Room].
  - split; [exact P|]. repeat split;auto.
  - split.
    + destruct P. constructor; auto. right. change (c_applied c < c_applied c + length xs <= c_commit c).
      lia.
    + repeat split. unfold blocked_apply in Ready.
      rewrite !orb_false_iff, <- Bool.negb_true_iff in Ready.
      intro H. apply truth_spec in H. rewrite H in Ready. intuition discriminate.
Qed.

Definition application_done c k := truth k && (k =? c_dispatched c).
Theorem ExecutionSource c o k : cursors c ->
  req_core_handle_executed c (mk_executed k) o /\
  if application_done c k then
    let d := set_c_dispatched (set_c_applied c k) 0 in
    src_core_handle_executed c (mk_executed k) o = (d,o,status_ok) /\
    cursors d /\ c_applied c < k <= c_commit c /\ k = c_dispatched c
  else src_core_handle_executed c (mk_executed k) o = (c,o,status_invalid).
Proof.
  intros [A B C Pending]. split; [exact I|].
  unfold application_done, src_core_handle_executed. cbn [executed_through].
  destruct (truth k) eqn:N; [|reflexivity]. destruct (Nat.eqb_spec k (c_dispatched c));
    [|reflexivity]. apply truth_spec in N.
  split; [reflexivity|]. split; [|lia].
  constructor.
  - change (src_core_start c <= k). lia.
  - change (k <= c_commit c). lia.
  - exact C.
  - now left.
Qed.

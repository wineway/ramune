Require Export Validation LocalSpec.
From Coq Require Import Arith.Cantor.
Local Opaque Cantor.to_nat.

(* The abstract identifier is injective in all three fields. It is not
   computed by the replica. In particular it is never compared as uint64_t. *)
Definition identity t :=
  S (Cantor.to_nat (tkt_incarnation t, Cantor.to_nat (tkt_serial t, tkt_first t))).

Lemma identity_injective x y : identity x = identity y <-> x = y.
Proof.
  split; [|congruence]. destruct x,y. unfold identity. intro E.
  injection E as E. apply Cantor.to_nat_inj in E. injection E as I E.
  apply Cantor.to_nat_inj in E. injection E as S F. now subst.
Qed.

Theorem MatchSource b t :
  req_write_barrier_matches b t /\
  src_write_barrier_matches b t =
    WriteGate_Matches (gate_state b) (identity (io_id (gate_request b))) (identity t).
Proof.
  split; [exact I|]. apply eq_true_iff_eq.
  unfold src_write_barrier_matches, WriteGate_Matches.
  rewrite !andb_true_iff, !Nat.eqb_eq, ticket_equal, identity_injective.
  unfold WriteGate_Submitted, gate_phase_submitted. intuition congruence.
Qed.

Definition no_view m := msg_batch m = [] /\ msg_checkpoint m = None.
Definition owed m := msg_to m <> 0 /\ no_view m.
Definition pending_or_empty b := gate_reply b = empty_message \/ owed (gate_reply b).

Theorem DrainSource b :
  (gate_state b = WriteGate_Open \/ gate_state b = WriteGate_Draining) ->
  req_write_barrier_hard_state_changed b /\
  src_write_barrier_hard_state_changed b = set_gate_state b WriteGate_Draining.
Proof.
  intros [E|E]; split;try reflexivity;unfold req_write_barrier_hard_state_changed;
    rewrite E;reflexivity.
Qed.

Theorem SubmitSource b w n :
  WriteGate_MaySubmit (gate_state b) n = true -> tkt_serial (io_id w) <> 0 ->
  (io_type w = operation_hard <-> gate_state b = WriteGate_Draining) ->
  let d := src_write_barrier_submit b w in
  req_write_barrier_submit b w /\ n = 0 /\ gate_state d = WriteGate_Submitted /\
  gate_request d = set_io_batch w [] /\ gate_reply d = gate_reply b /\
  forall id, src_write_barrier_matches d id = true <-> id = io_id w.
Proof.
  unfold WriteGate_MaySubmit. cbn [existsb].
  rewrite andb_true_iff, !orb_true_iff, !Nat.eqb_eq.
  intros [Mode N] Tag Hard. split.
  - unfold req_write_barrier_submit. rewrite andb_true_iff,truth_spec,negb_true_iff,Nat.eqb_neq.
    split.
    + split;auto. destruct Mode as [->|[->|H]];discriminate.
    + unfold WriteGate_Draining in Hard. unfold gate_phase_draining.
      destruct (Nat.eqb_spec (io_type w) operation_hard),
        (Nat.eqb_spec (gate_state b) 1); intuition congruence.
  - split;auto. do 3 (split; [reflexivity|]). intro id.
    change (ticket_eq (io_id w) id = true <-> id = io_id w).
    rewrite ticket_equal. intuition congruence.
Qed.

Definition send o m := set_out_sends o (out_sends o ++ [m]).
Definition release_out b o := if truth (msg_to (gate_reply b)) then send o (gate_reply b) else o.

Theorem ReplySource b m o : owed m -> msg_to (gate_reply b) = 0 ->
  req_write_barrier_reply b m o /\
  src_write_barrier_reply b m o =
    if gate_state b =? WriteGate_Open then (b,send o m) else (set_gate_reply b m,o).
Proof.
  intros [To [Batch NoSnap]] Free.
  unfold req_write_barrier_reply,src_write_barrier_reply,src_write_barrier_blocked.
  rewrite negb_involutive. change WriteGate_Open with gate_phase_open.
  destruct (gate_state b =? gate_phase_open); split;try reflexivity; split; try exact I.
  rewrite Free,Batch,NoSnap,(proj2 (truth_spec _) To). reflexivity.
Qed.

Theorem ReleaseSource b o : gate_state b = WriteGate_Submitted -> pending_or_empty b ->
  req_write_barrier_release b o /\
  src_write_barrier_release b o = (empty_write_barrier,release_out b o,gate_request b) /\
  (forall id, src_write_barrier_matches empty_write_barrier id = false).
Proof.
  intros Mode Reply. split;[apply Nat.eqb_eq;exact Mode|].
  split; [|intro;reflexivity].
  unfold src_write_barrier_release,release_out. cbn beta iota zeta delta [set_gate_state gate_reply].
  destruct Reply as [Empty|[To _]].
  - destruct b. cbn in Empty. subst. reflexivity.
  - rewrite (proj2 (truth_spec _) To). reflexivity.
Qed.

Lemma release_deferred b o m : gate_state b = WriteGate_Submitted ->
  msg_to (gate_reply b) = 0 -> owed m ->
  let b' := set_gate_reply b m in
  src_write_barrier_reply b m o = (b',o) /\
  src_write_barrier_release b' o = (empty_write_barrier,send o m,gate_request b).
Proof.
  intros Mode Free M d. split.
  - rewrite (proj2 (ReplySource _ _ _ M Free)),Mode. reflexivity.
  - rewrite (proj1 (proj2 (ReleaseSource d o Mode (or_intror M)))).
    unfold release_out. change (gate_reply d) with m.
    rewrite (proj2 (truth_spec _) (proj1 M)). reflexivity.
Qed.

Require Export Pulse.
Require Import Cpp Masks Quorum Spec.
Local Opaque ids cpp_bit take_ids.

Definition blocked_read c :=
  negb (src_core_ready c) || truth (pending_round (c_read c)) || negb (member c).
Definition begin_read c :=
  set_c_read (set_c_serial c (S (c_serial c)))
    (mk_pending_read (S (c_serial c)) (c_commit c) (cpp_bit (opt_self (c_opt c)))).
Definition solicited_readers c := take_ids (elect_mask c).
Definition begin_result c o :=
  if negb (c_state c =? phase_leader) then (c,o,status_not_leader)
  else if blocked_read c then (c,o,status_busy)
  else let d := begin_read c in
       (d,set_out_sends o (out_sends o ++ map (read_probe d) (solicited_readers c)),status_ok).

Theorem StartReadSource c o :
  retained c -> quorum_ok (c_config c) ->
  req_core_handle_read_request c tt o /\
  src_core_handle_read_request c tt o = begin_result c o.
Proof.
  intros R Q. pose proof (proj1 (ReadySource _ R)) as Ready.
  unfold req_core_handle_read_request,src_core_handle_read_request,begin_result.
  fold (member c) (blocked_read c).
  destruct (negb (c_state c =? phase_leader));[split;[exact I|reflexivity]|].
  destruct (blocked_read c);[split;[split;[auto|exact I]|reflexivity]|].
  split.
  - split;[exact Ready|]. split.
    + apply minus_word. exact (voters_word _ Q).
    + apply fold_checks. intros;exact I.
  - cbn beta zeta. rewrite (send_map _ _ _ (read_probe (begin_read c)) ltac:(intros;reflexivity)).
    reflexivity.
Qed.

Theorem ReadOpening c o : retained c -> quorum_ok (c_config c) ->
  let '(_,_,s) := begin_result c o in
  (s = status_ok <-> c_state c = phase_leader /\ 0 < c_commit c /\
     src_core_term_at c (c_commit c) = term c /\ pending_round (c_read c) = 0 /\
     member c = true) /\
  let d := begin_read c in
  read_key d = probing (term c) (S (c_serial c)) (c_config c) (c_commit c) /\
  word (pending_replies (c_read d)) /\ NoDup (solicited_readers c) /\
  forall i, In i (solicited_readers c) <-> voter (c_config c) i = true /\ i <> opt_self (c_opt c).
Proof.
  intros R Q. pose proof (voters_word _ Q) as Width.
  assert (Peers : forall i, In i (solicited_readers c) <->
                voter (c_config c) i = true /\ i <> opt_self (c_opt c)).
  { intro i. unfold solicited_readers,elect_mask,voter. rewrite minus_ids by auto.
    rewrite id_bit. fold (voters (c_config c)).
    rewrite (proj2 (proj2 (BitSource (opt_self (c_opt c))))).
    split.
    - intros [In Not]. split;[auto|]. intro E. apply Not. split;[rewrite <-E;exact (proj1 (proj1 (ids_spec _ _) In))|exact E].
    - intros [In Not]. split;[auto|]. intros [Eq B]. congruence. }
  assert (Free : blocked_read c = false <->
    0 < c_commit c /\ src_core_term_at c (c_commit c) = term c /\
    pending_round (c_read c) = 0 /\ member c = true).
  { unfold blocked_read. rewrite !orb_false_iff,!negb_false_iff,truth_false,
      (proj2 (ReadySource c R)). tauto. }
  pose proof (proj1 (take_spec (elect_mask c) (minus_word _ _ Width))) as ND.
  unfold begin_result.
  destruct (Nat.eqb_spec (c_state c) phase_leader), (blocked_read c);
    cbn [negb];split.
  all: try (split;[reflexivity|split;[apply bit_word|now split]]).
  all: unfold status_not_leader,status_ok,status_busy;intuition congruence.
Qed.

Definition counts c m :=
  Round_Counts (truth (pending_round (c_read c))) (term c) (pending_round (c_read c))
    (msg_term m) (msg_seq m).

Theorem ConfirmSource c m :
  node (msg_from m) -> msg_term m = term c -> word (pending_replies (c_read c)) ->
  let r := c_read c in let z := src_pending_read_confirm r m in
  req_pending_read_confirm r m /\
  pending_round z = pending_round r /\ pending_barrier z = pending_barrier r /\
  word (pending_replies z) /\
  (counts c m = false -> z = r) /\
  forall i, In i (ids (pending_replies z)) <->
    In i (ids (pending_replies r)) \/ (counts c m = true /\ i = msg_from m).
Proof.
  intros From T Width r. unfold counts,Round_Counts,src_pending_read_confirm.
  rewrite T,Nat.eqb_refl,andb_true_r,(Nat.eqb_sym (msg_seq m)). fold r.
  destruct (truth (pending_round r) && (pending_round r =? msg_seq m)).
  - split;[exact I|]. split;[reflexivity|]. split;[reflexivity|]. split.
    + apply union_word;[auto|apply bit_word].
    + split;[discriminate|]. intro i. cbn [pending_replies set_pending_replies].
      rewrite union_ids,(proj2 (proj2 (BitSource (msg_from m)))). tauto.
  - split;[exact I|]. split;[reflexivity|]. split;[reflexivity|]. split;[exact Width|].
    split;[reflexivity|intro;intuition discriminate].
Qed.

Theorem CancelReadSource c ev o :
  req_core_handle_abort_read c ev o /\
  src_core_handle_abort_read c ev o =
    (if abort_round ev =? pending_round (c_read c) then set_c_read c empty_pending_read else c,
     o,status_ok).
Proof.
  unfold src_core_handle_abort_read. destruct (Nat.eqb _ _);split;[exact I|reflexivity|exact I|reflexivity].
Qed.

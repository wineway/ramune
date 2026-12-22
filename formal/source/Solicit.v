Require Export Grant.
Require Import Cpp Spec Masks Quorum.

Local Opaque ids take_ids.

Lemma fold_checks {A B} (f : A -> B -> A) check xs s :
  (forall x a, In x xs -> check a x) -> fold_safe f check xs s.
Proof.
  revert s. induction xs; intros s H; [exact I|]. split;[apply H;now left|].
  apply IHxs. intros. apply H. now right.
Qed.

Lemma send_map {A} (f : effects_t -> A -> effects_t) xs o g :
  (forall u x, f u x = send u (g x)) ->
  fold_left f xs o = set_out_sends o (out_sends o ++ map g xs).
Proof.
  intro E. revert o. induction xs;intro o.
  - cbn [fold_left map]. rewrite app_nil_r. reflexivity.
  - cbn [fold_left map]. rewrite IHxs,E.
    unfold send. cbn [out_sends set_out_sends]. now rewrite <-app_assoc.
Qed.

Definition voters cfg := cpp_all (cfg_voters cfg) (cfg_next cfg).
Definition minus_mask m x := N.land m (N.lnot x 64).

Lemma voters_word cfg : quorum_ok cfg -> word (voters cfg).
Proof. intros [V [_ N]]. apply union_word;auto. Qed.
Lemma minus_word m x : word m -> word (minus_mask m x).
Proof. intro W. eapply N.le_lt_trans;[apply N.land_le_l|exact W]. Qed.

Lemma minus_ids m x : word m -> forall i, In i (take_ids (minus_mask m x)) <->
  In i (ids m) /\ ~In i (ids x).
Proof.
  intros W i. rewrite (proj2 (proj2 (take_spec _ (minus_word _ x W)))),!ids_spec.
  unfold minus_mask,selected. rewrite N.land_spec.
  destruct (le_dec 1 i),(le_dec i 64);try (unfold node;intuition lia).
  rewrite N.lnot_spec_low by lia. rewrite andb_true_iff,negb_true_iff.
  destruct (N.testbit x (N.of_nat (i-1)));intuition discriminate.
Qed.

Definition add_vote c i := set_c_votes c (N.lor (c_votes c) (cpp_bit i)).
Definition won c := cpp_quorum (cfg_voters (c_config c)) (cfg_next (c_config c)) (c_votes c).

Lemma accumulated c i j : node i ->
  (In j (ids (c_votes (add_vote c i))) <-> In j (ids (c_votes c)) \/ j=i).
Proof.
  intro I. change (c_votes (add_vote c i)) with (N.lor (c_votes c) (cpp_bit i)).
  rewrite union_ids,(proj2 (proj2 (BitSource i))). tauto.
Qed.

Lemma count_quorum c i : quorum_ok (c_config c) -> word (c_votes c) ->
  (won (add_vote c i) = true <->
    Quorum (family (c_config c)) (ids (c_votes (add_vote c i))) = true).
Proof.
  intros [V [_ Next]] Votes. apply QuorumSource;auto.
  apply union_word;[auto|apply bit_word].
Qed.

Definition outstanding_votes c := take_ids (minus_mask (voters (c_config c)) (c_votes c)).
Definition solicit c i :=
  let o := c_opt c in
  if c_state c =? phase_pre_candidate then
    mk_message (opt_group o) (opt_self o) i rpc_pre_vote (term c + 1)
      (c_pre_round c) (c_last c) (log_term c) (opt_incarnation o) [] None
  else
    mk_message (opt_group o) (opt_self o) i rpc_vote (term c)
      0 (c_last c) (log_term c) 0 [] None.
Definition election_mail c o :=
  set_out_sends o (out_sends o ++ map (solicit c) (outstanding_votes c)).

Theorem SolicitationSource c o :
  retained c -> quorum_ok (c_config c) -> open_gate c -> term c < log_limit ->
  req_core_solicit_votes c o /\ src_core_solicit_votes c o = (c,election_mail c o) /\
  NoDup (outstanding_votes c) /\
  forall i, In i (outstanding_votes c) <->
    voter (c_config c) i = true /\ ~ In i (ids (c_votes c)).
Proof.
  intros R Config Gate Top.
  pose proof (voters_word _ Config) as V.
  pose proof (minus_word _ (c_votes c) V) as W.
  split.
  - unfold req_core_solicit_votes. split; [exact I|].
    split;[unfold src_write_barrier_blocked;rewrite Gate;reflexivity|].
    split;[exact W|]. apply fold_checks. intros i a I.
    split;[exact Logic.I|]. split;[now apply term_defined|].
    destruct (c_state c =? phase_pre_candidate);[|exact Logic.I].
    unfold term in Top. pose proof (proj2 machine_bounds);lia.
  - split.
    + unfold src_core_solicit_votes,election_mail. cbn zeta. f_equal. apply send_map.
      intros a i. unfold solicit. destruct (c_state c =? phase_pre_candidate);reflexivity.
    + split;[exact (proj1 (take_spec _ W))|]. intro i.
      unfold outstanding_votes. rewrite minus_ids by auto. unfold voter,voters. now rewrite id_bit.
Qed.

Definition pre_grant c m :=
  mk_message (opt_group (c_opt c)) (opt_self (c_opt c)) (msg_from m) rpc_pre_voted
    (msg_term m) (msg_seq m) 0 0 (msg_commit m) [] None.

Theorem ConsiderPreVote c m o : retained c ->
  req_core_consider_pre_vote c m o /\
  src_core_consider_pre_vote c m o =
    if (msg_seq m =? 0) || src_core_writing c then (c,o,status_busy)
    else if msg_term m <=? term c then
      (c,send o (src_core_packet c (msg_from m) rpc_reject),status_ok)
    else (c,if fresh_log c m then send o (pre_grant c m) else o,status_ok).
Proof.
  intro R. unfold req_core_consider_pre_vote,src_core_consider_pre_vote.
  rewrite (proj2 (FreshnessSource _ _ R)). unfold truth. rewrite !negb_involutive.
  fold (term c).
  split.
  - split; [intro;exact I|]. destruct (orb _ _);[exact I|].
    destruct (Nat.leb _ _); [exact I|]. split; [now apply term_defined|].
    destruct (fresh_log c m);exact I.
  - destruct (orb _ _), (Nat.leb (msg_term m) (term c)), (fresh_log c m);reflexivity.
Qed.

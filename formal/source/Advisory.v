Require Export Solicit.
Require Import Cpp Masks Quorum Spec.
Local Opaque ids cpp_quorum cpp_bit.

Definition current_probe c m :=
  (msg_seq m =? c_pre_round c) && (msg_term m =? term c + 1) &&
    (msg_commit m =? opt_incarnation (c_opt c)).

Definition campaign_trigger c m :=
  Dispatch_Campaign (c_state c) (msg_type m) (term c) (msg_term m)
    (msg_seq m) (c_pre_round c) (msg_commit m) (opt_incarnation (c_opt c))
    (won (add_vote c (msg_from m))).

Lemma dispatch_probe c m : route c m = L_recordPreVote ->
  campaign_trigger c m = current_probe c m && won (add_vote c (msg_from m)).
Proof.
  intro Route. unfold campaign_trigger, Dispatch_Campaign.
  fold (route c m). rewrite Route. cbn [label_beq forallb andb].
  unfold current_probe. rewrite andb_true_r.
  now rewrite (andb_comm (msg_seq m =? c_pre_round c)).
Qed.

Lemma probe_reject c m :
  (negb (msg_seq m =? c_pre_round c) || negb (msg_term m =? term c + 1) ||
   negb (msg_commit m =? opt_incarnation (c_opt c))) = negb (current_probe c m).
Proof. unfold current_probe. now rewrite !negb_andb. Qed.

Lemma changed_votes c n : election_bounds c -> election_bounds (set_c_votes c n).
Proof.
  intros [Log Cache Cursor I D].
  constructor; [destruct Log;constructor;auto|exact Cache|destruct Cursor;constructor;auto|auto|auto].
Qed.

Theorem CountPreVote c m o :
  route c m = L_recordPreVote -> election_bounds c -> term c < log_limit ->
  let d := add_vote c (msg_from m) in
  req_core_count_pre_vote c m o /\
  src_core_count_pre_vote c m o =
    if campaign_trigger c m then src_core_handle_campaign d tt o
    else (if current_probe c m then d else c,o,status_ok).
Proof.
  intros Route E Top d.
  pose proof (proj1 (CampaignSource d o (changed_votes _ _ E))) as Safe.
  unfold req_core_count_pre_vote,src_core_count_pre_vote.
  rewrite (dispatch_probe _ _ Route),probe_reject. cbn zeta. fold (add_vote c (msg_from m)). fold d. fold (won d).
  assert (Check : term c + 1 <= max_serial) by (pose proof (proj2 machine_bounds);lia).
  destruct (current_probe c m), (won d); (split; [split; [intro;exact Check|first [exact Safe|exact I]]|]);
    try reflexivity. destruct (src_core_handle_campaign d tt o) as [[a b] s];reflexivity.
Qed.

Theorem OldIncarnation c m o : msg_commit m <> opt_incarnation (c_opt c) ->
  src_core_count_pre_vote c m o = (c,o,status_ok).
Proof.
  intro Stale. unfold src_core_count_pre_vote.
  rewrite (proj2 (Nat.eqb_neq _ _) Stale),orb_true_r. reflexivity.
Qed.

Theorem ProbeRequiresQuorum c m :
  route c m = L_recordPreVote -> quorum_ok (c_config c) -> word (c_votes c) ->
  campaign_trigger c m = true <->
  msg_seq m = c_pre_round c /\ msg_term m = term c + 1 /\
  msg_commit m = opt_incarnation (c_opt c) /\
  Quorum (family (c_config c)) (ids (c_votes (add_vote c (msg_from m)))) = true.
Proof.
  intros Route Voters Ballots. rewrite dispatch_probe by auto. unfold current_probe.
  rewrite !andb_true_iff,!Nat.eqb_eq,count_quorum by auto. tauto.
Qed.

Definition begin_probe c :=
  let a := reset c phase_pre_candidate in
  let b := set_c_serial a (S (c_serial a)) in
  set_c_votes (set_c_pre_round b (c_serial b)) (cpp_bit (opt_self (c_opt c))).

Lemma probe_fields c : election_bounds c ->
  let d := begin_probe c in
  election_bounds d /\ c_hard d = c_hard c /\ c_serial d = S (c_serial c) /\
  c_pre_round d = c_serial d /\ c_votes d = cpp_bit (opt_self (c_opt c)) /\
  c_read d = empty_pending_read /\ c_change d = empty_membership_change /\
  c_state d = phase_pre_candidate.
Proof.
  intros [Log Cache Cursors Index Durable] d.
  split; [|repeat split;reflexivity].
  constructor; [destruct Log;constructor;auto|exact Cache|destruct Cursors;constructor;auto|auto|auto].
Qed.

Theorem PreElectionSource c o :
  election_bounds c -> quorum_ok (c_config c) ->
  let d := begin_probe c in let s := src_core_campaign_status c in
  req_core_handle_pre_election c tt o /\
  src_core_handle_pre_election c tt o =
    if s =? status_ok then
      if won d then src_core_handle_campaign d tt o else (d,election_mail d o,status_ok)
    else (c,o,s).
Proof.
  intros E Config d s.
  destruct (CampaignStatus _ E) as [Safe Permit].
  unfold req_core_handle_pre_election,src_core_handle_pre_election. cbn zeta.
  fold s. destruct (Nat.eqb_spec s status_ok) as [Ok|Other].
  - apply Permit in Ok as [Can Gate _ _ T].
    pose proof (proj1 (probe_fields _ E)) as Probe. fold d in Probe.
    destruct (SolicitationSource d o (elect_log _ Probe) Config Gate ltac:(change (term c < log_limit);lia))
      as [Mail [Send _]].
    pose proof (proj1 (CampaignSource d o Probe)) as Launch.
    match goal with |- context [if cpp_quorum ?x ?y ?z then _ else _] =>
      change (cpp_quorum x y z) with (won d) end.
    split.
    + split; [exact Safe|]. cbn [negb]. split;[reflexivity|].
      destruct (won d);[exact Launch|exact Mail].
    + cbn [negb]. destruct (won d).
      * match goal with |- context [src_core_handle_campaign ?x tt o] => change x with d end.
        destruct (src_core_handle_campaign d tt o) as [[u w] code]. reflexivity.
      * match goal with |- context [src_core_solicit_votes ?x o] => change x with d end.
        now rewrite Send.
  - split; [split;[exact Safe|exact I]|reflexivity].
Qed.

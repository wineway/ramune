Require Export Admission.

Definition log_term c := src_core_term_at c (c_last c).
Definition fresh_log c m :=
  Certificates_Fresh (msg_log_term m) (msg_index m) (log_term c) (c_last c).

Theorem FreshnessSource c m : retained c ->
  req_core_up_to_date c m /\ src_core_up_to_date c m = fresh_log c m.
Proof. intro R. split; [apply term_defined;auto|reflexivity]. Qed.

Definition votable c m :=
  fresh_log c m && (negb (truth (hard_vote (c_hard c))) ||
    (hard_vote (c_hard c) =? msg_from m)).
Definition blank_reply c :=
  (open_gate c \/ draining c) /\ msg_to (gate_reply (c_barrier c)) = 0.
Definition stand_down c :=
  if c_state c =? phase_pre_candidate then reset c phase_follower else c.
Definition promise_vote c i :=
  if truth (hard_vote (c_hard c)) then stand_down c
  else drain (stand_down c) (mk_hard_state (term c) i).
Definition voted c i := src_core_packet c i rpc_voted.
Definition queue_reply c m := set_c_barrier c (set_gate_reply (c_barrier c) m).
Definition grant c i o :=
  let d := promise_vote c i in let r := voted c i in
  if src_write_barrier_blocked (c_barrier d)
  then (queue_reply d r,tick_reset o)
  else (d,tick_reset (send o r)).

Lemma packet_unborrowed c i k : node i -> owed (src_core_packet c i k).
Proof.
  intros [L R]. split; [change (i <> 0);lia|split;reflexivity].
Qed.

Lemma ready_to_vote c i : blank_reply c -> blank_reply (promise_vote c i).
Proof.
  intros [State Empty]. unfold promise_vote,stand_down. destruct (truth _), (Nat.eqb _ _).
  - now split.
  - now split.
  - split;[right;reflexivity|exact Empty].
  - split;[right;reflexivity|exact Empty].
Qed.

Lemma vote_reply c i o : node i -> blank_reply c ->
  let d := promise_vote c i in
  req_write_barrier_reply (c_barrier d) (voted d i) o /\
  (let '(b,q) := src_write_barrier_reply (c_barrier d) (voted d i) o in
    (set_c_barrier d b,tick_reset q)) = grant c i o.
Proof.
  intros I Blank d.
  destruct (ready_to_vote c i Blank) as [State Empty].
  destruct (ReplySource _ _ o (packet_unborrowed d i rpc_voted I) Empty) as [Def Result].
  split; [exact Def|]. unfold voted in *. fold d in Result. rewrite Result.
  assert (Same : src_core_packet d i rpc_voted = src_core_packet c i rpc_voted).
  { unfold d,promise_vote,stand_down. destruct (truth _),(c_state c =? phase_pre_candidate); reflexivity. }
  unfold grant, src_write_barrier_blocked. fold d. unfold voted. rewrite Same.
  change WriteGate_Open with gate_phase_open.
  destruct (gate_state (c_barrier d) =? gate_phase_open); reflexivity.
Qed.

Lemma decline c m :
  (negb (src_core_up_to_date c m) ||
    (truth (hard_vote (c_hard c)) && negb (hard_vote (c_hard c) =? msg_from m))) =
  negb (votable c m).
Proof. unfold votable. rewrite negb_andb,negb_orb,negb_involutive. reflexivity. Qed.

Theorem GrantSource c m o : retained c -> node (msg_from m) -> blank_reply c ->
  req_core_consider_vote c m o /\
  src_core_consider_vote c m o =
    if votable c m then grant c (msg_from m) o else (c,o).
Proof.
  intros Log Sender Blank.
  pose proof (proj1 (FreshnessSource _ m Log)) as Fresh.
  destruct (vote_reply _ _ o Sender Blank) as [Def Output].
  assert (Guard : req_write_barrier_hard_state_changed (c_barrier c)).
  { apply DrainSource. exact (proj1 Blank). }
  unfold req_core_consider_vote,src_core_consider_vote. rewrite decline.
  destruct (votable c m);[|split;[split;[exact Fresh|exact I]|reflexivity]].
  split.
  - split; [exact Fresh|].
    cbn [negb]. unfold promise_vote,stand_down in Def.
    destruct (c_state c =? phase_pre_candidate) eqn:Pre.
    + split; [reflexivity|].
      change (hard_vote (c_hard (src_core_reset_leadership c phase_follower)))
        with (hard_vote (c_hard c)).
      destruct (truth (hard_vote (c_hard c)));
       [split;[exact I|exact Def]|split;[exact Guard|split;[exact I|exact Def]]].
    + destruct (truth (hard_vote (c_hard c)));
       [split;[exact I|exact Def]|split;[exact Guard|split;[exact I|exact Def]]].
  - cbn [negb]. unfold promise_vote,stand_down in Output.
    destruct (c_state c =? phase_pre_candidate);
      change (hard_vote (c_hard c)) with (hard_vote (c_hard c));
      try change (hard_vote (c_hard (src_core_reset_leadership c phase_follower)))
        with (hard_vote (c_hard c));
      destruct (truth (hard_vote (c_hard c)));exact Output.
Qed.

Theorem GrantBacking c m o v : retained c -> node (msg_from m) -> blank_reply c ->
  (open_gate c -> fixed v = c_hard c) -> votable c m = true ->
  let '(d,q) := src_core_consider_vote c m o in
  fresh_log c m = true /\ c_hard d = mk_hard_state (term c) (msg_from m) /\
  ((open_gate d /\ fixed v = c_hard d /\ out_sends q = out_sends o ++ [voted c (msg_from m)]) \/
   (draining d /\ gate_reply (c_barrier d) = voted c (msg_from m) /\ out_sends q = out_sends o)).
Proof.
  intros R I Blank Stable Yes.
  rewrite (proj2 (GrantSource _ _ o R I Blank)),Yes. unfold votable in Yes.
  rewrite andb_true_iff,orb_true_iff,negb_true_iff,truth_false,Nat.eqb_eq in Yes.
  destruct Yes as [Fresh Allowed]. destruct Blank as [[Open|Draining] Free].
  - unfold grant,promise_vote,stand_down,src_write_barrier_blocked. cbn zeta.
    destruct (truth (hard_vote (c_hard c))) eqn:V.
    + apply truth_spec in V. assert (Vote : hard_vote (c_hard c) = msg_from m) by tauto.
      assert (Equal : c_hard c = mk_hard_state (term c) (msg_from m)).
      { unfold term. rewrite <- Vote. reflexivity. }
      unfold open_gate in Open. specialize (Stable Open).
      destruct (c_state c =? phase_pre_candidate);
        try change (gate_state (c_barrier (reset c phase_follower))) with (gate_state (c_barrier c));
        rewrite Open; (split; [auto|];split;[exact Equal|];left;
        split;[exact Open|split;[exact Stable|reflexivity]]).
    + destruct (c_state c =? phase_pre_candidate);
        (split; [auto|split;[reflexivity|right;repeat split;reflexivity]]).
  - unfold grant,promise_vote,stand_down,src_write_barrier_blocked. cbn zeta.
    destruct (truth (hard_vote (c_hard c))) eqn:V.
    + apply truth_spec in V. assert (Vote : hard_vote (c_hard c) = msg_from m) by tauto.
      assert (Equal : c_hard c = mk_hard_state (term c) (msg_from m)).
      { unfold term. rewrite <- Vote. reflexivity. }
      unfold draining in Draining.
      destruct (c_state c =? phase_pre_candidate);
        try change (gate_state (c_barrier (reset c phase_follower))) with (gate_state (c_barrier c));
        rewrite Draining; (split;[auto|split;[exact Equal|right;split;[exact Draining|split;reflexivity]]]).
    + destruct (c_state c =? phase_pre_candidate);
        (split; [auto|split;[reflexivity|right;repeat split;reflexivity]]).
Qed.

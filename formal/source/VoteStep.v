Require Export TermStep.
Local Opaque ids Quorum.

Definition granting c i := drain c (mk_hard_state (term c) i).
Lemma new_grant s pool goals c xs v i :
  replica s pool goals c xs v -> c_state c = phase_follower -> receiving c ->
  hard_vote (c_hard c) = 0 -> node i -> 0 < term c ->
  replica s pool goals (granting c i) xs v.
Proof.
  intros R F [Mode Blank] Z N Positive. pose proof (replica_office _ _ _ _ _ _ R) as A.
  apply (start_draining _ _ _ _ _ _ _ R Mode);try reflexivity.
  - now left.
  - split;[reflexivity|intros _ NZ;contradiction].
  - split;[exact (local_upper _ _ _ (replica_log _ _ _ _ _ _ R))|].
    split;[exact (proj2 N)|]. intro Zero;change (term c = 0) in Zero;lia.
  - left;exact Blank.
  - apply follower_authority;[now left|exact (phase_window _ _ _ _ _ A)|exact (phase_mask _ _ _ _ _ A)|].
    exact (phase_idle _ _ _ _ _ A ltac:(rewrite F;discriminate)).
Qed.

Lemma promise_replica s pool goals c xs v m :
  replica s pool goals c xs v -> receiving c ->
  (c_state c = phase_follower \/ c_state c = phase_pre_candidate) ->
  node (msg_from m) -> 0 < term c -> votable c m = true ->
  let d := promise_vote c (msg_from m) in
  replica s pool goals d xs v /\ receiving d /\ same_application c d /\
    c_state d = phase_follower /\ term d = term c /\ hard_vote (c_hard d) = msg_from m.
Proof.
  intros R Mode Role N T Accept.
  assert (Ready : replica s pool goals (stand_down c) xs v /\ receiving (stand_down c) /\
    same_application c (stand_down c) /\ c_state (stand_down c) = phase_follower /\
    c_hard (stand_down c) = c_hard c).
  { unfold stand_down. destruct (Nat.eqb_spec (c_state c) phase_pre_candidate).
    - split;[exact (reset_replica _ _ _ _ _ _ R (proj1 Mode))|]. split;[exact Mode|repeat split].
    - split;[exact R|]. split;[exact Mode|]. split;[repeat split|]. split;[tauto|reflexivity]. }
  destruct Ready as [B [G [Same [F Hard]]]].
  unfold votable in Accept. rewrite andb_true_iff,orb_true_iff,negb_true_iff,
    truth_false,Nat.eqb_eq in Accept.
  unfold promise_vote. destruct (truth (hard_vote (c_hard c))) eqn:V.
  - apply truth_spec in V. split;[exact B|]. split;[exact G|]. split;[exact Same|].
    split;[exact F|]. unfold term;rewrite Hard;tauto.
  - apply truth_false in V.
    assert (Zero : hard_vote (c_hard (stand_down c)) = 0) by now rewrite Hard.
    assert (Time : term (stand_down c) = term c) by (unfold term;now rewrite Hard).
    pose proof (new_grant _ _ _ _ _ _ _ B F G Zero N ltac:(lia)) as A.
    unfold granting in A;rewrite Time in A.
    split;[exact A|]. split;[split;[right;reflexivity|exact (proj2 G)]|].
    split;[exact Same|]. split;[exact F|now split].
Qed.

Lemma as_fresh_log c xs m :
  displays c xs -> votable c m = true -> at_least_version (offered_version m) (describes xs).
Proof.
  intros D A. unfold votable in A. apply andb_true_iff in A as [Fresh _].
  unfold fresh_log in Fresh. rewrite (shown_end _ _ D),<-(display_length _ _ D) in Fresh. exact Fresh.
Qed.

(* A repeated grant can be sent without a new write. Compare the offered
   version with the connected part of the media at that point. *)
Lemma granted_packet s z c b m xs :
  coherent s -> coherent z -> future s z -> certified s m ->
  msg_type m = rpc_vote -> msg_term m = term c -> node (msg_from m) ->
  same_application c b -> term b = term c -> hard_vote (c_hard b) = msg_from m ->
  stable_hard z (here b) = c_hard b ->
  at_least_version (offered_version m) (describes xs) ->
  at_least_version (describes xs) (describes (local_disk z (here b))) ->
  certified z (voted c (msg_from m)).
Proof.
  intros C Z P Valid K Time N [O _] Epoch Vote Fixed Fresh Local.
  unfold certified in Valid;rewrite K in Valid. cbn [rpc_vote] in Valid.
  unfold source_key in Valid;rewrite Time in Valid.
  exists (offered_version m). split.
  - exact (campaign_later _ _ _ _ (archive_ok _ C) (future_stage _ _ P) Valid).
  - change (ballot z (campaign_id (term c) (msg_from m)) (offered_version m) (here c)).
    replace (here c) with (here b) by (unfold here;now rewrite O).
    apply (ready_ballot _ _ _ _ (archive_ok _ Z)).
    + rewrite Fixed;exact Epoch.
    + rewrite Fixed;exact Vote.
    + change (msg_from m <> 0);unfold node in N;lia.
    + exact (newer_version _ _ _ Fresh Local).
Qed.

Theorem VoteReplica s pool goals c xs v m d q :
  coherent s -> replica s pool goals c xs v -> receiving c ->
  (c_state c = phase_follower \/ c_state c = phase_pre_candidate) ->
  certified s m -> envelope m (c_opt c) -> msg_type m = rpc_vote -> msg_term m = term c ->
  ballot_action c m empty_effects d q -> handler_post s pool goals c v 0 d q.
Proof.
  intros C R Mode Role Valid Env Kind T E. unfold ballot_action in E.
  destruct (votable c m) eqn:Accept.
  2: { injection E as -> ->. exact (no_action _ _ _ _ _ _ C R). }
  pose proof (rpc_sender _ _ Env) as N.
  pose proof (as_fresh_log _ _ _ (site_log _ _ _ (replica_log _ _ _ _ _ _ R)) Accept) as Fresh.
  destruct (promise_replica _ _ _ _ _ _ _ R Mode Role N
    ltac:(rewrite <-T;exact (proj1 (rpc_term _ _ Env))) Accept) as [B [G [Same [F [Epoch Vote]]]]].
  set (b := promise_vote c (msg_from m)) in *.
  unfold grant in E. cbn zeta in E. fold b in E.
  apply (handler_shift _ _ _ _ _ _ _ _ _ Same).
  destruct (src_write_barrier_blocked (c_barrier b)) eqn:Blocked;injection E as -> ->.
  - apply (plain_handler _ _ _ _ _ _ _ xs);try reflexivity;[repeat split|exact C| |constructor].
    apply (defer_reply _ _ _ _ _ _ _ B F (block_wait b G Blocked)
      (packet_unborrowed c _ rpc_voted N)).
    intros z Z P Stable Equal.
    apply (granted_packet _ _ _ _ _ _ C Z P Valid Kind T N Same Epoch Vote Stable Fresh).
    rewrite Equal;apply own_version.
  - apply (keep_handler _ _ _ _ _ _ _ C B);try reflexivity.
    pose proof (block_open _ Blocked) as Open.
    pose proof (replica_journal _ _ _ _ _ _ B) as J.
    constructor;[|constructor].
    apply (granted_packet _ _ _ _ _ _ C C (same_future _) Valid Kind T N Same Epoch Vote
      (device_stable _ _ _ _ J Open) Fresh).
    exact (prefix_fresh _ _ _ _ (archive_ok _ C) (site_source _ _ _ (replica_log _ _ _ _ _ _ B))
      (buffer_prefix _ _ _ _ _ (device_buffer _ _ _ _ J (or_introl Open)))).
Qed.

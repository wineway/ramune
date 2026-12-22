Require Export VoteStep.
Local Opaque ids Quorum.

Lemma follow_replica s pool goals c xs v m :
  replica s pool goals c xs v -> receiving c ->
  let b := follower c m in
  replica s pool goals b xs v /\ receiving b /\ same_application c b /\
  c_state b = phase_follower /\ c_leader b = msg_from m /\ term b = term c.
Proof.
  intros R Mode. pose proof (replica_office _ _ _ _ _ _ R) as A.
  unfold follower. destruct (Nat.eqb_spec (c_state c) phase_follower) as [Role|Other].
  - split;[|split;[exact Mode|split;[repeat split|split;[exact Role|now split]]]].
    apply (observe_frame _ _ _ _ _ _ _ R (proj1 Mode));try reflexivity.
    + now left.
    + exact Role.
    + exact (phase_mask _ _ _ _ _ A).
    + exact (phase_idle _ _ _ _ _ A ltac:(rewrite Role;discriminate)).
  - split;[|split;[exact Mode|repeat split]].
    apply (observe_frame _ _ _ _ _ _ _ R (proj1 Mode));try reflexivity;[now right|repeat split].
Qed.

Lemma confirmed_packet s c m :
  coherent s -> certified s m -> msg_type m = rpc_probe -> msg_term m = term c ->
  stable_hard s (here c) = c_hard c -> certified s (confirmation c m).
Proof.
  intros C Valid Kind T Stable. unfold certified in Valid. rewrite Kind in Valid.
  cbn [rpc_probe] in Valid. unfold source_key in Valid. rewrite T in Valid.
  destruct Valid as [a Call]. exists a. split;[exact Call|].
  change (during s a (here c)).
  exists (moment s). split;[split;[exact (proj1 (used_ready _ _ _ _ C Call))|apply le_n]|].
  change (hard_term (stable_hard s (here c)) = period (caller_of a)).
  rewrite Stable,(proj2 Call);reflexivity.
Qed.

Theorem ProbeReplica s pool goals c xs v m d q :
  coherent s -> replica s pool goals c xs v -> receiving c ->
  c_state c = phase_follower -> certified s m -> node (msg_from m) ->
  msg_type m = rpc_probe -> msg_term m = term c ->
  (d,q) = (if src_write_barrier_blocked (c_barrier c)
    then (queue_reply c (confirmation c m),tick_reset empty_effects)
    else (c,send (tick_reset empty_effects) (confirmation c m))) ->
  handler_post s pool goals c v 0 d q.
Proof.
  intros C R G F M I Kind T E.
  destruct (src_write_barrier_blocked _) eqn:Wait;injection E as -> ->.
  - apply (plain_handler _ _ _ _ _ _ _ xs);try reflexivity;[repeat split|exact C| |constructor].
    apply (defer_reply _ _ _ _ _ _ _ R F (block_wait _ G Wait)).
    + split;[change (msg_from m <> 0);unfold node in I;lia|split;reflexivity].
    + intros z Z P Hard _.
      exact (confirmed_packet _ c _ Z (RetainPacket _ _ _ C P M) Kind T Hard).
  - apply (keep_handler _ _ _ _ _ _ _ C R);try reflexivity.
    constructor;[|constructor]. exact (confirmed_packet _ c _ C M Kind T
      (device_stable _ _ _ _ (replica_journal _ _ _ _ _ _ R) (block_open _ Wait))).
Qed.

Lemma retry_replica s pool goals c xs v m :
  coherent s -> replica s pool goals c xs v -> receiving c ->
  c_state c = phase_follower -> node (msg_from m) ->
  src_write_barrier_blocked (c_barrier c) = true ->
  handler_post s pool goals c v 0 (queue_reply c (retry c m)) (tick_reset empty_effects).
Proof.
  intros C R G F N Wait.
  apply (plain_handler _ _ _ _ _ _ _ xs);try reflexivity;[repeat split|exact C| |constructor].
  apply (defer_reply _ _ _ _ _ _ _ R F (block_wait _ G Wait)).
  - split;[change (msg_from m <> 0);unfold node in N;lia|split;reflexivity].
  - intros;exact I.
Qed.

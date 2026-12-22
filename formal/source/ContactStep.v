Require Export FollowerStep.
Local Opaque ids Quorum.

Theorem FollowReplica s pool goals c xs v m d q status :
  coherent s -> replica s pool goals c xs v -> receiving c ->
  certified s m -> node (msg_from m) -> leader_request m -> msg_term m = term c ->
  followed c m empty_effects d q status ->
  handler_post s pool goals c v 0 d q.
Proof.
  intros C R G Sent N Kind Epoch Path.
  unfold followed in Path;destruct (another_leader c m).
  { injection Path as -> -> ->;exact (no_action _ _ _ _ _ _ C R). }
  destruct (follow_replica _ _ _ _ _ _ m R G) as [Next [Mode [Same [F [Leader T]]]]].
  set (b := follower c m) in *. rewrite <-T in Epoch.
  apply (handler_shift _ _ _ _ _ _ _ _ _ Same).
  destruct Path as [_ P]. destruct (Nat.eqb_spec (msg_type m) rpc_probe) as [Probe|NP].
  - apply (ProbeReplica _ _ _ _ _ _ _ _ _ C Next Mode F Sent N Probe Epoch).
    destruct (src_write_barrier_blocked _);exact P.
  - destruct (src_write_barrier_blocked (c_barrier b)) eqn:Blocked.
    + injection P as -> ->. exact (retry_replica _ _ _ _ _ _ _ C Next Mode F N Blocked).
    + pose proof (block_open _ Blocked) as O.
      destruct (Nat.eqb_spec (msg_type m) rpc_append) as [Append|NA].
      * destruct P as [k [_ [Plan Effect]]].
        exact (AppendReplica _ _ _ _ _ _ _ _ _ _ _ C Next F O Sent Append Epoch Plan Effect).
      * destruct P as [snap [Data Effect]].
        exact (InstallReplica _ _ _ _ _ _ _ _ _ _ C Next F Leader O N Sent
          ltac:(unfold leader_request in Kind;tauto) Epoch Data Effect).
Qed.

Lemma pre_offer s pool goals c xs v m d q status :
  coherent s -> replica s pool goals c xs v -> pre_granted c m empty_effects d q status ->
  handler_post s pool goals c v 0 d q.
Proof.
  intros C R E. unfold pre_granted in E.
  destruct (orb _ _);[|destruct (Nat.leb _ _);[|destruct (fresh_log c m)]];
    injection E as -> -> ->;apply (keep_handler _ _ _ _ _ _ _ C R);try reflexivity;repeat constructor.
Qed.

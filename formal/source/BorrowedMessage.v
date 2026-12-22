Require Export BorrowedElection.
Local Opaque ids Quorum.

Lemma campaign_free c d q s : campaign_action c d q s -> independent q.
Proof.
  unfold campaign_action. destruct (Nat.eqb _ _);intro E;injection E as _ -> _;exact independent_empty.
Qed.

Lemma prelim_free c m d q status :
  pre_granted c m empty_effects d q status -> independent q.
Proof.
  unfold pre_granted. destruct (orb _ _);[intro E;injection E as _ -> _;exact independent_empty|].
  destruct (Nat.leb _ _);intro E;injection E as _ -> _.
  - apply independent_send;[exact independent_empty|reflexivity].
  - destruct (fresh_log _ _);[apply independent_send;[exact independent_empty|reflexivity]|exact independent_empty].
Qed.

Lemma grant_free c m d q :
  ballot_action c m empty_effects d q -> independent q.
Proof.
  unfold ballot_action,grant. destruct (votable _ _);[|intro E;injection E as _ ->;exact independent_empty].
  destruct (src_write_barrier_blocked _);intro E;injection E as _ ->;[exact independent_empty|].
  exact (independent_send _ (voted c (msg_from m)) independent_empty eq_refl).
Qed.

Lemma routed_buffers a c m d q status :
  retained c -> length (msg_batch m) <= opt_batch (c_opt c) ->
  routed a c m d q status -> buffers d q.
Proof.
  intros Log Size. destruct a;try contradiction;
    try solve [intro E;injection E as _ -> _;apply buffer_free;exact independent_empty].
  - intro E;injection E as _ -> _. apply buffer_free,independent_send;[exact independent_empty|reflexivity].
  - intros [Grant _];apply buffer_free;exact (grant_free _ _ _ _ Grant).
  - intros [Count _]. exact (count_buffers _ _ _ _ _ Log independent_empty Count).
  - intro Follow. exact (follow_buffers _ _ _ _ _ _ Size independent_empty Follow).
  - intros [[_ Response] _]. destruct (after_reply c m) as [w more].
    destruct Response as [_ [_ Sent]].
    eapply transmitted_buffers;[exact Sent|apply buffer_free;exact independent_empty].
  - intros [_ [-> _]]. apply buffer_free;exact independent_empty.
  - intro Pre;apply buffer_free;exact (prelim_free _ _ _ _ _ Pre).
  - unfold routed;cbn beta iota zeta;unfold pre_counted. destruct (campaign_trigger c m).
    + intro Launch. apply buffer_free;exact (campaign_free _ _ _ _ Launch).
    + intro E;injection E as _ -> _;apply buffer_free;exact independent_empty.
Qed.

Theorem MessageLifetimes c m d q status :
  retained c -> message_action c m d q status -> buffers d q.
Proof.
  intros Log [[_ E]|[Env [_ Route]]].
  - injection E as _ -> _. apply buffer_free;exact independent_empty.
  - eapply routed_buffers;[| |exact Route].
    + unfold enter. destruct (higher _ _);[now apply (same_storage c)|exact Log].
    + rewrite (proj1 (enter_same c m));exact (rpc_size _ _ Env).
Qed.

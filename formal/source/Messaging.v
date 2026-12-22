Require Export Noop.
Local Opaque ids Quorum.

Theorem MessageReplica s pool goals c xs v m d q status :
  coherent s -> replica s pool goals c xs v -> open_gate c ->
  authentic s pool -> (envelope m (c_opt c) -> In m pool) ->
  message_action c m d q status -> handler_post s pool goals c v 0 d q.
Proof.
  intros C R O Auth Sent [[Invalid E]|[Valid [Guard Route]]].
  { injection E as -> -> ->. exact (no_action _ _ _ _ _ _ C R). }
  pose proof (Sent Valid) as Mem.
  pose proof (sent_packet _ _ _ Auth Mem) as Proof.
  destruct (IncomingTerm _ _ _ _ _ _ _ R O Valid) as [Next Gate].
  pose proof (enter_same c m) as Same.
  assert (Env : envelope m (c_opt (enter c m))) by (rewrite (proj1 Same);exact Valid).
  destruct Guard as [Role Term].
  destruct (route c m);try contradiction.
  1-3: injection Route as -> -> ->;apply (handler_shift _ _ _ _ _ _ _ _ _ Same);
    exact (no_action _ _ _ _ _ _ C Next).
  - injection Route as -> -> ->. apply (handler_shift _ _ _ _ _ _ _ _ _ Same).
    apply (keep_handler _ _ _ _ _ _ _ C Next);try reflexivity;repeat constructor.
  - apply (handler_shift _ _ _ _ _ _ _ _ _ Same).
    exact (VoteReplica _ _ _ _ _ _ _ _ _ C Next Gate (proj2 Role) Proof Env
      (proj1 Role) Term (proj1 Route)).
  - destruct Term as [Eq T];rewrite Eq in Role,Route.
    exact (CountReply _ _ _ _ _ _ _ _ _ C R O (proj2 Role) Proof Valid
      (proj1 Role) T (proj1 Route)).
  - apply (handler_shift _ _ _ _ _ _ _ _ _ Same).
    exact (FollowReplica _ _ _ _ _ _ _ _ _ _ C Next Gate Proof (rpc_sender _ _ Env)
      (proj1 Role) Term Route).
  - destruct Term as [Eq T];rewrite Eq in Role,Route.
    exact (ReplyReplica _ _ _ _ _ _ _ _ _ C R (proj2 Role) Valid T Mem (proj1 Route)).
  - destruct Term as [Eq T];rewrite Eq in Role,Route. destruct Route as [E [-> _]].
    exact (ConfirmReplica _ _ _ _ _ _ _ _ C R (proj2 Role) Proof (rpc_to _ _ Valid) (proj1 Role) E).
  - rewrite Term in Route. exact (pre_offer _ _ _ _ _ _ _ _ _ _ C R Route).
  - rewrite Term in Role,Route. exact (PreVoteReplica _ _ _ _ _ _ _ _ _ _ C R (proj2 Role) Route).
Qed.

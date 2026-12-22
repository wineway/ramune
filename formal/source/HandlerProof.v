Require Export SnapshotRelease.
Local Opaque ids Quorum.

(* Only packets accepted by the envelope check require a witness. Failed
   I/O and stale completions need no fictitious durable receipt. *)
Definition supplied c pool e :=
  match e with
  | OnMessage m => envelope m (c_opt c) -> In m pool
  | OnReconfigure change => word (change_voters change)
  | _ => True
  end.
Lemma supplied_range s c pool e :
  authentic s pool -> supplied c pool e -> input_range c e.
Proof.
  intros A Source. destruct e;try exact I;try exact Source. exact (PacketRange _ _ _ _ A Source).
Qed.

Theorem ReleaseReplica s pool goals c xs v t d q :
  coherent s -> replica s pool goals c xs v -> settled v ->
  classify c t = Exclusive -> In t (reached v) -> release_action c empty_effects d q ->
  handler_post s pool goals c (notify v t) 0 d q.
Proof.
  intros C R Ready Kind Stored Act.
  destruct (proj2 (escrow_known _ _ _ (replica_escrow _ _ _ _ _ _ R) (proj1 (exclusive_tag _ _ Kind)))).
  - exact (VoteNotification _ _ _ _ _ _ _ _ _ C R Ready Kind Stored H Act).
  - exact (TailNotification _ _ _ _ _ _ _ _ _ C R Ready Kind Stored H Act).
  - exact (RestoreNotification _ _ _ _ _ _ _ _ _ C R Ready Kind Stored H Act).
  - exact (CheckpointNotification _ _ _ _ _ _ _ _ _ C R Ready Kind Stored H Act).
Qed.

Definition handler_result s pool goals c v e d q status :=
  success_event s pool goals c v e d q status \/
    d = set_c_state c phase_failed /\ q = empty_effects /\ status = status_failed /\
    exists w, e = OnPersisted w /\ done_success w = false /\ classify c (done_id w) <> Stale.

Theorem PersistReplica s pool goals c xs v w d q status :
  coherent s -> replica s pool goals c xs v -> settled v ->
  callback_allowed c v (OnPersisted w) -> persistence c (done_id w) (done_success w) d q status ->
  handler_result s pool goals c v (OnPersisted w) d q status.
Proof.
  intros C R Ready Stored Act.
  unfold handler_result,success_event,persistence in *.
  cbn [goals_after completed_at callback_allowed receive_completion] in *.
  destruct (classify c (done_id w)) eqn:Kind.
  - inversion Act;subst d q status. destruct (done_success w);
      left;exact (no_action _ _ _ _ _ _ C R).
  - destruct (done_success w) eqn:OK.
    + left;exact (ReleaseReplica _ _ _ _ _ _ _ _ _ C R Ready Kind Stored (proj2 Act)).
    + inversion Act;subst d q status. right;do 3 (split;[reflexivity|]).
      exists w;split;[reflexivity|split;[exact OK|congruence]].
  - destruct (done_success w) eqn:OK.
    + left;exact (AppendNotification _ _ _ _ _ _ _ _ _ C R Ready Kind Stored (proj2 Act)).
    + inversion Act;subst d q status. right;do 3 (split;[reflexivity|]).
      exists w;split;[reflexivity|split;[exact OK|congruence]].
Qed.

Theorem HandlerReplica s pool goals c xs v e d q status :
  coherent s -> replica s pool goals c xs v -> settled v -> callback_allowed c v e ->
  authentic s pool -> supplied c pool e -> startable c e ->
  event_action c e d q status -> handler_result s pool goals c v e d q status.
Proof.
  intros C R Ready Allowed Sent Origin Start Step.
  destruct e as [|ps|k| | | |g| |u|r|m|w];[left|left|left|left|left|left|left|left|left|left|left|].
  - destruct Step as [-> [-> _]]. exact (no_action _ _ _ _ _ _ C R).
  - exact (ProposalReplica _ _ _ _ _ _ _ _ _ _ C R (may_start _ _ Start eq_refl) Step).
  - exact (CompleteReplica _ _ _ _ _ _ k _ _ _ C R Step).
  - exact (PreElectionReplica _ _ _ _ _ _ _ _ _ C R (may_start _ _ Start eq_refl) Step).
  - exact (CampaignReplica _ _ _ _ _ _ _ _ _ C R Step).
  - exact (PulseReplica _ _ _ _ _ _ _ _ _ C R (may_start _ _ Start eq_refl) Step).
  - exact (EnrollReplica _ _ _ _ _ _ g _ _ _ C R Origin Step).
  - exact (OpenReadReplica _ _ _ _ _ _ _ _ _ C R (may_start _ _ Start eq_refl) Step).
  - exact (CheckpointReplica _ _ _ _ _ _ u _ _ _ C R Step).
  - exact (CancelReplica _ _ _ _ _ _ r _ _ _ C R Step).
  - exact (MessageReplica _ _ _ _ _ _ m _ _ _ C R (may_start _ _ Start eq_refl) Sent Origin Step).
  - exact (PersistReplica _ _ _ _ _ _ _ _ _ _ C R Ready Allowed Step).
Qed.

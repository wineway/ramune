Require Export Composition.
Local Opaque ids Quorum.

(* The per-step witness retains the whole chain of intermediate worlds.
   A longer execution can append observations but cannot replace them. *)
Inductive simulates setup gid g :
    list occurrence -> ensemble -> world -> list notification -> Prop :=
| start_proof :
    group_options setup gid g ->
    simulates setup gid g [] (initial_group setup) (beginning g) []
| step_proof actions before s events action next z trace :
    simulates setup gid g actions before s events ->
    takes before action next ->
    projected_step gid s action z next ->
    prefix_of events trace -> playback_of z (labels_of (actions ++ [action])) trace ->
    simulates setup gid g (actions ++ [action]) next z trace.

Lemma now_related setup gid g actions cluster s events :
  simulates setup gid g actions cluster s events ->
  related_group gid s cluster /\ playback_of s (labels_of actions) events.
Proof.
  intros Proof;destruct Proof.
  - exact (proj2 (InitializeGroup _ _ _ H)).
  - split;[exact (verified_state _ _ _ _ _ H0)|assumption].
Qed.

Lemma next_recorded gid s action z next actions events :
  coherent s -> projected_step gid s action z next ->
  playback_of s (labels_of actions) events ->
  exists trace, prefix_of events trace /\ playback_of z (labels_of (actions ++ [action])) trace.
Proof.
  intros C [_ N By Dec _ _ [ys All]] Old.
  destruct (playback_step _ _ _ _ C (changed _ _ _ By) (record_steps _ _ _ _ Dec) Old) as [announced [First Recorded]].
  destruct (RecordNotices _ _ _ _ _ _ Recorded N All) as [trace [More Final]].
  exists trace;split;[exact (prefix_extend _ _ _ First More)|].
  rewrite next_labels. now destruct action.
Qed.

Theorem ExecutionRefinement setup gid g actions cluster :
  group_options setup gid g -> execution setup actions cluster ->
  exists s events, simulates setup gid g actions cluster s events.
Proof.
  intros Boot Run. induction Run as [|actions before action next Earlier IH Step].
  - exists (beginning g),[];now constructor.
  - destruct IH as [s [events Proof]].
    destruct (now_related _ _ _ _ _ _ _ Proof) as [Related Old].
    destruct (ComposeStep _ _ _ _ _ Related Step) as [z Move].
    destruct (next_recorded _ _ _ _ _ _ _ (group_world _ _ _ Related) Move Old)
      as [trace [Prefix Play]].
    exists z,trace. exact (step_proof _ _ _ _ _ _ _ _ _ _ _ Proof Step Move Prefix Play).
Qed.

Theorem PrefixVerified setup gid g actions cluster s events :
  simulates setup gid g actions cluster s events ->
  execution setup actions cluster /\ Forall call_verified actions /\ genesis_mask s = g.
Proof.
  intro Proof. induction Proof as [Bootstrap|actions before s events action next z trace Old IH Step Move Prefix Play].
  - split;[constructor|]. split;[constructor|reflexivity].
  - destruct IH as [Run [All Genesis]].
    split;[exact (extend_group _ _ _ _ _ Run Step)|].
    split.
    + apply Forall_app;split;[exact All|]. constructor;[exact (verified_action _ _ _ _ _ Move)|constructor].
    + rewrite (growth_genesis _ _ (persists _ _ (changed _ _ _ (verified_change _ _ _ _ _ Move)))).
      exact Genesis.
Qed.

Require Export Coverage.
Local Opaque ids Quorum tip electorate antecedent.

Record read_mark := opening_at { proof_decision : certificate; marked : nat; shape_at : nat }.
Definition reported m voters k :=
  observation (proof_decision m) (marked m) (shape_at m) voters k.
Definition began (s : scene) m :=
  marked m <= moment s /\ TReady s (reported m [] 0).
Definition during (s : scene) m n :=
  exists i, marked m <= i <= moment s /\
    point_term (path_of s i n) = period (custodian (proof_decision m)).
Definition evidence_read (s : scene) m voters k :=
  began s m /\
  Quorum (electorate s (custodian (proof_decision m)) (shape_at m)) voters = true /\
  (forall n, In n voters -> during s m n) /\ position (proof_decision m) <= k.
Definition successful_read s r :=
  TReady s r /\ TConfirmed s r /\
  forall d, In d (decisions s) -> decision_time d < invoked r ->
    position d <= observed_index r /\ TSame s (custodian d) (Treader s r) (position d).

Lemma new_mark s d :
  registry s -> In d (decisions s) -> cutoff s (custodian d) (position d) ->
  began (pause s s) (opening_at d (S (moment s)) (tip s (custodian d))).
Proof.
  intros R D Prior. pose proof (all_direct _ R _ D) as Facts.
  destruct (decision_bounds _ _ Facts) as [Current [Bound Tip]].
  split;[apply le_n|]. split;[exact D|]. split.
  - change (decision_time d < S (moment s)).
    pose proof (commit_times _ _ _ (backed_by_media _ R) _ D);lia.
  - split;[exact (conj (Nat.le_trans _ _ _ Bound Tip) (le_n _))|].
    split;[exact (preceding_gate _ _ _ R (decision_owner _ _ Facts) Current Prior)|].
    intros q Q [Eq _]. exact (Prior _ Q Eq).
Qed.

Lemma earlier_mark s z m : registry s -> onward s z -> began s m -> began z m.
Proof.
  intros R P [Time [D [T [[Size High] [Low Prior]]]]].
  pose proof (extended _ _ P) as G.
  pose proof (decision_owner _ _ (all_direct _ R _ D)) as A.
  destruct m as [d i k]. unfold Treader,Tbarrier,reported in *.
  cbn [barrier_decision proof_decision marked shape_at invoked highest] in *.
  split;[change (i <= moment z);pose proof (later _ _ P);lia|].
  unfold TReady,Treader,Tbarrier,reported.
  cbn [barrier_decision proof_decision marked shape_at invoked highest].
  split;[exact (growth_decisions _ _ G _ D)|]. split;[exact T|]. split.
  - pose proof (longer_tip _ _ _ G A);lia.
  - rewrite (proj1 (proj2 (config_stable _ _ _ _ G A High))).
    split;[exact Low|]. intros q Q [Owner Old]. apply (Prior q);[|auto].
    destruct (later_decision _ _ P q Q);[auto|lia].
Qed.
Lemma already_confirmed s z m n : onward s z -> during s m n -> during z m n.
Proof.
  intros P [i [[Low High] Term]]. exists i.
  rewrite (preserved_media _ _ P _ High). pose proof (later _ _ P);split;[lia|exact Term].
Qed.

Lemma earlier_read s z m voters k :
  registry s -> onward s z -> evidence_read s m voters k -> evidence_read z m voters k.
Proof.
  intros R P [Start [Enough [Signed Index]]]. split;[exact (earlier_mark _ _ _ R P Start)|].
  destruct Start as [_ [D [_ [[_ High] _]]]]. pose proof (decision_owner _ _ (all_direct _ R _ D)) as A.
  pose proof (proj1 (proj2 (proj2 (config_stable _ _ _ _ (extended _ _ P) A High)))) as F.
  split;[unfold Treader,reported in F;cbn [barrier_decision highest] in F;
    rewrite F;exact Enough|].
  split;[intros n N;exact (already_confirmed _ _ _ _ P (Signed _ N))|exact Index].
Qed.

Theorem ReadProjection s m voters k :
  registry s -> evidence_read s m voters k -> successful_read s (reported m voters k).
Proof.
  intros R [[_ Ready] [QuorumOK [Replies Enough]]].
  assert (Confirmed : TConfirmed s (reported m voters k)).
  { split;[exact QuorumOK|]. split.
    - intros c C [New Early]. exact (ConfirmationSeparation s (path_of s) (moment s)
        voters (marked m) (period (custodian (proof_decision m))) (arrivals _ R)
        (backed_by_media _ R) Replies c C New Early).
    - split;[apply Nat.le_0_l|exact Enough]. }
  split;[exact Ready|]. split;[exact Confirmed|].
  exact (LinearizableBarrier s (reported m voters k) (registered _ R) (proj2 (proj2 (RegistryProjection _ R)) _) Ready Confirmed).
Qed.

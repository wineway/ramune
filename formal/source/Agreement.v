Require Export Consensus.
Local Opaque ids tip inherited who electorate antecedent.

Theorem SameTerm h a b :
  laws h -> In a (elections h) -> In b (elections h) -> period a = period b -> a = b.
Proof. intros H A B E. exact (proj2 (ElectionSafety h H (period b)) a A b B (conj E eq_refl)). Qed.

Theorem LogMatching h a b k :
  laws h -> In a (elections h) -> In b (elections h) ->
  1 <= k <= tip h a -> k <= tip h b ->
  period (who h a k) = period (who h b k) -> TSame h a b k.
Proof.
  intros H A B K L E. pose proof (known_origins _ H) as O.
  destruct (origin h a k O A K) as [X [AX _]].
  destruct (origin h b k O B ltac:(lia)) as [Y [BY _]].
  rewrite (SameTerm _ _ _ H X Y E) in AX.
  exact (same_transitive _ _ _ _ _ AX (same_sym _ _ _ _ BY)).
Qed.

Theorem NoConflictingLeader h d w :
  laws h -> In d (decisions h) -> In w (elections h) ->
  TDT h d <= period w -> THas h w d.
Proof.
  intros H D W B. pose proof (known_origins _ H) as O.
  pose proof (proj1 (end_bound _ _ (endpoints _ O) D)) as C.
  destruct (Nat.eq_dec (TDT h d) (period w)) as [E|Different].
  - rewrite <-(SameTerm _ _ _ H C W E). now apply owner_has.
  - exact (proj2 (proj1 (ElectionSafety _ H _) w W eq_refl d D ltac:(lia))).
Qed.

Theorem CommittedPrefixes h d f :
  laws h -> In d (decisions h) -> In f (decisions h) ->
  position d <= position f -> TSame h (custodian d) (custodian f) (position d).
Proof.
  intros H D F L. pose proof (known_origins _ H) as O.
  set (t := S (TDT h d + TDT h f)).
  assert (P : earlier h t) by (intros r _;exact (ElectionSafety _ H r)).
  pose proof (decision_chain h t d f O P D F ltac:(unfold t;lia) ltac:(unfold t;lia) L) as Cert.
  apply same_sym. exact (common _ _ _ O (proj1 (end_bound _ _ (endpoints _ O) F)) D Cert).
Qed.

Theorem StateMachineSafety h d f a b k :
  laws h -> In d (decisions h) -> In f (decisions h) ->
  TObserve h a k d -> TObserve h b k f -> TSame h a b k.
Proof.
  intros H D F [I X] [J Y].
  assert (Both : TSame h (custodian d) (custodian f) k).
  { destruct (le_dec (position d) (position f)) as [L|L].
    - exact (same_down _ _ _ _ _ (CommittedPrefixes _ _ _ H D F L) I).
    - apply same_sym. exact (same_down _ _ _ _ _ (CommittedPrefixes _ _ _ H F D ltac:(lia)) J). }
  exact (same_transitive _ _ _ _ _ X (same_transitive _ _ _ _ _ Both (same_sym _ _ _ _ Y))).
Qed.

Theorem AgreedEntryBytes h d f a b k :
  THistoryInputs h -> exact_history h ->
  In d (decisions h) -> In f (decisions h) -> In a (elections h) -> In b (elections h) ->
  TObserve h a k d -> TObserve h b k f ->
  forall i, 1 <= i <= k -> command_at h a i = command_at h b i.
Proof.
  intros H Contents D F A B X Y. exact (same_bytes _ _ _ _ Contents A B
    (StateMachineSafety _ _ _ _ _ _ (input_laws _ H) D F X Y)).
Qed.

(* A successful barrier excludes any earlier higher winner. The invocation
   precedes confirmation even when it does not precede later commits. *)
Lemma older_position h r d :
  laws h -> TReady h r -> In d (decisions h) ->
  TDT h d <= Tepoch h r -> decision_time d < invoked r -> position d <= Tbarrier h r.
Proof.
  intros H [Q [_ [_ [_ Last]]]] D T Early.
  pose proof (end_bound _ _ (endpoints _ (known_origins _ H)) D) as [A _].
  pose proof (end_bound _ _ (endpoints _ (known_origins _ H)) Q) as [B [J _]].
  unfold Tepoch in T. destruct (Nat.eq_dec (TDT h d) (TDT h (barrier_decision r))) as [Eq|Less].
  - apply Last;[exact D|split;[exact (SameTerm _ _ _ H A B Eq)|auto]].
  - pose proof (proj1 (proj1 (ElectionSafety _ H _) _ B eq_refl _ D ltac:(unfold TDT in *;lia))). unfold Tbarrier;lia.
Qed.

Lemma reader_overlap h r c :
  laws h -> TReady h r -> In c (elections h) -> TNewer h r c ->
  antecedent h c (inherited h c) <= Tbarrier h r ->
  in_family (TDest h (Treader h r) (Tbarrier h r)) (TEF h c) /\
  in_family (TDest h (Treader h r) (Tbarrier h r)) (TReadFamily h r).
Proof.
  intros H [Q [_ [[Size Tip] [R _]]]] C [High _] Prior.
  pose proof (known_origins _ H) as O. pose proof (proj1 (end_bound _ _ (endpoints _ O) Q)) as Reader.
  destruct (proj1 (ElectionSafety _ H _) _ C eq_refl _ Q High) as [Below Held].
  split.
  - change (in_family (TDest h (custodian (barrier_decision r)) (position (barrier_decision r))) (TEF h c)).
    rewrite (shared_destination _ _ _ _ (owner_has _ _ O Q) Held).
    pose proof (tail_bound _ _ (shape _ O) C).
    exact ((proj1 (proj2 (families _ H c C (inherited h c) ltac:(lia)))) _ (conj Prior Below)).
  - exact ((proj1 (proj2 (families _ H (Treader h r) Reader (highest r)
      ltac:(lia)))) _ (conj R Size)).
Qed.
Lemma no_earlier_winner h r :
  laws h -> TTiming h r -> TReady h r -> TConfirmed h r ->
  forall c, In c (elections h) -> ~ TNewer h r c.
Proof.
  intros H [_ [Timed Prior]] Ready [Q [Disjoint _]] c.
  induction c as [c Smaller] using (well_founded_induction (well_founded_ltof key (elected_at h))).
  intros C High. pose proof (proj2 High) as Early. unfold TEarly in Early.
  assert (Before : antecedent h c (inherited h c) <= Tbarrier h r).
  { destruct (le_dec (antecedent h c (inherited h c)) (Tbarrier h r));[auto|].
    destruct (Prior _ C ltac:(lia)) as [d [D [_ [_ [Min Time]]]]].
    pose proof (proj1 (end_bound _ _ (endpoints _ (known_origins _ H)) D)) as W.
    pose proof (proj2 (Timed _ D)).
    assert (Old : TDT h d <= Tepoch h r).
    { destruct (le_dec (TDT h d) (Tepoch h r));[auto|].
      exfalso. apply (Smaller (custodian d) ltac:(unfold ltof;lia) W).
      unfold TNewer,TEarly. split;[unfold TDT in *;lia|lia]. }
    pose proof (older_position _ _ _ H Ready D Old ltac:(lia)). lia. }
  destruct (reader_overlap h r c H Ready C High Before) as [V R].
  destruct (AdjacentQuorums _ _ _ _ _ _ _ _ R V Q (proj1 (ballots _ H _ C))) as [i [A B]].
  pose proof (Disjoint _ C High) as None. rewrite equal_ids in None.
  apply (proj1 (None i)). rewrite intersection_in;auto.
Qed.

Theorem LinearizableBarrier h r :
  laws h -> TTiming h r -> TReady h r -> TConfirmed h r ->
  forall d, In d (decisions h) -> decision_time d < invoked r ->
    position d <= observed_index r /\ TSame h (custodian d) (Treader h r) (position d).
Proof.
  intros H Timed Ready Confirmed d D Time.
  pose proof (proj1 (end_bound _ _ (endpoints _ (known_origins _ H)) D)) as A.
  pose proof (proj2 (proj1 (proj2 Timed) _ D)) as C.
  assert (Old : TDT h d <= Tepoch h r).
  { destruct (le_dec (TDT h d) (Tepoch h r));[auto|].
    exfalso. apply (no_earlier_winner _ _ H Timed Ready Confirmed _ A).
    unfold TNewer,TEarly,TDT in *;lia. }
  pose proof (older_position _ _ _ H Ready D Old Time) as L.
  split;[pose proof (proj2 (proj2 (proj2 Confirmed)));lia|].
  exact (CommittedPrefixes _ _ _ H D (proj1 Ready) L).
Qed.

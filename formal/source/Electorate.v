Require Export Adjacent.
Local Opaque ids tip inherited who electorate antecedent.

Lemma shared_destination h c a d :
  THas h c d -> THas h a d -> TDest h c (position d) = TDest h a (position d).
Proof. intros [_ X] [_ Y]. unfold TDest. now rewrite X,Y. Qed.

Lemma vote_family h c i :
  laws h -> In c (elections h) -> i <= inherited h c ->
  (forall d, In d (decisions h) -> TInVote h c d -> TDT h d < period c -> position d <= i) ->
  in_family (TDest h c i) (TEF h c).
Proof.
  intros H C I Floor.
  pose proof (tail_bound _ _ (shape _ (known_origins _ H)) C) as T.
  destruct (families _ H c C (inherited h c) ltac:(lia)) as [_ [F _]].
  apply F. split;[|auto].
  destruct (le_dec (antecedent h c (inherited h c)) i);[auto|].
  destruct (election_gate _ H _ C ltac:(lia)) as [d [D [V [L A]]]].
  specialize (Floor _ D V L);lia.
Qed.
Lemma commit_family h q i :
  laws h -> In q (decisions h) -> i <= position q ->
  (forall d, In d (decisions h) -> TDT h d <= TDT h q -> position d < position q -> position d <= i) ->
  in_family (TDest h (custodian q) i) (TCF h q).
Proof.
  intros H Q I Floor.
  destruct (end_bound _ _ (endpoints _ (known_origins _ H)) Q) as [C [_ [K T]]].
  destruct (families _ H _ C (ceiling_at q) ltac:(lia)) as [_ [F _]].
  apply F. split;[|lia].
  destruct (le_dec (antecedent h (custodian q) (ceiling_at q)) i);[auto|].
  destruct (commit_gate _ H _ Q ltac:(lia)) as [d [D [_ [L [B A]]]]].
  specialize (Floor _ D L B);lia.
Qed.

Theorem UniqueBallot h a b :
  laws h -> In a (elections h) -> In b (elections h) ->
  period a = period b -> complete h a -> complete h b -> a = b.
Proof.
  intros H A B Term CA CB.
  destruct (last_cut h (period a) (inherited h a)) as [i [I [Selected Max]]].
  assert (Eq : i <= inherited h b /\ TDest h a i = TDest h b i).
  { destruct Selected as [->|[d [D [T <-]]]].
    - split;[apply Nat.le_0_l|reflexivity].
    - destruct (CB d D ltac:(lia)) as [Below Copy].
      split;[exact Below|]. apply shared_destination;[exact (proj2 (CA _ D T))|exact Copy]. }
  destruct Eq as [J Dest].
  assert (FA : in_family (TDest h a i) (TEF h a)).
  { apply (vote_family _ _ _ H A I). intros d D [Bound _] Old. now apply Max. }
  assert (FB : in_family (TDest h a i) (TEF h b)).
  { rewrite Dest. apply (vote_family _ _ _ H B J). intros d D _ Old.
    apply Max;[exact D|lia|exact (proj1 (CA _ D ltac:(lia)))]. }
  destruct (ballots _ H a A) as [VA BallotA], (ballots _ H b B) as [VB BallotB].
  destruct (AdjacentQuorums _ _ _ _ _ _ _ _ FA FB VA VB) as [n [X Y]].
  pose proof (proj1 (BallotA n X)). pose proof (proj1 (BallotB n Y)). congruence.
Qed.

Definition first_gap h c q :=
  TDT h q < period c /\ ~ TInVote h c q /\
  forall d, In d (decisions h) -> TDT h d < period c -> position d < position q -> TInVote h c d.

Theorem FirstGapElectorate h c q :
  laws h -> earlier h (period c) -> In c (elections h) -> In q (decisions h) ->
  first_gap h c q -> exists n, In n (supporters h c) /\ In n (signers q).
Proof.
  intros H P C Q [Old [Missing Prev]].
  pose proof (known_origins _ H) as O. pose proof (end_bound _ _ (endpoints _ O) Q) as Bound.
  destruct (last_cut h (period c) (position q - 1)) as [i [I [Selected Max]]].
  assert (Cover : i <= inherited h c /\ TDest h c i = TDest h (custodian q) i).
  { destruct Selected as [->|[d [D [T <-]]]].
    - split;[apply Nat.le_0_l|reflexivity].
    - destruct (Prev d D T ltac:(lia)) as [Below Copy].
      split;[exact Below|]. apply shared_destination;[exact Copy|].
      exact (decision_chain _ _ _ _ O P D Q T Old ltac:(lia)). }
  destruct Cover as [K Dest].
  assert (V : in_family (TDest h c i) (TEF h c)).
  { apply (vote_family _ _ _ H C K). intros d D Has T. apply Max;try assumption.
    destruct (le_dec (position q) (position d)) as [After|Before];[|lia].
    exfalso. exact (Missing (earlier_included _ _ _ _ _ O P C Q D Old T After Has)). }
  assert (W : in_family (TDest h c i) (TCF h q)).
  { rewrite Dest. apply (commit_family h q i H Q ltac:(lia)). intros d D T L.
    apply Max;auto;lia. }
  exact (AdjacentQuorums _ _ _ _ _ _ _ _ V W (proj1 (ballots _ H c C)) (durable_votes _ H q Q)).
Qed.

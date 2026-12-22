Require Export Electorate.
Local Opaque ids tip inherited who electorate antecedent.

Lemma fresh_spec t k u j :
  Certificates_Fresh t k u j = true <-> u < t \/ u = t /\ j <= k.
Proof.
  unfold Certificates_Fresh. rewrite orb_true_iff,andb_true_iff,Nat.ltb_lt,Nat.eqb_eq,Nat.leb_le.
  intuition lia.
Qed.
Lemma fresh_trans t k u j v i :
  Certificates_Fresh t k u j = true -> Certificates_Fresh u j v i = true ->
  Certificates_Fresh t k v i = true.
Proof. rewrite !fresh_spec;lia. Qed.

Lemma fresh_enough h c d :
  origins h -> earlier h (period c) -> In c (elections h) -> In d (decisions h) ->
  TDT h d < period c ->
  Certificates_Fresh (TLast h c) (inherited h c) (TDT h d) (position d) = true ->
  TInVote h c d.
Proof.
  intros H P C D T Fresh. apply fresh_spec in Fresh.
  destruct (end_bound _ _ (endpoints _ H) D) as [Owner [Tail _]].
  unfold TLast in Fresh. destruct (Nat.eqb_spec (inherited h c) 0);[lia|].
  destruct (copied _ H c C (inherited h c) ltac:(lia)) as [Author [Old [Born Common]]].
  set (a := who h c (inherited h c)) in *.
  assert (Cover : position d <= inherited h c /\ THas h a d).
  { destruct Fresh as [Past|[Same Enough]].
    - destruct (prior_complete _ _ _ P Author Old _ D Past);split;auto;lia.
    - assert (Eq : a = custodian d) by (apply (proj2 (P _ Old));auto).
      rewrite Eq. split;[exact Enough|now apply owner_has]. }
  destruct Cover as [Size Has]. split;[exact Size|].
  exact (inherit _ _ _ _ _ (endpoints _ H) D Common Size Has).
Qed.

Lemma preceding_voter h c d n :
  laws h -> earlier h (period c) -> In c (elections h) -> In d (decisions h) ->
  TDT h d < period c ->
  (forall w, In w (elections h) -> TBefore h w c -> complete h w) ->
  In n (supporters h c) -> In n (signers d) ->
  Certificates_Fresh (TLast h c) (inherited h c) (TDT h d) (position d) = true.
Proof.
  intros H P C D T Prior V A.
  pose proof (known_origins _ H) as O.
  pose proof (proj1 (end_bound _ _ (endpoints _ O) D)) as Owner.
  destruct (proj2 (ballots _ H c C) n V) as [_ [_ [_ Valid]]].
  apply (fresh_trans _ _ _ _ _ _ Valid).
  destruct (media_rule _ H d D c C n (conj V A) T) as [F|[w [W [Between [B Missing]]]]];[exact F|].
  exfalso. apply Missing. destruct (Nat.eq_dec (TDT h d) (period w)) as [Same|Other].
  - assert (Eq : w = custodian d) by (apply (proj2 (P _ T));auto).
    rewrite Eq. now apply owner_has.
  - exact (proj2 (Prior w W B d D ltac:(lia))).
Qed.

Lemma vote_dec h c d : {TInVote h c d} + {~TInVote h c d}.
Proof.
  unfold TInVote,THas.
  destruct (le_dec (position d) (inherited h c)), (le_dec (position d) (tip h c)),
    (key_eq_dec (who h c (position d)) (custodian d));tauto.
Qed.

Theorem CompleteByOrder h c :
  laws h -> earlier h (period c) -> In c (elections h) ->
  (forall w, In w (elections h) -> TBefore h w c -> complete h w) ->
  complete h c.
Proof.
  intros H P C Earlier d.
  induction d as [d IH] using (well_founded_induction (well_founded_ltof certificate position)).
  intros D Old. destruct (vote_dec h c d) as [Done|Gap];[exact Done|].
  assert (First : first_gap h c d).
  { split;[exact Old|]. split;[exact Gap|]. intros f F T L. exact (IH f L F T). }
  destruct (FirstGapElectorate _ _ _ H P C D First) as [n [V A]].
  exact (fresh_enough _ _ _ (known_origins _ H) P C D Old
      (preceding_voter _ _ _ _ H P C D Old Earlier V A)).
Qed.

Theorem ElectionSafety h : laws h -> forall t, TConsensus h t.
Proof.
  intros H t. induction t as [t IH] using lt_wf_ind.
  assert (Winners : forall c, In c (elections h) -> period c = t -> complete h c).
  { intro c. induction c as [c Smaller] using
      (well_founded_induction (well_founded_ltof key (elected_at h))).
    intros C Config. apply CompleteByOrder;[exact H|now rewrite Config|exact C|].
    intros w W [Old|[Same Earlier]].
    - exact (prior_complete h t _ IH W ltac:(lia)).
    - exact (Smaller w Earlier W ltac:(lia)). }
  split.
  - intros c C T d D Old. exact (Winners _ C T _ D ltac:(lia)).
  - intros a A b B [TA TB]. exact (UniqueBallot _ _ _ H A B ltac:(lia) (Winners _ A TA) (Winners _ B TB)).
Qed.

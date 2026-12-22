Require Export Origins.
Local Opaque ids cfg_position antecedent electorate successor_at tip inherited who.

Lemma set_same s : set_eq s s = true.
Proof. rewrite equal_ids. tauto. Qed.
Lemma set_back x y : set_eq x y = true -> set_eq y x = true.
Proof. rewrite !equal_ids. firstorder. Qed.
Lemma set_join x y z : set_eq x y = true -> set_eq y z = true -> set_eq x z = true.
Proof. rewrite !equal_ids. firstorder. Qed.
Lemma family_contains s f : In s f -> in_family s f.
Proof. intro H. exists s;split;[auto|apply set_same]. Qed.
Lemma change_family s t f : set_eq s t = true -> in_family t f -> in_family s f.
Proof. intros Eq [x [I E]]. exists x;split;[auto|eapply set_join;eauto]. Qed.
Lemma family_transfer s f g :
  family_eq f g = true -> in_family s g -> in_family s f.
Proof.
  unfold family_eq. rewrite andb_true_iff,!included_sets.
  intros [_ Copy] [x [I E]]. destruct (Copy _ I) as [y [Y Z]]. exists y;split;[auto|].
  rewrite equal_ids in *. firstorder.
Qed.

Record segment_info h c k : Prop := {
  segment_pos : cfg_position h c k <= k;
  segment_prev : antecedent h c k <= cfg_position h c k;
  segment_written : cfg_position h c k > 0 ->
    cfg_position h c (cfg_position h c k) = cfg_position h c k /\
    antecedent h c (cfg_position h c k) = antecedent h c k;
  segment_same : forall i, cfg_position h c k <= i <= k ->
    set_eq (TDest h c i) (TDest h c k) = true;
  segment_voter : forall i, antecedent h c k <= i <= k ->
    in_family (TDest h c i) (electorate h c k)
}.

Lemma initial_segment h c : TInitialFamily h c -> segment_info h c 0.
Proof.
  intros [C [P F]]. constructor.
  - lia.
  - lia.
  - intros;lia.
  - intros i I. replace i with 0 by lia. apply set_same.
  - intros i I. replace i with 0 by lia. apply (family_transfer _ _ _ F).
    apply family_contains;now left.
Qed.

Lemma next_segment h c k :
  segment_info h c k -> TRecord h c (S k) -> segment_info h c (S k).
Proof.
  intros [Pos Prev Written Same Voter].
  unfold TRecord. replace (S k - 1) with k by lia.
  destruct (Nat.eqb_spec (cfg_position h c (S k)) (S k)) as [New|Old].
  - intros [P [_ [F _]]]. constructor.
    + lia.
    + lia.
    + rewrite New;auto.
    + intros i I. replace i with (S k) by lia. apply set_same.
    + intros i I. apply (family_transfer _ _ _ F).
      destruct (Nat.eq_dec i (S k)) as [->|Smaller].
      * apply family_contains;now right;left.
      * apply (change_family _ _ _ (Same i ltac:(lia))). apply family_contains;now left.
  - intros [C [P [E F]]]. constructor.
    + lia.
    + lia.
    + rewrite C,P;auto.
    + intros i I. destruct (Nat.eq_dec i (S k)) as [->|Smaller];[apply set_same|].
      exact (set_join _ _ _ (Same i ltac:(lia)) (set_back _ _ E)).
    + intros i I. apply (family_transfer _ _ _ F). destruct (Nat.eq_dec i (S k)) as [->|Smaller].
      * apply (change_family _ _ _ E). apply Voter;lia.
      * apply Voter;lia.
Qed.

Theorem ConfigurationSegments h c k :
  TRecorded h -> In c (elections h) -> k <= tip h c -> segment_info h c k.
Proof.
  intros [_ [_ R]] C. destruct (R c C) as [Init Change].
  induction k;intro;[now apply initial_segment|apply next_segment;[apply IHk|apply Change];lia].
Qed.

Theorem RecordedFamilies h : TRecorded h -> TFamilies h.
Proof.
  intros R c C k [_ K].
  destruct (ConfigurationSegments _ _ _ R C K) as [P A W F V].
  split;[lia|]. split;[auto|intros;apply list_finite].
Qed.

Lemma publication_prior h c k d : TPublishedAt h c k d ->
  custodian d = c /\ ceiling_at d < k /\ antecedent h c k <= position d /\ position d < k.
Proof.
  intros [Owner [Cap Publish]]. unfold Voters_Published in Publish.
  cbn [forallb] in Publish. rewrite !andb_true_iff,Nat.leb_le,Nat.ltb_lt in Publish.
  tauto.
Qed.

Lemma source_record h c k : TRecorded h -> In c (elections h) ->
  1 <= k <= tip h c -> cfg_position h c k = k ->
  if inherited h c <? k then exists d, In d (decisions h) /\ TPublishedAt h c k d
  else cfg_position h (who h c k) k = k /\ antecedent h (who h c k) k = antecedent h c k.
Proof.
  intros [_ [_ R]] C K E. pose proof (proj2 (R _ C) _ K) as Rec.
  unfold TRecord in Rec. rewrite (proj2 (Nat.eqb_eq _ _) E) in Rec. tauto.
Qed.
Theorem AuthorEvidence h c k :
  origins h -> TRecorded h -> In c (elections h) -> k <= tip h c ->
  0 < antecedent h c k ->
  exists d, In d (decisions h) /\ THas h c d /\
    TDT h d <= period c /\ antecedent h c k <= position d /\
    position d <= k /\ ceiling_at d < k /\
    (k <= inherited h c -> TDT h d < period c).
Proof.
  intros O R C Top Positive.
  destruct (ConfigurationSegments _ _ _ R C Top) as [I J Written _ _].
  set (i := cfg_position h c k) in *.
  destruct (Written ltac:(lia)) as [Recorded Equal].
  destruct (origin h c i O C ltac:(lia)) as [Author [Copy [New Term]]].
  set (a := who h c i) in *.
  assert (Origin : cfg_position h a i = i /\ antecedent h a i = antecedent h c k).
  { pose proof (source_record h c i R C ltac:(lia) Recorded) as Rec.
    destruct (Nat.ltb_spec (inherited h c) i) as [Own|Old].
    - assert (Eq : a = c) by (unfold a;apply (born _ O);auto;lia). now rewrite Eq.
    - fold a in Rec. rewrite <-Equal. exact Rec. }
  destruct Origin as [Birth Prev].
  pose proof (source_record h a i R Author ltac:(unfold TSame in Copy;lia) Birth) as Action.
  rewrite (proj2 (Nat.ltb_lt _ _) New) in Action. destruct Action as [d [D Pub]].
  destruct (publication_prior _ _ _ _ Pub) as [Own [Earlier [Lower Upper]]].
  pose proof (owner_has _ _ O D) as Holds. rewrite Own in Holds.
  exists d. split;[exact D|]. split.
  - exact (inherit _ _ _ _ _ (endpoints _ O) D Copy ltac:(lia) Holds).
  - unfold TDT. rewrite Own. split;[exact Term|]. do 3 (split;[lia|]).
    intro. exact (proj1 (proj2 (copied _ O c C i ltac:(lia)))).
Qed.

Theorem RecordedGates h : origins h -> TRecorded h ->
  TElectionGate h /\ TCommitGate h.
Proof.
  intros O R. split.
  - intros c C Pos. pose proof (tail_bound _ _ (shape _ O) C) as Tip.
    destruct (AuthorEvidence h c _ O R C Tip Pos)
      as [d [D [Hold [_ [Low [High [_ Strict]]]]]]].
    exists d. split;[exact D|]. split;[now split|]. split;[apply Strict;auto|exact Low].
  - intros q Q Pos. destruct (end_bound _ _ (endpoints _ O) Q) as [C [Own [Size Tip]]].
    destruct (AuthorEvidence _ _ _ O R C Tip Pos) as [d [D [Hold [Term [Low [_ [Prior _]]]]]]].
    exists d. split;[exact D|]. split;[exact Hold|]. split;[exact Term|]. split;[|exact Low].
    destruct (Nat.eq_dec (TDT h d) (TDT h q)) as [Eq|Ne].
    + assert (Same : custodian d = custodian q).
      { destruct Hold as [I Key]. destruct (le_dec (position d) (inherited h (custodian q))) as [Old|New].
        - pose proof (proj1 (proj2 (copied _ O _ C (position d)
            ltac:(pose proof (end_bound _ _ (endpoints _ O) D);lia)))) as Older.
          unfold TDT in Eq. rewrite Key in Older;lia.
        - rewrite <-Key. apply (born _ O _ C);lia. }
      exact (proj1 (proj2 R) d D q Q (conj Same Prior)).
    + destruct Hold as [I Key].
      destruct (le_dec (position d) (inherited h (custodian q)));[lia|].
      rewrite (born _ O _ C (position d) ltac:(lia)) in Key. unfold TDT in Ne. congruence.
Qed.

Theorem HistoryProjection h : THistoryInputs h -> TLocalRules h /\ TRules h.
Proof.
  intro H. pose proof (past_inputs _ H) as O.
  destruct H as [S [B [R [E [D [Rec [Ballots Media]]]]]]].
  destruct (RecordedGates h O Rec) as [First Next].
  assert (Gate : TGate h).
  { split;[exact S|]. split;[exact B|]. split;[exact E|]. split;[now apply RecordedFamilies|].
    split;[exact First|]. split;[exact Next|]. split;[exact Ballots|]. now split. }
  split;[now split|split;[exact Gate|exact (copied _ O)]].
Qed.

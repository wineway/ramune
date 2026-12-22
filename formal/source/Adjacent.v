Require Export Segments.
Local Opaque ids tip inherited who.

Lemma voters_unique cfg s : In s (family cfg) -> NoDup s.
Proof.
  unfold family,Sets. destruct (empty _);cbn [In].
  - intros [<-|F];[apply ids_unique|contradiction].
  - intros [<-|[<-|F]];try apply ids_unique;contradiction.
Qed.

Lemma intersection_in n x y :
  In n (intersection x y) <-> In n x /\ In n y.
Proof. unfold intersection;now rewrite filter_In,contains_spec. Qed.

Lemma overlap_lists x y a b : NoDup x -> NoDup y -> set_eq x y = true ->
  Majority x a = true -> Majority y b = true ->
  exists n, In n a /\ In n b.
Proof.
  intros X Y Equal P Q. unfold Majority in P,Q. apply Nat.ltb_lt in P,Q.
  rewrite equal_ids in Equal.
  pose proof (Permutation_length (NoDup_Permutation X Y Equal)) as Length.
  destruct (existsb (contains b) a) eqn:Together.
  - rewrite existsb_exists in Together. destruct Together as [n [N Both]].
    exists n. now rewrite <- (contains_spec b n).
  - assert (ND : NoDup (intersection x a ++ intersection y b)).
    { apply NoDup_app;try now apply NoDup_filter.
      intros n A B. rewrite intersection_in in A,B.
      assert (existsb (contains b) a = true)
        by (apply existsb_exists;exists n;rewrite contains_spec;tauto).
      congruence. }
    assert (Inside : incl (intersection x a ++ intersection y b) x).
    { intros n I. rewrite in_app_iff,!intersection_in in I.
      destruct I as [[I _]|[I _]];[auto|now apply Equal]. }
    pose proof (NoDup_incl_length ND Inside) as Short. rewrite length_app in Short. lia.
Qed.

Theorem AdjacentQuorums h c i w j a b s :
  in_family s (electorate h c i) -> in_family s (electorate h w j) ->
  Quorum (electorate h c i) a = true -> Quorum (electorate h w j) b = true ->
  exists n, In n a /\ In n b.
Proof.
  intros [x [X SameX]] [y [Y SameY]] P Q.
  unfold Quorum in P,Q. rewrite forallb_forall in P,Q.
  exact (overlap_lists x y a b (voters_unique _ _ X) (voters_unique _ _ Y)
    (set_join _ _ _ (set_back _ _ SameX) SameY) (P x X) (Q y Y)).
Qed.

Record laws h : Prop := {
  known_origins : origins h;
  families : TFamilies h;
  election_gate : TElectionGate h;
  commit_gate : TCommitGate h;
  ballots : TBallots h;
  durable_votes : TDurableVotes h;
  media_rule : TMedia h
}.

Lemma rules_laws h : TRules h -> laws h.
Proof.
  intros [[S [B [E [F [G [C [V [Q M]]]]]]]] Copy].
  constructor;auto. now constructor.
Qed.
Lemma input_laws h : THistoryInputs h -> laws h.
Proof. intro H. exact (rules_laws _ (proj2 (HistoryProjection _ H))). Qed.

Definition earlier h t := forall r, r < t -> TConsensus h r.
Definition complete h c :=
  forall d, In d (decisions h) -> TDT h d < period c -> TInVote h c d.

Lemma prior_complete h t c :
  earlier h t -> In c (elections h) -> period c < t -> complete h c.
Proof. intros P C T. exact (proj1 (P _ T) c C eq_refl). Qed.

Lemma decision_chain h t d f :
  origins h -> earlier h t -> In d (decisions h) -> In f (decisions h) ->
  TDT h d < t -> TDT h f < t -> position d <= position f ->
  THas h (custodian f) d.
Proof.
  intros H P D F A B Size.
  destruct (end_bound _ _ (endpoints _ H) D) as [CD [Past _]].
  destruct (end_bound _ _ (endpoints _ H) F) as [CF _].
  destruct (Nat.lt_trichotomy (TDT h d) (TDT h f)) as [Less|[Same|Greater]].
  - exact (proj2 (prior_complete h t _ P CF B _ D Less)).
  - assert (E : custodian f = custodian d) by (apply (proj2 (P _ A));auto).
    rewrite E. now apply owner_has.
  - pose proof (proj1 (prior_complete h t _ P CD A _ F Greater)). lia.
Qed.

Lemma earlier_included h t c d f :
  origins h -> earlier h t -> In c (elections h) -> In d (decisions h) -> In f (decisions h) ->
  TDT h d < t -> TDT h f < t -> position d <= position f ->
  TInVote h c f -> TInVote h c d.
Proof.
  intros H P C D F A B Size [K V]. split;[lia|].
  exact (inherit _ _ _ _ _ (endpoints _ H) D (common _ _ _ H C F V) Size
    (decision_chain _ _ _ _ H P D F A B Size)).
Qed.

Definition cut_for h t endpos i :=
  i <= endpos /\
  (i=0 \/ exists d, In d (decisions h) /\ TDT h d < t /\ position d = i) /\
  forall d, In d (decisions h) -> TDT h d < t -> position d <= endpos -> position d <= i.

Lemma last_cut h t endpos : exists i, cut_for h t endpos i.
Proof.
  unfold cut_for. induction (decisions h) as [|d ds IH].
  - exists 0. split;[lia|]. split;[auto|intros;contradiction].
  - destruct IH as [i [I [Sel Max]]].
    assert (Old : i=0 \/ exists q, In q (d::ds) /\ TDT h q < t /\ position q = i).
    { destruct Sel as [A|[q [Q R]]];[auto|right;exists q;auto using in_cons]. }
    destruct (lt_dec (TDT h d) t), (le_dec (position d) endpos), (le_dec (position d) i);
      try (exists i;split;[exact I|];split;[exact Old|];intros q [<-|Q];[intros;lia|auto]).
    exists (position d). split;[auto|]. split;[right;exists d;auto using in_eq|].
    intros q [<-|Q] T J;[auto|]. specialize (Max q Q T J). lia.
Qed.

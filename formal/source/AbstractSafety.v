Require Export Applications.
Local Opaque ids Quorum tip.

Definition witnessed_view h v :=
  committed_size v = 0 \/
    In (exposed v) (decisions h) /\ committed_size v = position (exposed v) /\
    exposed_log v = log_keys h (custodian (exposed v)).

Lemma same_keys h a b k :
  TSame h a b k -> TRsmSameAt h (log_keys h a) (log_keys h b) k.
Proof.
  intros [_ [_ Eq]] i I. rewrite !who_keys. exact (Eq i I).
Qed.

Lemma commit_refines h pre post d :
  laws h -> witnessed_view h pre -> In d (decisions h) -> TAdvance h pre post d ->
  witnessed_view h post /\ TRsmCommit h pre post.
Proof.
  intros H Inv D [Larger [Owner [Log [Size Unchanged]]]].
  split.
  - right;rewrite Owner;auto.
  - split;[apply Nat.le_0_l|]. split;[lia|]. split;[|exact Unchanged].
    destruct Inv as [Blank|[Old [Top Data]]].
    + intros i I;lia.
    + rewrite Top,Log,Data. apply same_keys. apply CommittedPrefixes;auto;lia.
Qed.

Lemma observe_refines h pre post n a d k :
  laws h -> witnessed_view h pre -> In d (decisions h) -> TApply h pre post n a d k ->
  witnessed_view h post /\ TRsmObserve h pre post n.
Proof.
  intros H Inv D [Bound [Observe [Cursor [Views Eq]]]].
  injection Eq as Owner Size Log.
  split.
  - unfold witnessed_view;rewrite Owner,Size,Log;exact Inv.
  - unfold TRsmObserve. rewrite Cursor,Views,Size,Log.
    unfold update. rewrite Nat.eqb_refl.
    split;[lia|]. split.
    + destruct Inv as [Blank|[Old [Top Data]]].
      * intros i I;lia.
      * rewrite Data. apply same_keys.
        exact (StateMachineSafety _ _ _ _ _ _ H D Old Observe
          (owner_observes h (exposed pre) k (endpoints _ (known_origins _ H)) Old ltac:(lia))).
    + split;[reflexivity|]. intros m [_ Other].
      destruct (Nat.eqb_spec m n);[subst;exfalso;apply Other;now left|now split].
Qed.

Lemma abstract_step h pre post :
  laws h -> witnessed_view h pre ->
  (TNext h pre post \/ Tvars h post = Tvars h pre) ->
  witnessed_view h post /\ (TRsmNext h pre post \/ TRsmvars h post = TRsmvars h pre).
Proof.
  intros H Inv [[ [d [D Step]] | [n [N [a [A [d [D [k Step]]]]]]] ]|Stutter].
  - destruct (commit_refines _ _ _ _ H Inv D Step) as [Next Commit];auto.
    split;[exact Next|left;left;exact Commit].
  - destruct (observe_refines _ _ _ _ _ _ _ H Inv D Step) as [Next Seen].
    split;[exact Next|left;right;exists n;auto].
  - unfold Tvars in Stutter. injection Stutter as Owner Size Log Cursor Views.
    split;[unfold witnessed_view;now rewrite Owner,Size,Log|].
    right;unfold TRsmvars;now rewrite Size,Log,Cursor,Views.
Qed.

Theorem AbstractRefines h stream :
  laws h -> TSpec h stream -> TRsmSpec h stream.
Proof.
  intros H [[Empty [_ [_ Zero]]] Next].
  assert (Inv : forall i, witnessed_view h (stream i)).
  { intro i;induction i;[now left|exact (proj1 (abstract_step _ _ _ H IHi (Next i)))]. }
  split;[now split|]. intro i. exact (proj2 (abstract_step _ _ _ H (Inv i) (Next i))).
Qed.

Lemma safe_next h pre post :
  TRsmSafety h pre -> (TRsmNext h pre post \/ TRsmvars h post = TRsmvars h pre) ->
  TRsmSafety h post.
Proof.
  intros [_ Inv] Step. split;[apply Nat.le_0_l|].
  intros n N. destruct (Inv n N) as [Bound Same].
  destruct Step as [[[Natural [Larger [Prefix Equal]]]|[m [M [Top [View [Equal Still]]]]]]|Stutter].
  - injection Equal as Cursor Views. rewrite Cursor,Views. split;[lia|].
    intros i I;rewrite (Same i I);apply Prefix;lia.
  - injection Equal as Size Log. rewrite Size,Log.
    destruct (Nat.eq_dec n m) as [->|Other];[now split|].
    assert (Distinct : ~ In n [m]) by (cbn;intuition congruence).
    destruct (Still n (conj N Distinct)) as [Cursor Views].
    now rewrite Cursor,Views.
  - unfold TRsmvars in Stutter. injection Stutter as Size Log Cursor Views.
    now rewrite Size,Log,Cursor,Views.
Qed.
Theorem AbstractSafe h stream :
  TRsmSpec h stream -> forall i, TRsmSafety h (stream i).
Proof.
  intros [[Size Cursor] Next] i;induction i.
  - split;[apply Nat.le_0_l|]. intros n N;rewrite Size,(Cursor n N).
    split;[lia|intros j Bound;lia].
  - exact (safe_next _ _ _ IHi (Next i)).
Qed.

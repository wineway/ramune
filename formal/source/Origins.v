Require Export TraceSpec.
Local Opaque ids tip inherited who electorate.

(* The same eight resolved predicates are consumed by SourceProjection
   in SourceSafety.tla. No winning-log uniqueness is needed here. *)
Record origins h : Prop := {
  shape : TShape h;
  born : TBorn h;
  copied : TCopied h;
  endpoints : TEndpoints h
}.

Lemma tail_bound h c : TShape h -> In c (elections h) -> inherited h c <= tip h c.
Proof. intros S C. exact (proj2 (proj2 (proj2 (proj2 (proj2 (S c C)))))). Qed.

Lemma same_refl h c i : i <= tip h c -> TSame h c c i.
Proof. intro. split;auto. Qed.
Lemma same_sym h c a i : TSame h c a i -> TSame h a c i.
Proof. intros [C [A H]]. split;[auto|split;[auto|intros;symmetry;auto]]. Qed.
Lemma same_down h c a i j : TSame h c a i -> j <= i -> TSame h c a j.
Proof. intros [C [A H]] B. split;[lia|split;[lia|intros;apply H;lia]]. Qed.
Lemma same_transitive h a b c i :
  TSame h a b i -> TSame h b c i -> TSame h a c i.
Proof. intros [A [B X]] [_ [C Y]]. split;[auto|]. split;[auto|]. intros j J. now rewrite X,Y. Qed.

Theorem ReceivedOrigins h : TShape h -> TBorn h -> TReceived h -> TCopied h.
Proof.
  intros S B R c. induction c as [c IH] using
    (well_founded_induction (well_founded_ltof key period)).
  intros C i I. destruct (R c C ltac:(lia)) as [a [A [Old Same]]].
  pose proof (same_down _ _ _ _ i Same (proj2 I)) as Prefix.
  rewrite (proj2 (proj2 Same) i I). cbn zeta.
  destruct (le_dec i (inherited h a)) as [InTail|Own].
  - destruct (IH a Old A i ltac:(lia)) as [Origin [Term [Tail Common]]].
    split;[exact Origin|]. split;[lia|]. split;[exact Tail|].
    exact (same_transitive _ _ _ _ _ Prefix Common).
  - destruct Prefix as [CI [AI P]]. rewrite (B a A i ltac:(lia)).
    split;[exact A|]. split;[exact Old|]. split;[lia|now split;auto].
Qed.

Lemma origin h c k :
  origins h -> In c (elections h) -> 1 <= k <= tip h c ->
  let a := who h c k in
  In a (elections h) /\ TSame h c a k /\ inherited h a < k /\ period a <= period c.
Proof.
  intros O C I. destruct (le_dec k (inherited h c)) as [Copy|Own].
  - destruct (copied _ O c C k ltac:(lia)) as [A [Term [L Common]]].
    cbn zeta. split;[exact A|split;[exact Common|lia]].
  - rewrite (born _ O c C k ltac:(lia)). split;[auto|]. split;[apply same_refl;lia|lia].
Qed.
Lemma end_bound h d : TEndpoints h -> In d (decisions h) ->
  In (custodian d) (elections h) /\ inherited h (custodian d) < position d /\
  position d <= ceiling_at d /\ ceiling_at d <= tip h (custodian d).
Proof. intros E D. destruct (E d D) as [A [_ [_ B]]]. auto. Qed.

Lemma owner_has h d : origins h -> In d (decisions h) -> THas h (custodian d) d.
Proof.
  intros H D. destruct (end_bound h d (endpoints _ H) D) as [A [T [P Tip]]].
  split;[lia|apply (born _ H _ A);lia].
Qed.

Lemma common h c d : origins h -> In c (elections h) -> In d (decisions h) ->
  THas h c d -> TSame h c (custodian d) (position d).
Proof.
  intros H C D [Size Eq]. pose proof (end_bound _ _ (endpoints _ H) D).
  rewrite <-Eq. exact (proj1 (proj2 (origin h c (position d) H C ltac:(lia)))).
Qed.

Lemma inherit h c a d k : TEndpoints h -> In d (decisions h) ->
  TSame h c a k -> position d <= k -> THas h a d -> THas h c d.
Proof.
  intros E D [X [Y Copy]] Pos [_ Owner].
  pose proof (end_bound _ _ E D). split;[lia|]. rewrite Copy by lia. exact Owner.
Qed.

Lemma past_inputs h : THistoryInputs h -> origins h.
Proof.
  intros [S [B [R [E _]]]]. constructor;try assumption. now apply ReceivedOrigins.
Qed.

Definition command_at h c i := bytes (occupied (tapes h c) i).
Definition exact_history h := TLogContents h (command_at h).

Lemma same_bytes h x y k :
  exact_history h -> In x (elections h) -> In y (elections h) ->
  TSame h x y k -> forall i, 1 <= i <= k -> command_at h x i = command_at h y i.
Proof.
  intros Bytes X Y [A [B Keys]] i I.
  rewrite (Bytes x X i ltac:(lia)),(Bytes y Y i ltac:(lia)),(Keys i I). reflexivity.
Qed.

Lemma same_items h x y k :
  exact_history h -> In x (elections h) -> In y (elections h) ->
  TSame h x y k -> forall i, 1 <= i <= k -> occupied (tapes h x) i = occupied (tapes h y) i.
Proof.
  intros Bytes X Y Same i I. pose proof (same_bytes h _ _ _ Bytes X Y Same i I) as Payload.
  pose proof (proj2 (proj2 Same) i I) as Authors.
  change (key_of (occupied (tapes h x) i) = key_of (occupied (tapes h y) i)) in Authors.
  apply (f_equal nominee) in Authors. unfold key_of in Authors. cbn [nominee] in Authors.
  unfold command_at in Payload. destruct (occupied (tapes h x) i) as [u e],(occupied (tapes h y) i) as [v f];
    cbn [author bytes] in Payload,Authors;congruence.
Qed.

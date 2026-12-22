Require Export WriteStep.
Local Opaque ids Quorum.

Definition certifies h xs k d :=
  In d (decisions h) /\ k <= position d /\ shares_to xs (tapes h (custodian d)) k.
Definition covered h xs k := k = 0 \/ exists d, certifies h xs k d.

Lemma short_share {A} (xs ys:list A) k j : shares_to xs ys k -> j <= k -> shares_to xs ys j.
Proof.
  intros [X [Y Copy]] Bound. split;[lia|]. split;[lia|].
  apply (f_equal (firstn j)) in Copy. now rewrite !firstn_firstn,Nat.min_l in Copy by lia.
Qed.
Lemma equal_share {A} (xs:list A) k : k <= length xs -> shares_to xs xs k.
Proof. intro L;split;[auto|now split]. Qed.
Lemma share_sym {A} (xs ys:list A) k : shares_to xs ys k -> shares_to ys xs k.
Proof. unfold shares_to. intuition congruence. Qed.
Lemma share_trans {A} (xs ys zs:list A) k :
  shares_to xs ys k -> shares_to ys zs k -> shares_to xs zs k.
Proof. unfold shares_to. intuition congruence. Qed.
Lemma share_prefix {A} (xs ys:list A) k :
  prefix_of xs ys -> k <= length xs -> shares_to xs ys k.
Proof. intros P I. split;[exact I|]. split;[pose proof (proj1 P);lia|now symmetry;apply prefix_part]. Qed.
Lemma share_slot xs ys k i :
  shares_to xs ys k -> 1 <= i <= k -> occupied xs i = occupied ys i.
Proof.
  intros [_ [_ E]] I. now rewrite <-(slot_view _ _ _ I),E,(slot_view _ _ _ I).
Qed.

Lemma covered_size h xs k : covered h xs k -> k <= length xs.
Proof. intros [E|[d [_ [_ [L _]]]]];lia. Qed.
Lemma covered_down h xs k j : covered h xs k -> j <= k -> covered h xs j.
Proof.
  intros [E|[d [D [Bound Copy]]]] Lower;[left;lia|].
  right. exists d. split;[exact D|]. split;[lia|now apply (short_share _ _ k)].
Qed.
Lemma covered_max h xs i j : covered h xs i -> covered h xs j -> covered h xs (Nat.max i j).
Proof. intros A B. destruct (Nat.max_spec i j) as [[_ ->]|[_ ->]];auto. Qed.
Lemma covered_copy h xs ys k : covered h xs k -> shares_to xs ys k -> covered h ys k.
Proof.
  intros [E|[d [D [Bound Copy]]]] Same;[now left|].
  right. exists d. split;[exact D|]. split;[exact Bound|].
  exact (share_trans _ _ _ _ (share_sym _ _ _ Same) Copy).
Qed.
Lemma covered_extend h xs ys k : covered h xs k -> prefix_of xs ys -> covered h ys k.
Proof.
  intros C P. exact (covered_copy _ _ _ _ C (share_prefix _ _ _ P (covered_size _ _ _ C))).
Qed.
Lemma old_cover s z xs k : registry s -> growth s z -> covered s xs k -> covered z xs k.
Proof.
  intros R G [Z|[d [D [K Copy]]]];[now left|].
  pose proof (decision_owner _ _ (all_direct _ R _ D)) as A.
  right. exists d. split;[exact (growth_decisions _ _ G _ D)|]. split;[exact K|].
  exact (share_trans _ _ _ _ Copy (share_prefix _ _ _ (growth_tape _ _ G _ A) (proj1 (proj2 Copy)))).
Qed.
Lemma owner_observes h d k :
  TEndpoints h -> In d (decisions h) -> k <= position d -> TObserve h (custodian d) k d.
Proof. intros E D I. split;[exact I|]. apply same_refl. pose proof (end_bound _ _ E D);lia. Qed.

Theorem CoveredPrefixes s xs ys i j k :
  registry s -> covered s xs i -> covered s ys j -> k <= i -> k <= j -> shares_to xs ys k.
Proof.
  intros R CX CY L U. destruct (covered_down _ _ _ k CX L) as [->|[d [D [X A]]]];
    [split;[lia|split;[lia|reflexivity]]|].
  destruct (covered_down _ _ _ k CY U) as [->|[q [Q [Y B]]]];
    [split;[lia|split;[lia|reflexivity]]|].
  pose proof (registered_endpoints _ R) as E.
  pose proof (StateMachineSafety _ _ _ _ _ _ (registered _ R) D Q
    (owner_observes _ _ _ E D X) (owner_observes _ _ _ E Q Y)) as Agree.
  apply (share_trans _ _ _ _ A). refine (share_trans _ _ _ _ _ (share_sym _ _ _ B)).
  split;[exact (proj1 Agree)|]. split;[exact (proj1 (proj2 Agree))|].
  exact (equal_view _ _ _ _ (contents_exact _ R)
    (decision_owner _ _ (all_direct _ R _ D)) (decision_owner _ _ (all_direct _ R _ Q)) Agree).
Qed.

Theorem TermMatchView s xs ys t u k :
  registry s -> sourced s t xs -> sourced s u ys ->
  k <= length xs -> k <= length ys ->
  period (written_by xs k) = period (written_by ys k) ->
  shares_to xs ys k.
Proof.
  intros R X Y L U Eq. split;[exact L|]. split;[exact U|].
  destruct (Nat.eq_dec k 0) as [->|Pos];[reflexivity|].
  destruct X as [->|[a [[A P] _]]];[cbn in L;lia|].
  destruct Y as [->|[b [[B Q] _]]];[cbn in U;lia|].
  rewrite <-(prefix_part _ _ k P L),<-(prefix_part _ _ k Q U).
  apply (equal_view _ _ _ _ (contents_exact _ R) A B).
  apply (LogMatching _ _ _ _ (registered _ R) A B);
    [unfold tip;pose proof (proj1 P);lia|unfold tip;pose proof (proj1 Q);lia|].
  unfold who,written_by. rewrite (prefix_at _ _ k P ltac:(lia)),(prefix_at _ _ k Q ltac:(lia)).
  exact Eq.
Qed.

Lemma preceding_gate s c i :
  registry s -> In c (elections s) ->
  inherited s c < i -> cutoff s c i -> antecedent s c (tip s c) <= i.
Proof.
  intros R C Current All. destruct (le_dec (antecedent s c (tip s c)) i);[auto|].
  destruct (AuthorEvidence _ _ _ (provenance _ R) (recorded _ R) C (le_n _) ltac:(lia))
    as [d [D [_ [Term [Bound _]]]]].
  pose proof (registered _ R) as H.
  destruct (Nat.eq_dec (TDT s d) (period c)) as [Equal|Other].
  - pose proof (SameTerm _ _ _ H (decision_owner _ _ (all_direct _ R _ D)) C Equal) as Owner.
    pose proof (All _ D Owner);lia.
  - pose proof (proj1 (proj1 (ElectionSafety _ H (period c)) _ C eq_refl _ D ltac:(lia)));lia.
Qed.

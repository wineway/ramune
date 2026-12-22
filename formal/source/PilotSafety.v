(* These conditions are emitted by the same AST traversal as Cpp.v.
   Extensional equality of arithmetic results alone cannot justify an
   unevaluated arm, a reused index, or the width of a shift. *)
Require Export Threshold Quorum.
Require Import Machine Cpp Spec Masks Selection.
Local Opaque ids.

Local Transparent int_limit.
Lemma promoted_range : 128 < int_limit.
Proof.
  unfold int_limit. apply (Nat.lt_le_trans _ (2^8));[change (128 < 256);lia|].
  apply Nat.pow_le_mono_r;lia.
Qed.
Local Opaque int_limit.

Theorem BitDefined i : ok_bit i.
Proof.
  unfold ok_bit. destruct (negb (i =? 0) && (i <=? 64)) eqn:E;[|exact I].
  apply valid_bit in E. unfold node in E;lia.
Qed.
Theorem MajorityDefined a b : ok_majority a b.
Proof.
  unfold ok_majority. pose proof (proj1 (proj2 (MajoritySource a b))).
  pose proof promoted_range;lia.
Qed.
Theorem QuorumDefined a b r : ok_all a b /\ ok_quorum a b r.
Proof.
  split;[exact I|]. split;[apply MajorityDefined|].
  destruct (cpp_majority a r), (negb (nonzero b));try exact I;apply MajorityDefined.
Qed.

Lemma iteration_defined m fuel : word m -> length (ids m) <= fuel -> ok_each fuel m.
Proof.
  revert m. induction fuel as [|fuel IH];intros [|p] W Len;try solve [split;exact I].
  - destruct (EachTransition p W) as [_ [_ [_ P]]].
    rewrite (Permutation_length P) in Len. cbn [length] in Len;lia.
  - destruct (EachTransition p W) as [Id [Positive [Next P]]].
    rewrite (Permutation_length P) in Len. cbn [length] in Len.
    split;[exact I|]. split;[|exact (IH _ Next (le_S_n _ _ Len))].
    unfold node,cpp_visit in Id. unfold ok_visit,cpp_visit.
    split;[pose proof promoted_range;lia|]. split;[lia|exact Positive].
Qed.
Theorem EachDefined m : word m -> ok_each 64 m.
Proof. intro W. exact (iteration_defined _ _ W (ids_bound _)). Qed.

Theorem SelectionDefined b : safe_select b -> ok_select b.
Proof.
  intros [Pos [Bound [_ [Three Other]]]].
  split;[exact Pos|]. split;[exact Bound|].
  destruct (Nat.eqb_spec (count b) 1) as [One|More];[exact Pos|].
  destruct (Nat.eqb_spec (count b) 3) as [Equal|Many].
  - destruct (Three Equal) as [A [B [C Order]]].
    exact (conj (conj A B) (conj C Order)).
  - destruct (Other More Many) as [Ok N];repeat split;lia.
Qed.

Lemma threshold_defined m p s d : word m -> safe_threshold m p s d -> ok_threshold p s d m.
Proof.
  intros W [vs [Visits [Fill [_ Selected]]]].
  split;[exact (EachDefined _ W)|]. exists vs. split;[exact Visits|].
  split;[|exact (SelectionDefined _ Selected)].
  intros j i At. destruct (Fill j i At) as [Room [Valid [Index Byte]]].
  split;[exact Room|]. unfold ok_store. destruct (i =? s);[exact I|].
  split;[exact (proj1 Valid)|exact Index].
Qed.

Theorem IndexDefined choose voters next peers self durable :
  nth_element choose -> word voters -> voters <> 0%N -> word next -> node self ->
  ok_index peers self durable voters next.
Proof.
  intros Law V NZ N Self.
  destruct (QuorumIndexSource _ _ _ peers _ durable 0 Law V NZ N Self) as [Safe [Joint _]].
  split;[exact (threshold_defined _ _ _ _ V Safe)|].
  destruct (nonzero next) eqn:Present;[|exact I].
  apply threshold_defined;[exact N|apply Joint].
  unfold nonzero in Present. now apply negb_true_iff,N.eqb_neq in Present.
Qed.

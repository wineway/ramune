Require Import Machine Spec Cpp.

Lemma filter_size_perm {A} (f : A -> bool) xs ys :
  Permutation xs ys -> length (filter f xs) = length (filter f ys).
Proof.
  intro P. induction P; cbn [filter]; auto.
  - destruct (f x); cbn [length]; auto.
  - destruct (f x), (f y); auto.
  - congruence.
Qed.

Definition above k xs := length (filter (Nat.leb k) xs).
Lemma all_above k x xs : k <= x -> Forall (fun a => x <= a) xs ->
  above k xs = length xs.
Proof.
  intros L F. induction F as [|a l H F IH]; [auto|].
  unfold above in *. cbn [filter]. rewrite (proj2 (Nat.leb_le _ _) (Nat.le_trans _ _ _ L H)).
  cbn [length]. congruence.
Qed.

Lemma none_above k x xs : x < k -> Forall (fun a => a <= x) xs -> above k xs = 0.
Proof.
  intros L F. induction F as [|a l H F IH]; [auto|]. unfold above in *. cbn [filter].
  now rewrite (proj2 (Nat.leb_gt k a) ltac:(lia)).
Qed.

Lemma rank_bounds n : 0 < n ->
  cpp_rank n < n /\ 2 * cpp_rank n < n /\ n <= 2 * cpp_rank n + 2.
Proof.
  intro H. unfold cpp_rank. pose proof (Nat.div_mod (n - 1) 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (n - 1) 2 ltac:(lia)). lia.
Qed.

Lemma rank_majority xs k x : 0 < length xs ->
  partitioned xs (cpp_rank (length xs)) x ->
  (k <= x <-> length xs < above k xs * 2).
Proof.
  intros L [before [after [P [R [Left Right]]]]].
  pose proof (rank_bounds _ L) as B.
  pose proof (Permutation_length P) as Len.
  rewrite length_app in Len. cbn [length] in Len.
  unfold above. rewrite (filter_size_perm _ _ _ P), filter_app, length_app.
  cbn [filter]. destruct (Nat.leb_spec0 k x).
  - cbn [length].
    pose proof (all_above k x after l Right). unfold above in *. lia.
  - pose proof (none_above k x before ltac:(lia) Left).
    pose proof (filter_length_le (Nat.leb k) after). unfold above in *. lia.
Qed.

Lemma spec_min a b : Min a b = Nat.min a b.
Proof. unfold Min. destruct (Nat.ltb_spec a b); lia. Qed.

Lemma spec_max a b : Max a b = Nat.max a b.
Proof. unfold Max. destruct (Nat.ltb_spec b a); lia. Qed.

Theorem MedianSource a b c k :
  let '(low, high) := minmax a b in
  low <= high /\ clamp c low high = Median a b c /\
  (k <= clamp c low high <-> Two a b c k = true) /\
  (k <= clamp c low high <-> 3 < above k [a;b;c] * 2).
Proof.
  unfold minmax, clamp, Median. rewrite !spec_min, !spec_max.
  split; [lia|]. split; [reflexivity|]. unfold Two, above. cbn [filter].
  destruct (Nat.leb_spec0 k a), (Nat.leb_spec0 k b), (Nat.leb_spec0 k c);
    cbn [andb orb length]; intuition (try discriminate; lia).
Qed.

(* The range must be nonempty, initialized and inside the physical array.
   The first two clauses also discharge the debug assertion and count-1.
   The ordering and lifetime of minmax's two references are local to the
   three-element branch. The returned values are copied, not references. *)
Definition safe_select b :=
  0 < count b /\ count b <= capacity b /\
  (count b = 1 -> 0 < count b) /\
  (count b = 3 -> 0 < count b /\ 1 < count b /\ 2 < count b /\
    fst (minmax (read b 0) (read b 1)) <= snd (minmax (read b 0) (read b 1))) /\
  (count b <> 1 -> count b <> 3 -> 1 <= count b /\ cpp_rank (count b) < count b).

Theorem SelectSource choose b k : nth_element choose -> 0 < count b -> count b <= capacity b ->
  safe_select b /\ (k <= cpp_select choose b <-> count b < above k (initialized b) * 2).
Proof.
  intros Law Pos Bound. split.
  - unfold safe_select. pose proof (rank_bounds _ Pos). cbn [minmax fst snd]. intuition lia.
  - unfold cpp_select. destruct (Nat.eqb_spec (count b) 1) as [One|More].
    + rewrite One. unfold read, above. unfold count in One.
      destruct (initialized b) as [|x [|y tail]]; cbn [length] in One; try lia.
      cbn [nth filter Nat.leb]. destruct (Nat.leb_spec0 k x); cbn [length]; lia.
    + destruct (Nat.eqb_spec (count b) 3) as [Three|Other].
      * rewrite Three. unfold read. unfold count in Three.
        destruct (initialized b) as [|a [|b' [|c [|x l]]]]; cbn [length] in Three; try lia.
        exact (proj2 (proj2 (proj2 (MedianSource a b' c k)))).
      * apply rank_majority; [auto|]. apply Law. exact (proj1 (rank_bounds _ Pos)).
Qed.

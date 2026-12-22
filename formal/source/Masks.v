Require Import Machine.

Lemma contains_spec xs i : contains xs i = true <-> In i xs.
Proof.
  unfold contains. rewrite existsb_exists. split.
  - intros [j [Hin He]]. apply Nat.eqb_eq in He. now subst.
  - intro H. exists i. split; auto. apply Nat.eqb_refl.
Qed.

Lemma ids_spec m i : In i (ids m) <-> node i /\ selected m i = true.
Proof. unfold ids, node. rewrite filter_In, in_seq. intuition lia. Qed.

Lemma ids_unique m : NoDup (ids m).
Proof. apply NoDup_filter, seq_NoDup. Qed.

Lemma ids_bound m : length (ids m) <= 64.
Proof. eapply Nat.le_trans; [apply filter_length_le | rewrite length_seq; auto]. Qed.

Lemma zero_ids : ids 0 = [].
Proof. reflexivity. Qed.

Lemma high_bit m i : word m -> 64 <= i -> N.testbit m (N.of_nat i) = false.
Proof.
  intros H L. destruct (N.eq_dec m 0) as [-> | Hm].
  - apply N.bits_0.
  - apply N.bits_above_log2. unfold word in H.
    apply (N.log2_lt_pow2 m 64 ltac:(lia)) in H. lia.
Qed.

Lemma empty_ids m : word m -> (ids m = [] <-> m = 0%N).
Proof.
  intro H. split; [ | intros ->; apply zero_ids ].
  intro E. apply N.bits_inj_0. intro n. rewrite <- (N2Nat.id n).
  destruct (le_dec 64 (N.to_nat n)) as [L|L]; [apply high_bit; auto|].
  destruct (N.testbit m (N.of_nat (N.to_nat n))) eqn:B; auto.
  exfalso. assert (Hin : In (S (N.to_nat n)) (ids m)).
  { apply ids_spec. split; [unfold node; lia|]. unfold selected.
    replace (S (N.to_nat n) - 1) with (N.to_nat n) by lia. exact B. }
  now rewrite E in Hin.
Qed.

Lemma mask_empty m : word m -> empty (ids m) = negb (nonzero m).
Proof.
  intro H. unfold empty, nonzero. rewrite negb_involutive.
  apply eq_true_iff_eq. rewrite Nat.eqb_eq, length_zero_iff_nil, N.eqb_eq.
  now apply empty_ids.
Qed.

Lemma filter_filter {A} (f g : A -> bool) xs :
  filter f (filter g xs) = filter (fun x => g x && f x) xs.
Proof. induction xs; [auto|]. simpl. destruct (g a); simpl; [now rewrite IHxs|auto]. Qed.

Lemma ids_intersection m r : ids (N.land m r) = intersection (ids m) (ids r).
Proof.
  unfold intersection. unfold ids at 1 3. rewrite filter_filter. apply filter_ext_in.
  intros i Hin. apply in_seq in Hin. unfold selected at 1. rewrite N.land_spec.
  apply eq_true_iff_eq. rewrite !andb_true_iff, contains_spec, ids_spec.
  unfold selected, node. intuition lia.
Qed.

Lemma union_ids a b i : In i (ids (N.lor a b)) <-> In i (ids a) \/ In i (ids b).
Proof.
  rewrite !ids_spec. unfold selected. rewrite N.lor_spec, orb_true_iff. tauto.
Qed.

(* Binary induction exposes the borrow from the least significant one.
   The proof does not require enumerating masks or assuming a bit trick. *)
Lemma pred_even p : N.div2 (N.pred (N.pos (xO p))) = N.pred (N.pos p).
Proof. destruct p; reflexivity. Qed.

Lemma trailing_set p : N.testbit (N.pos p) (N.of_nat (trailing p)) = true.
Proof.
  induction p; [reflexivity| |reflexivity].
  change (N.testbit (N.pos (xO p)) (N.of_nat (S (trailing p))) = true).
  rewrite Nat2N.inj_succ, <- N.testbit_div2. exact IHp.
Qed.

Lemma trailing_least p i :
  N.testbit (N.pos p) (N.of_nat i) = true -> trailing p <= i.
Proof.
  revert i. induction p; intro i; [intros; apply Nat.le_0_l| |intros; apply Nat.le_0_l].
  destruct i; [discriminate|]. rewrite Nat2N.inj_succ, <- N.testbit_div2.
  intro H. apply le_n_S, IHp. exact H.
Qed.

Lemma clear_bit p i :
  N.testbit (N.land (N.pos p) (N.pred (N.pos p))) (N.of_nat i) =
    (N.testbit (N.pos p) (N.of_nat i) && negb (i =? trailing p)).
Proof.
  rewrite N.land_spec. revert i. induction p; intros [|i]; try reflexivity.
  - rewrite Nat2N.inj_succ, <- !N.testbit_div2.
    change (N.testbit (N.pos p) (N.of_nat i) && N.testbit (N.pos p) (N.of_nat i)
            = N.testbit (N.pos p) (N.of_nat i) && true).
    now rewrite andb_diag, andb_true_r.
  - rewrite Nat2N.inj_succ, <- !N.testbit_div2, pred_even. apply IHp.
Qed.

Lemma next_word m : word m -> word (N.land m (m - 1)).
Proof.
  intro H. unfold word in *. eapply N.le_lt_trans; [apply N.land_le_l|exact H].
Qed.

Lemma selected_first p : word (N.pos p) -> In (S (trailing p)) (ids (N.pos p)).
Proof.
  intro H. pose proof (trailing_set p) as B. apply ids_spec. split.
  - unfold node. destruct (le_dec 64 (trailing p)); [|lia].
    rewrite (high_bit _ _ H l) in B. discriminate.
  - unfold selected. rewrite Nat.sub_1_r. exact B.
Qed.

Local Opaque ids.

Lemma peel p : word (N.pos p) ->
  Permutation (ids (N.pos p))
    (S (trailing p) :: ids (N.land (N.pos p) (N.pos p - 1))).
Proof.
  intro H. rewrite N.sub_1_r. apply NoDup_Permutation; [apply ids_unique| |].
  - constructor; [|apply ids_unique]. rewrite ids_spec. unfold selected.
    rewrite clear_bit, Nat.sub_1_r. cbn [Nat.pred]. rewrite Nat.eqb_refl, andb_false_r.
    intros [_ E]. discriminate.
  - intro i. cbn [In]. rewrite ids_spec, ids_spec. unfold selected.
    rewrite clear_bit, andb_true_iff, negb_true_iff, Nat.eqb_neq.
    pose proof (proj1 (ids_spec _ _) (selected_first p H)) as F.
    split.
    + intros [A B]. destruct (Nat.eq_dec (i-1) (trailing p)).
      * left. unfold node in A. lia.
      * right. auto.
    + intros [<-|[A [B C]]]; auto.
Qed.

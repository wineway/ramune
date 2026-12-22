Require Import Machine Masks Spec Cpp.
Local Opaque ids.

Lemma valid_bit i :
  (negb (i =? 0) && (i <=? 64)) = true <-> node i.
Proof. rewrite andb_true_iff, negb_true_iff, Nat.eqb_neq, Nat.leb_le. unfold node. lia. Qed.

(* The shift is evaluated only on the true arm. *)
Theorem BitSource i :
  (node i -> i - 1 < 64 /\ 1 <= i /\ cpp_bit i = (2 ^ N.of_nat (i - 1))%N) /\
  (~ node i -> cpp_bit i = 0%N) /\
  (forall j, In j (ids (cpp_bit i)) <-> node i /\ j = i).
Proof.
  unfold cpp_bit. destruct (negb (i =? 0) && (i <=? 64)) eqn:E.
  - apply valid_bit in E. rewrite N.shiftl_1_l. split.
    + unfold node in *. intuition lia.
    + split; [tauto|]. intro j. rewrite ids_spec. unfold selected.
      destruct (Nat.eq_dec i j) as [->|H].
      * rewrite N.pow2_bits_true. tauto.
      * split; [|intros [_ A]; congruence].
        intros [J B]. rewrite N.pow2_bits_false in B; [discriminate|].
        unfold node in *. lia.
  - assert (~node i) by (rewrite <- valid_bit; congruence).
    rewrite zero_ids. cbn [In]. tauto.
Qed.

Lemma EachTransition p : word (N.pos p) ->
  node (cpp_visit (N.pos p)) /\
  (1 <= N.pos p)%N /\
  word (cpp_advance (N.pos p)) /\
  Permutation (ids (N.pos p)) (cpp_visit (N.pos p) :: ids (cpp_advance (N.pos p))).
Proof.
  intro H. unfold cpp_visit. rewrite Nat.add_1_r.
  split; [exact (proj1 (proj1 (ids_spec _ _) (selected_first p H)))|].
  split; [lia|]. split; [apply next_word|apply peel]; auto.
Qed.

Lemma each_terminates fuel m : word m -> length (ids m) <= fuel ->
  exists visits, cpp_each fuel m = Some visits /\ Permutation (ids m) visits.
Proof.
  revert m. induction fuel as [|fuel IH]; intros [|p] W L.
  - exists []. rewrite zero_ids. split; reflexivity.
  - destruct (EachTransition p W) as [_ [_ [_ P]]].
    rewrite (Permutation_length P) in L. cbn [length] in L. lia.
  - exists []. rewrite zero_ids. split; reflexivity.
  - destruct (EachTransition p W) as [_ [_ [W' P]]].
    rewrite (Permutation_length P) in L. cbn [length] in L.
    destruct (IH _ W' (le_S_n _ _ L)) as [visits [R E]].
    exists (cpp_visit (N.pos p) :: visits). split.
    + change (option_map (cons (cpp_visit (N.pos p))) (cpp_each fuel (cpp_advance (N.pos p))) = Some (cpp_visit (N.pos p) :: visits)).
      now rewrite R.
    + eapply Permutation_trans; [exact P | now apply perm_skip].
Qed.

Theorem EachSource m : word m ->
  exists visits, cpp_each 64 m = Some visits /\
    NoDup visits /\ length visits <= 64 /\
    (forall i, In i visits <-> node i /\ selected m i = true) /\
    Permutation (ids m) visits.
Proof.
  intro W. destruct (each_terminates 64 m W (ids_bound m)) as [vs [R P]].
  exists vs. split; auto. split; [eapply Permutation_NoDup; [exact P|apply ids_unique]|].
  split; [rewrite <- (Permutation_length P); apply ids_bound|].
  split; auto. intro i. rewrite <- ids_spec. split.
  - apply Permutation_in, Permutation_sym, P.
  - apply Permutation_in, P.
Qed.

Theorem MajoritySource voters replies :
  popcount voters <= 64 /\ popcount (N.land voters replies) * 2 <= 128 /\
  cpp_majority voters replies = Majority (ids voters) (ids replies).
Proof.
  split; [apply ids_bound|]. split.
  - pose proof (ids_bound (N.land voters replies)). unfold popcount. lia.
  - unfold cpp_majority, popcount, Majority. now rewrite ids_intersection.
Qed.

Lemma family_quorum old next s : word next ->
  Quorum (Sets (ids old) (ids next)) s =
    (Majority (ids old) s && (negb (nonzero next) || Majority (ids next) s)).
Proof.
  intro W. unfold Quorum, Sets. rewrite mask_empty by auto.
  destruct (nonzero next); cbn [negb forallb orb]; now rewrite andb_true_r.
Qed.

Theorem QuorumSource voters next replies : word voters -> word next -> word replies ->
  (cpp_quorum voters next replies = true <->
   Quorum (Sets (ids voters) (ids next)) (ids replies) = true).
Proof.
  intros _ W _. unfold cpp_quorum. rewrite family_quorum by auto.
  now rewrite (proj2 (proj2 (MajoritySource voters replies))),
              (proj2 (proj2 (MajoritySource next replies))).
Qed.

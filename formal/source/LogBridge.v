Require Export Reboot ProposalStep.

(* The retained part of a log is a simple list, even across a wrapped
   physical view. The erased prefix is supplied by a proof witness. *)
Lemma suffix_grow c d xs :
  retained c -> src_core_start d = src_core_start c ->
  c_last d = c_last c + length xs ->
  (forall i, src_core_start c < i <= c_last c -> contents d i = contents c i) ->
  (forall j e, nth_error xs j = Some e -> contents d (c_last c + 1 + j) = e) ->
  suffix d = suffix c ++ xs.
Proof.
  intros R Start Last Before After. pose proof (live_range _ R) as L.
  apply nth_error_ext. intro j.
  destruct (lt_dec j (length (suffix c))) as [InOld|New].
  - rewrite nth_error_app1 by auto. rewrite suffix_length in InOld.
    rewrite !suffix_index, Start, Before by lia. reflexivity.
  - rewrite nth_error_app2 by lia. rewrite suffix_length in *.
    destruct (lt_dec (j - (c_last c - src_core_start c)) (length xs)) as [InNew|NoneLeft].
    + pose proof (nth_error_nth' _ empty_entry InNew) as Found.
      rewrite Found, suffix_index by lia.
      replace (src_core_start d + 1 + j)
        with (c_last c + 1 + (j - (c_last c - src_core_start c))) by lia.
      now rewrite (After _ _ Found).
    + rewrite (proj2 (nth_error_None (suffix d) j) ltac:(rewrite suffix_length;lia)).
      symmetry. apply nth_error_None. lia.
Qed.

Lemma suffix_delta c xs d : retained c -> log_delta c xs d -> suffix d = suffix c ++ xs.
Proof.
  intros R [_ L _ A _ Before After]. apply suffix_grow; auto.
  - intros. now apply Before.
  - intros. eapply After; eauto.
Qed.

Lemma suffix_proposed choose c ps d q : retained c -> proposal_post choose c ps d q ->
  suffix d = suffix c ++ data_batch c ps.
Proof.
  intros R P.
  pose proof (proposal_frame _ _ _ _ _ P) as Frame.
  destruct (proposal_log _ _ _ _ _ P) as [Last Log].
  destruct (proposal_actions _ _ _ _ _ P) as [a [o [[[F V Before After] W] _]]].
  apply suffix_grow; auto.
  - rewrite Frame. reflexivity.
  - unfold data_batch. now rewrite length_map.
  - intros i I. unfold contents. rewrite Log. exact (proj1 (Before _ I)).
  - intros j e E. unfold data_batch in E. rewrite nth_error_map in E.
    destruct (nth_error ps j) as [p|] eqn:N; [|discriminate].
    injection E as <-. unfold contents. rewrite Log. exact (proj1 (After _ _ N)).
Qed.

Lemma project_data cfg k c ps :
  project_suffix cfg k (data_batch c ps) = cfg.
Proof.
  revert k. induction ps; intro k; [reflexivity|]. exact (IHps (S k)).
Qed.

Definition origin_at o xs := project_suffix (initial_config o,0) 0 xs.
Definition predecessor o xs :=
  let i := snd (origin_at o xs) in
  origin_at o (firstn (i-1) xs).

Lemma origin_bound o xs : snd (origin_at o xs) <= length xs.
Proof. apply (project_bound (initial_config o,0) 0 xs). apply le_n. Qed.

Lemma predecessor_data o xs c ps :
  predecessor o (xs ++ data_batch c ps) = predecessor o xs.
Proof.
  unfold predecessor, origin_at. rewrite project_join, project_data.
  rewrite firstn_app. fold (origin_at o xs).
  replace (snd (origin_at o xs) - 1 - length xs) with 0 by (pose proof (origin_bound o xs);lia).
  now rewrite firstn_O, app_nil_r.
Qed.

Definition root_matches o b (prefix : list entry_t) :=
  length prefix = cut b /\ origin_at o prefix = at_cut o b /\
  entry_term (last prefix empty_entry) = cut_term b.

Lemma root_project o b prefix xs : root_matches o b prefix ->
  origin_at o (prefix ++ xs) = project_suffix (at_cut o b) (cut b) xs.
Proof.
  intros [Length [Cfg _]]. unfold origin_at in *. now rewrite project_join,Cfg,Length.
Qed.

Lemma full_projection c prefix : cache_ok c -> root_matches (c_opt c) (c_base c) prefix ->
  projected c = origin_at (c_opt c) (prefix ++ suffix c).
Proof. intros Cache Root. rewrite (root_project _ _ _ _ Root). exact Cache. Qed.

Lemma full_length c prefix :
  retained c -> root_matches (c_opt c) (c_base c) prefix ->
  length (prefix ++ suffix c) = c_last c.
Proof.
  intros R [Length _]. rewrite length_app, suffix_length, Length, <-start_index.
  pose proof (live_range _ R). lia.
Qed.

Lemma proposed_cache choose c ps d q : retained c -> cache_ok c ->
  proposal_post choose c ps d q -> cache_ok d.
Proof.
  intros R Cache Post.
  pose proof (proposal_frame _ _ _ _ _ Post) as Frame.
  unfold cache_ok,image_config,image. cbn [recov_base recov_suffix].
  rewrite (suffix_proposed _ _ _ _ _ R Post), project_join, project_data, Frame. exact Cache.
Qed.

Require Export Applications.
Local Opaque ids Quorum.

(* Indices in the protocol are one-based and count all compacted slots.
   Bounds in interval are the old and new log lengths, respectively. *)
Definition interval xs lo hi := erase (skipn lo (firstn hi xs)).
Definition term_of xs i := end_term (firstn i xs).
Definition rooted o b xs := root_matches o b (erase (firstn (cut b) xs)).
Definition cut_view h b xs := mk_recovery h b (erase (skipn (cut b) xs)).
Definition as_disk h b xs := volume h b (firstn (cut b) xs) (skipn (cut b) xs).

Lemma erase_length xs : length (erase xs) = length xs.
Proof. apply length_map. Qed.
Lemma erase_join xs ys : erase (xs ++ ys) = erase xs ++ erase ys.
Proof. apply map_app. Qed.
Lemma whole_disk h b xs : on_disk (as_disk h b xs) = xs.
Proof. apply firstn_skipn. Qed.
Lemma root_bounds o b xs : rooted o b xs -> cut b <= length xs.
Proof. intros [L _]. rewrite erase_length,length_firstn in L. lia. Qed.
Lemma root_copy o b xs ys :
  rooted o b xs -> shares_to xs ys (cut b) -> rooted o b ys.
Proof. unfold rooted. intros R [_ [_ Copy]]. now rewrite <-Copy. Qed.
Lemma root_config o b xs :
  rooted o b xs -> latest (opt_initial o) (firstn (cut b) xs) = at_cut o b.
Proof. intros [_ [E _]]. exact E. Qed.
Lemma root_term o b xs : rooted o b xs -> term_of xs (cut b) = cut_term b.
Proof. intros [_ [_ E]]. exact E. Qed.
Lemma base_zero o xs : rooted o None xs.
Proof. repeat split;reflexivity. Qed.

Lemma interval_size xs lo hi : hi <= length xs -> length (interval xs lo hi) = hi - lo.
Proof. intro H. unfold interval. rewrite erase_length, length_skipn, length_firstn. lia. Qed.
Lemma slot_error xs i : 1 <= i <= length xs -> nth_error xs (i-1) = Some (occupied xs i).
Proof. intro I. apply nth_error_nth';lia. Qed.
Lemma interval_item xs lo hi i :
  hi <= length xs -> lo < i <= hi ->
  nth_error (interval xs lo hi) (i-1-lo) = Some (bytes (occupied xs i)).
Proof.
  intros Top I. unfold interval,erase.
  rewrite nth_error_map,nth_error_skipn. replace (lo+(i-1-lo)) with (i-1) by lia.
  rewrite slot_error by (rewrite length_firstn;lia). rewrite slot_view by lia;reflexivity.
Qed.
Lemma interval_join xs lo k hi : lo <= k <= hi ->
  interval xs lo hi = interval xs lo k ++ interval xs k hi.
Proof.
  intro Order. unfold interval. rewrite <-erase_join.
  rewrite <-(firstn_skipn (k-lo) (skipn lo (firstn hi xs))) at 1.
  rewrite firstn_skipn_comm,firstn_firstn,skipn_skipn.
  replace (lo + (k-lo)) with k by lia. replace (k-lo+lo) with k by lia.
  now rewrite Nat.min_l by lia.
Qed.
Lemma interval_right xs lo hi : hi <= length xs -> lo <= hi ->
  erase (skipn lo xs) = interval xs lo hi ++ erase (skipn hi xs).
Proof.
  intros Top Bound. pose proof (interval_join xs lo hi (length xs) ltac:(lia)) as J.
  unfold interval in *. now rewrite firstn_all in J.
Qed.

Lemma term_position xs i :
  i <= length xs -> term_of xs i = if i =? 0 then 0 else period (written_by xs i).
Proof.
  intro I. unfold term_of. rewrite end_key,length_firstn,Nat.min_l by lia.
  destruct (Nat.eqb_spec i 0);[reflexivity|]. unfold written_by. rewrite slot_view by lia;reflexivity.
Qed.
Lemma end_position xs : term_of xs (length xs) = end_term xs.
Proof. unfold term_of;now rewrite firstn_all. Qed.

Record displays c xs : Prop := {
  display_log : retained c;
  display_cache : cache_ok c;
  display_length : length xs = c_last c;
  display_base : rooted (c_opt c) (c_base c) xs;
  display_contents : forall i, src_core_start c < i <= c_last c ->
    contents c i = bytes (occupied xs i)
}.

Lemma segment_exact c xs lo hi : displays c xs ->
  src_core_start c <= lo -> lo <= hi <= c_last c ->
  segment c lo hi = interval xs lo hi.
Proof.
  intros D L H. pose proof (display_length _ _ D).
  apply nth_error_ext. intro i. unfold segment.
  destruct (lt_dec i (hi-lo)).
  - rewrite nth_error_map,nth_error_nth' with (d:=0) by (rewrite length_seq;auto).
    rewrite seq_nth by auto. cbn [option_map].
    rewrite (display_contents _ _ D) by lia.
    replace i with (lo+1+i-1-lo) at 2 by lia. symmetry;apply interval_item;lia.
  - rewrite (proj2 (nth_error_None (map (contents c) (seq (lo+1) (hi-lo))) i) ltac:(rewrite length_map,length_seq;lia)).
    symmetry;apply nth_error_None;rewrite interval_size by lia;lia.
Qed.
Lemma shown_suffix c xs : displays c xs -> suffix c = erase (skipn (cut (c_base c)) xs).
Proof.
  intro D. pose proof (live_range _ (display_log _ _ D)) as L.
  change (segment c (src_core_start c) (c_last c) = erase (skipn (cut (c_base c)) xs)).
  rewrite (segment_exact _ _ _ _ D (le_n _) (conj L (le_n _))),start_index.
  unfold interval. rewrite <- (display_length _ _ D),firstn_all;reflexivity.
Qed.
Lemma shown_image c xs : displays c xs -> image c = cut_view (c_hard c) (c_base c) xs.
Proof. intro D. unfold image. rewrite (shown_suffix _ _ D). reflexivity. Qed.
Lemma shown_config c xs i : displays c xs -> src_core_start c <= i <= c_last c ->
  prefix_config c i = latest (opt_initial (c_opt c)) (firstn i xs).
Proof.
  intros D I. unfold prefix_config. fold (segment c (src_core_start c) i).
  rewrite (segment_exact _ _ _ _ D (le_n _) I),start_index.
  pose proof (display_base _ _ D) as Root. rewrite start_index in I.
  rewrite <-(firstn_skipn (cut (c_base c)) (firstn i xs)).
  rewrite latest_join,firstn_firstn,Nat.min_l by lia.
  rewrite (root_config _ _ _ Root),length_firstn,Nat.min_l by (apply (root_bounds _ _ _ Root)).
  reflexivity.
Qed.
Lemma displayed c xs : displays c xs -> projected c = latest (opt_initial (c_opt c)) xs.
Proof.
  intro D. pose proof (display_cache _ _ D) as E. unfold cache_ok in E.
  rewrite <-prefix_top,(shown_config _ _ _ D (conj (live_range _ (display_log _ _ D)) (le_n _))) in E.
  now rewrite <-(display_length _ _ D),firstn_all in E.
Qed.
Lemma shown_term c xs i : displays c xs -> src_core_start c <= i <= c_last c ->
  src_core_term_at c i = term_of xs i.
Proof.
  intros D [Below Top]. unfold src_core_term_at.
  rewrite (proj2 (Nat.ltb_ge _ _) Top),(proj2 (Nat.ltb_ge _ _) Below). cbn [orb].
  destruct (Nat.eqb_spec i (src_core_start c)) as [->|Strict].
  - rewrite start_index,(root_term _ _ _ (display_base _ _ D)). destruct (c_base c);reflexivity.
  - change (entry_term (contents c i) = term_of xs i). rewrite (display_contents _ _ D) by lia.
    rewrite term_position by (rewrite (display_length _ _ D);exact Top).
    rewrite (proj2 (Nat.eqb_neq i 0) ltac:(lia)). reflexivity.
Qed.
Lemma shown_end c xs : displays c xs -> log_term c = end_term xs.
Proof.
  intro D. unfold log_term. rewrite (shown_term _ _ _ D (conj (live_range _ (display_log _ _ D)) (le_n _))).
  now rewrite <-(display_length _ _ D),end_position.
Qed.

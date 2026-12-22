Require Export FollowStep.
Local Opaque ids Quorum.

Lemma take_share {A} (xs : list A) k j : j <= k -> j <= length xs ->
  shares_to xs (firstn k xs) j.
Proof.
  intros L K. apply share_sym,share_prefix;[apply prefix_cut|rewrite length_firstn;lia].
Qed.
Lemma take_covered s xs k j :
  covered s xs j -> j <= k -> covered s (firstn k xs) j.
Proof.
  intros B J;exact (covered_copy _ _ _ _ B (take_share _ _ _ J (covered_size _ _ _ B))).
Qed.
Lemma restrict_log s c d xs k :
  local_log s c xs -> src_core_start c <= k <= c_last c ->
  c_opt d = c_opt c -> c_hard d = c_hard c -> c_base d = c_base c ->
  c_log d = c_log c -> c_last d = k -> retained d -> cache_ok d ->
  local_log s d (firstn k xs).
Proof.
  intros [O G D H B Source] Bound Opt Hard Base Log Size R Cache.
  pose proof (display_length _ _ D) as L.
  assert (Start : src_core_start d = src_core_start c) by (rewrite !start_index,Base;reflexivity).
  constructor.
  - now rewrite Opt.
  - now rewrite Opt.
  - constructor;[exact R|exact Cache|rewrite length_firstn,Size;lia| |].
    + rewrite Opt,Base. apply (root_copy _ _ _ _ (display_base _ _ D)).
      rewrite <-start_index;apply take_share;lia.
    + intros i I. rewrite Size,Start in I.
      rewrite (slot_view xs k i ltac:(lia)).
      unfold contents. rewrite Log. exact (display_contents _ _ D i ltac:(lia)).
  - now rewrite Hard.
  - unfold term;now rewrite Hard,Opt,Base.
  - unfold term;rewrite Hard. exact (source_weaken _ _ _ _ _ Source (prefix_cut _ _) (le_n _)).
Qed.

Lemma restrict_positions s c d xs k :
  positions s c xs -> c_commit c <= k <= c_last c ->
  src_core_start d = src_core_start c -> c_last d = k -> c_durable d = k ->
  c_applied d = c_applied c -> c_dispatched d = c_dispatched c ->
  c_commit d = c_commit c -> covered s (firstn k xs) (c_learned d) ->
  positions s d (firstn k xs).
Proof.
  intros [D A Bound Learned Ack] L B Last Durable Applied Busy Commit Learn.
  pose proof (cursors_limit _ A).
  constructor.
  - rewrite B,Durable,Last;lia.
  - apply (monotone_cursors _ _ A B Applied Busy);rewrite Commit,?Last;lia.
  - rewrite Commit. exact (take_covered _ _ _ _ Bound (proj1 L)).
  - exact Learn.
  - apply ack_idle;congruence.
Qed.

Lemma frozen_state s c xs :
  local_log s c xs -> positions s c xs ->
  let d := refreshed (Install.frozen c) in let ys := firstn (c_commit c) xs in
  local_log s d ys /\ positions s d ys.
Proof.
  intros L P d ys.
  pose proof (site_application _ _ _ P) as Cursor.
  destruct (frozen_log _ (local_retained _ _ _ L) Cursor) as [_ [Eq [R [Cache _]]]].
  rewrite Eq in R,Cache. pose proof (cursors_limit _ Cursor) as B.
  split.
  - apply (restrict_log _ _ _ _ _ L B);try reflexivity;assumption.
  - apply (restrict_positions _ _ _ _ _ P (conj (le_n _) (proj2 B)));try reflexivity.
    exact (take_covered _ _ _ _ (site_committed _ _ _ P) (le_n _)).
Qed.
Lemma truncated_state s c xs k :
  local_log s c xs -> positions s c xs -> c_commit c < k <= c_last c ->
  let d := trim_to c k in let ys := firstn (k-1) xs in
  local_log s d ys /\ positions s d ys.
Proof.
  intros L P I d ys. pose proof (cursors_limit _ (site_application _ _ _ P)) as B.
  destruct (trim_valid c k (local_retained _ _ _ L) ltac:(lia)) as [_ [Eq [R [Cache _]]]].
  unfold d;rewrite Eq in R,Cache|- *. split.
  - apply (restrict_log _ _ _ _ _ L);try reflexivity;try assumption;lia.
  - apply (restrict_positions _ _ _ _ _ P);try reflexivity;[lia|].
    exact (take_covered s xs (k-1) (Nat.min (c_learned c) (k-1))
      (covered_down _ _ _ _ (site_learned _ _ _ P) (Nat.le_min_l _ _)) (Nat.le_min_r _ _)).
Qed.

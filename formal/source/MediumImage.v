Require Export Volume.
Local Opaque ids Quorum.

Definition anchored_at h a xs i :=
  In a (elections h) /\ shares_to xs (tapes h a) i.
Definition local_disk (s : scene) n := media_log s (present_point s n).
Definition stable_hard (s : scene) n := fixed_at (present_point s n).
Definition durable_size (s : scene) n := extent_at (present_point s n).
Definition installed (s : scene) o r :=
  let n := opt_self o in
  let b := recov_base r in
  let xs := local_disk s n in
  r = cut_view (stable_hard s n) b xs /\
  storage_shape o (stable_hard s n) b xs /\ covered s xs (cut b).

Lemma earlier_anchor h z a xs i :
  growth h z -> anchored_at h a xs i -> anchored_at z a xs i.
Proof.
  intros G [A Same]. split;[exact (growth_elections _ _ G _ A)|].
  exact (share_trans _ _ _ _ Same (share_prefix _ _ _ (growth_tape _ _ G _ A) (proj1 (proj2 Same)))).
Qed.
Lemma anchor_only h a xs i : anchored h a xs -> i <= length xs -> anchored_at h a xs i.
Proof. intros [A P] L. split;[exact A|now apply share_prefix]. Qed.
Lemma same_anchor h a xs ys i : anchored_at h a xs i -> shares_to xs ys i -> anchored_at h a ys i.
Proof. intros [A X] Y. split;[exact A|exact (share_trans _ _ _ _ (share_sym _ _ _ Y) X)]. Qed.
Lemma shorter_anchor h a xs i j : anchored_at h a xs i -> j <= i -> anchored_at h a xs j.
Proof. intros [A X] L. split;[exact A|now apply (short_share _ _ i)]. Qed.

Lemma grows_media h z p : growth h z -> represents h p -> media_log z p = media_log h p.
Proof.
  intros G Image. destruct (Nat.eq_dec (extent_at p) 0).
  - unfold media_log. now rewrite e.
  - destruct (Image ltac:(lia)) as [W L].
    exact (prefix_part _ _ _ (growth_tape _ _ G _ W) L).
Qed.
Lemma present_image s n : registry s -> represents s (present_point s n).
Proof. intro R. exact (current_represents _ _ _ _ _ (arrivals _ R) (le_n _)). Qed.
Lemma disk_same (s z : scene) n :
  registry s -> growth s z -> present_point z n = present_point s n -> local_disk z n = local_disk s n.
Proof. intros R G Now. unfold local_disk;rewrite Now;exact (grows_media _ _ _ G (present_image _ _ R)). Qed.
Lemma previous_install (s z : scene) o r :
  registry s -> growth s z -> present_point z (opt_self o) = present_point s (opt_self o) ->
  installed s o r -> installed z o r.
Proof.
  intros R G Eq [Image [Shape Index]]. unfold installed. cbn zeta.
  rewrite (disk_same _ _ _ R G Eq). unfold stable_hard. rewrite Eq.
  split;[exact Image|]. split;[exact Shape|exact (old_cover _ _ _ _ R G Index)].
Qed.

Lemma medium_length h p : represents h p -> length (media_log h p) = extent_at p.
Proof.
  intro P. unfold media_log. rewrite length_firstn. apply Nat.min_l.
  destruct (Nat.eq_dec (extent_at p) 0);[lia|exact (proj2 (P ltac:(lia)))].
Qed.
Lemma disk_length s n : registry s -> length (local_disk s n) = durable_size s n.
Proof. intro R. exact (medium_length _ _ (present_image s n R)). Qed.
Lemma disk_sourced s n : registry s ->
  sourced s (hard_term (stable_hard s n)) (local_disk s n).
Proof.
  intro R. destruct (Nat.eq_dec (extent_at (present_point s n)) 0) as [Empty|Live].
  - left. unfold local_disk,media_log. now rewrite Empty.
  - right. destruct (grounded _ _ _ (arrivals _ R) _ n (le_n _) ltac:(unfold present_point in *;lia))
      as [W [Top [T Order]]].
    exists (writer (present_point s n)). split;[split;[exact W|apply prefix_cut]|exact T].
Qed.
Lemma installed_state s o r : installed s o r -> recov_state r = stable_hard s (opt_self o).
Proof. intros [E _]. exact (f_equal recov_state E). Qed.

Theorem MediaRestart s o r :
  registry s -> options_ok o -> opt_initial o = genesis_mask s -> installed s o r ->
  let c := src_core_core o r in
  req_core_core o r /\ restored o r c /\ displays c (local_disk s (opt_self o)) /\
  operable c /\ stopped c = false /\ open_gate c /\
  covered s (local_disk s (opt_self o)) (c_commit c).
Proof.
  intros R O Same [Image [Shape Bound]] c.
  pose proof (readable _ _ _ R (disk_sourced s (opt_self o) R)) as Tape.
  rewrite <-Same in Tape.
  pose proof (ReopenVolume _ _ _ _ O Shape Tape) as Post. rewrite <-Image in Post.
  fold c in Post. destruct Post as [Q [Rest [Log [Valid [Live Free]]]]].
  split;[exact Q|]. split;[exact Rest|]. split;[exact Log|]. split;[exact Valid|].
  split;[exact Live|]. split;[exact Free|].
  rewrite (restart_frame o r c Rest);exact Bound.
Qed.

Theorem PresentSignature s a k n :
  registry s -> hard_term (stable_hard s n) = period a ->
  anchored_at s a (local_disk s n) k -> current_signature s a k n.
Proof.
  intros R Epoch [A [Local [Top Eq]]]. destruct (Nat.eq_dec k 0);[now left|].
  rewrite (disk_length _ _ R) in Local. unfold durable_size in Local.
  pose proof (present_image s n R) as P. destruct (P ltac:(lia)) as [W L].
  right. exists (moment s). split;[apply le_n|]. split;[exact Epoch|].
  split;[exact W|]. split;[auto|]. apply view_equal;[exact (Nat.le_trans _ _ _ Local L)|exact Top|].
  unfold local_disk,media_log in Eq. rewrite firstn_firstn,Nat.min_l in Eq by lia;exact Eq.
Qed.

Lemma media_unchanged_term s n h :
  fixed_extends (stable_hard s n) h ->
  let current := present_point s n in
  let q := medium_at h (writer current) (extent_at current) in
  changes_disk s current q /\ stable_grant current q.
Proof. intros [T V]. split;[split;[exact T|now left]|exact V]. Qed.

(* A shortening write must actually conflict. Both terms and occupied
   bytes here are indexed by the previous and incoming logical histories. *)
Lemma rewrite_image s a n xs :
  registry s -> anchored s a xs -> period a = hard_term (stable_hard s n) ->
  0 < length xs ->
  (length xs < durable_size s n -> ~ prefix_of xs (local_disk s n)) ->
  let q := medium_at (stable_hard s n) a (length xs) in
  changes_disk s (present_point s n) q /\ media_log s q = xs.
Proof.
  intros R [A [Size Copy]] Epoch Pos Conflict q.
  split;[|exact Copy]. split;[apply le_n|]. right. split;[exact A|].
  split.
  - change (hard_term (stable_hard s n) <= period a <= hard_term (stable_hard s n)). lia.
  - split;[split;[exact Pos|exact Size]|].
    destruct (le_dec (durable_size s n) (length xs)) as [L|Short];[now left|right].
    intro Same. apply Conflict;[lia|]. split;[rewrite disk_length by auto;lia|].
    pose proof (proj1 (present_image s n R ltac:(unfold durable_size in *;lia))) as W.
    unfold local_disk,media_log. rewrite firstn_firstn,Nat.min_l by (unfold durable_size in *;lia).
    rewrite <- (equal_view s a _ (length xs) (contents_exact _ R) A W Same). exact Copy.
Qed.

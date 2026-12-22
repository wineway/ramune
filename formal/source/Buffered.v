Require Export Reservations.
Local Opaque ids Quorum.

Record buffered (s : scene) o b xs v : Prop := {
  buffer_base : recov_base (current_image v) = b;
  buffer_prefix : prefix_of (local_disk s (opt_self o)) xs;
  buffer_queue : spool (stable_hard s (opt_self o)) xs (durable_size s (opt_self o)) (waiting v);
  buffer_author : waiting v <> [] -> exists a,
      anchored s a xs /\ period a = hard_term (stable_hard s (opt_self o))
}.

Lemma buffered_earlier s z o b xs v :
  registry s -> onward s z -> present_point z (opt_self o) = present_point s (opt_self o) ->
  buffered s o b xs v -> buffered z o b xs v.
Proof.
  intros R P Eq [Base Pref Queue Author]. pose proof (extended _ _ P) as G.
  constructor;[exact Base|now rewrite (disk_same _ _ _ R G Eq)| |].
  - unfold stable_hard,durable_size;now rewrite Eq.
  - intro Active. destruct (Author Active) as [a [A T]]. exists a.
    split;[exact (earlier_source _ _ _ _ G A)|unfold stable_hard;now rewrite Eq].
Qed.
Lemma buffered_idle s o b xs v :
  registry s -> local_disk s (opt_self o) = xs ->
  recov_base (current_image v) = b -> waiting v = [] ->
  buffered s o b xs v.
Proof.
  intros R Now Base Wait. constructor;[exact Base|rewrite Now;apply prefix_self| |contradiction].
  rewrite Wait. constructor. rewrite <-Now;exact (eq_sym (disk_length _ _ R)).
Qed.
Lemma buffer_complete s o b xs v :
  registry s -> buffered s o b xs v -> length xs <= durable_size s (opt_self o) ->
  local_disk s (opt_self o) = xs /\ waiting v = [].
Proof.
  intros R [Base [Size Copy] Queue Author] Full.
  rewrite (disk_length _ _ R) in Size,Copy.
  assert (End : durable_size s (opt_self o) = length xs) by lia.
  rewrite End,firstn_all in Copy. split;[symmetry;exact Copy|now apply (spool_empty _ _ _ _ Queue)].
Qed.
Lemma buffered_enqueue s o b xs ys v a w :
  buffered s o b xs v -> prefix_of xs ys ->
  anchored s a ys -> period a = hard_term (stable_hard s (opt_self o)) ->
  block (stable_hard s (opt_self o)) ys (length xs) (length ys) w ->
  buffered s o b ys (enqueue v w).
Proof.
  intros [Base Prefix Queue Old] Longer Leader T Write.
  constructor;[exact Base|exact (prefix_extend _ _ _ Prefix Longer)| |].
  - exact (spool_add _ _ _ _ _ _ Longer Queue Write).
  - intros _. exists a. now split.
Qed.
Lemma same_buffered s o b xs v u :
  current_image u = current_image v -> waiting u = waiting v ->
  buffered s o b xs v -> buffered s o b xs u.
Proof.
  intros I W [B P Q A]. constructor;[now rewrite I|exact P|now rewrite W|now rewrite W].
Qed.

Lemma view_write_append h b xs i j w :
  cut b <= i -> block h xs i j w ->
  next_disk (cut_view h b (firstn i xs)) w = cut_view h b (firstn j xs).
Proof.
  intros Bound [Op First L Top Batch State]. unfold next_disk,cut_view.
  cbn [recov_base recov_suffix]. rewrite Op,State,Batch. cbn [operation_append].
  unfold first_slot in First. rewrite First,Nat.sub_1_r. cbn [Nat.pred].
  fold (interval xs (cut b) i) (interval xs (cut b) j).
  rewrite firstn_all2 by (rewrite interval_size by lia;lia).
  rewrite (interval_join xs (cut b) i j ltac:(lia)). reflexivity.
Qed.

Lemma buffer_write s o b xs v w j :
  registry s -> installed s o (current_image v) -> buffered s o b xs v ->
  block (stable_hard s (opt_self o)) xs (durable_size s (opt_self o)) j w ->
  next_disk (current_image v) w = cut_view (stable_hard s (opt_self o)) b (firstn j xs).
Proof.
  intros R [Image [Shape Index]] [B [Size Copy] Queue A] Block.
  rewrite (disk_length _ _ R) in Copy. rewrite B in Image,Shape.
  pose proof (root_bounds _ _ _ (stored_root _ _ _ _ Shape)) as L.
  rewrite (disk_length _ _ R) in L. rewrite Image,<-Copy. now apply view_write_append.
Qed.

Lemma fresh_install (s z : scene) o b f xs :
  registry s -> growth s z -> stable_hard z (opt_self o) = f -> local_disk z (opt_self o) = xs ->
  storage_shape o f b xs -> covered s xs (cut b) -> installed z o (cut_view f b xs).
Proof.
  intros R G Epoch Copy Shape Index. unfold installed. cbn [cut_view recov_base].
  rewrite Copy,Epoch. split;[reflexivity|]. split;[exact Shape|exact (old_cover _ _ _ _ R G Index)].
Qed.
Lemma move_buffer s n a j :
  let z := disk_step s n (medium_at (stable_hard s n) a j) in
  stable_hard z n = stable_hard s n /\ local_disk z n = firstn j (tapes s a) /\
  durable_size z n = j.
Proof.
  intro z. unfold stable_hard,local_disk,durable_size,z. rewrite disk_here. repeat split.
Qed.

Theorem ConnectOrdinary s o b xs v w rest :
  registry s -> installed s o (current_image v) -> buffered s o b xs v ->
  storage_shape o (stable_hard s (opt_self o)) b xs ->
  waiting v = w::rest ->
  let n := opt_self o in let u := expose v w rest in
  exists z, registry z /\ by_owner n s z /\ decisions z = decisions s /\
    elections z = elections s /\ tapes z = tapes s /\
    stable_hard z n = stable_hard s n /\
    durable_size z n = durable_size s n + width w /\
    installed z o (current_image u) /\ buffered z o b xs u.
Proof.
  intros R Image Buf Shape Wait n u.
  pose proof (buffer_queue _ _ _ _ _ Buf) as Queue. rewrite Wait in Queue.
  destruct (buffer_author _ _ _ _ _ Buf ltac:(rewrite Wait;discriminate)) as [a [[A Copy] T]].
  inversion Queue as [|? j ? ? Block Next];subst.
  pose proof (block_live _ _ _ _ _ Block) as More.
  pose proof (block_bound _ _ _ _ _ Block) as Top.
  pose proof (prefix_extend _ _ _ (prefix_cut xs j) Copy) as P.
  pose proof (rewrite_image s a (opt_self o) (firstn j xs) R (conj A P) T
    ltac:(rewrite length_firstn;lia) ltac:(rewrite length_firstn;lia)) as Write.
  rewrite length_firstn,Nat.min_l in Write by lia.
  set (z := disk_step s (opt_self o) (medium_at (stable_hard s (opt_self o)) a j)).
  pose proof (disk_progress s (opt_self o) (medium_at (stable_hard s (opt_self o)) a j)) as Own.
  pose proof (extended _ _ (progress _ _ _ Own)) as G.
  destruct (move_buffer s (opt_self o) a j) as [Epoch [Log L]].
  fold z in G,Own,Epoch,Log,L.
  rewrite (prefix_part _ _ _ Copy Top) in Log.
  exists z. split.
  - exact (MediaArrival _ _ _ R (proj1 Write) ltac:(intros _ _;reflexivity)).
  - split;[exact Own|]. do 3 (split;[reflexivity|]).
    split;[exact Epoch|]. split;[unfold n;rewrite L,(block_size _ _ _ _ _ Block);reflexivity|].
    pose proof (buffer_write s _ _ _ _ _ _ R Image Buf Block) as Save.
    assert (Out : current_image u = cut_view (stable_hard s (opt_self o)) b (firstn j xs)) by exact Save.
    split.
    + rewrite Out. apply (fresh_install _ _ _ _ _ _ R G Epoch Log).
      * pose proof (root_bounds _ _ _ (stored_root _ _ _ _ (proj1 (proj2 Image)))) as Bound.
        rewrite (buffer_base _ _ _ _ _ Buf),(disk_length _ _ R) in Bound.
        apply (shape_prefix _ _ _ _ _ Shape (prefix_cut xs j)). rewrite length_firstn;lia.
      * pose proof (proj2 (proj2 Image)) as Index. rewrite (buffer_base _ _ _ _ _ Buf) in Index.
        apply (covered_copy _ _ _ _ Index). apply share_prefix;[|exact (covered_size _ _ _ Index)].
        destruct (buffer_prefix _ _ _ _ _ Buf) as [K E].
        unfold prefix_of;rewrite (disk_length s (opt_self o) R) in K,E |- *. split;[rewrite length_firstn;lia|].
        now rewrite firstn_firstn,Nat.min_l by lia.
    + constructor.
      * rewrite Out;reflexivity.
      * rewrite Log;apply prefix_cut.
      * rewrite Epoch,L;exact Next.
      * intros _. exists a. split;[exact (earlier_source _ _ _ _ G (conj A Copy))|now rewrite Epoch].
Qed.

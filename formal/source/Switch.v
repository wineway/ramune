Require Export BallotTime.
Local Opaque ids Quorum.

(* Sole writer with the previous prefix drained. The image can already
   be visible to a reboot before its callback has reached the core. *)
Definition prospective (s : scene) n f xs :=
  exists q, changes_disk s (present_point s n) q /\
    stable_grant (present_point s n) q /\
    fixed_at q = f /\ represents s q /\ media_log s q = xs.

Definition switching (s : scene) o v w f b xs :=
  In w (submissions v) /\
  ((waiting v = [w] /\
    next_disk (current_image v) w = cut_view f b xs /\
    prospective s (opt_self o) f xs) \/
   (waiting v = [] /\ In (io_id w) (reached v) /\
    stable_hard s (opt_self o) = f /\ local_disk s (opt_self o) = xs /\
    recov_base (current_image v) = b)).
Definition switch_vote (s : scene) n v f xs :=
  let c := campaign_id (hard_term f) n in
  (waiting v = [] -> candidacy s c (describes xs)) /\
  (waiting v <> [] -> hard_term (stable_hard s n) < hard_term f).

Lemma image_hard s n f : registry s -> fixed_extends (stable_hard s n) f ->
  prospective s n f (local_disk s n).
Proof.
  intros R E. exists (medium_at f (writer (present_point s n)) (durable_size s n)).
  destruct (media_unchanged_term _ _ _ E) as [Move V].
  split;[exact Move|]. split;[exact V|]. split;[reflexivity|].
  split;[exact (present_image _ _ R)|reflexivity].
Qed.
Lemma image_replace s n a xs :
  registry s -> anchored s a xs -> period a = hard_term (stable_hard s n) ->
  0 < length xs -> (length xs < durable_size s n -> ~prefix_of xs (local_disk s n)) ->
  prospective s n (stable_hard s n) xs.
Proof.
  intros R A Term Pos Clash. exists (medium_at (stable_hard s n) a (length xs)).
  destruct (rewrite_image _ _ _ _ R A Term Pos Clash) as [Move Bytes].
  split;[exact Move|]. split;[intros _ _;reflexivity|]. split;[reflexivity|].
  split;[intros _;exact (conj (proj1 A) (proj1 (proj2 A)))|exact Bytes].
Qed.

Lemma grow_represents h z q : growth h z -> represents h q -> represents z q.
Proof.
  intros G P L. destruct (P L) as [A X]. split;[exact (growth_elections _ _ G _ A)|].
  pose proof (longer_tip _ _ _ G A);lia.
Qed.
Lemma switch_later s z o v w f b xs :
  registry s -> onward s z -> present_point z (opt_self o) = present_point s (opt_self o) ->
  switching s o v w f b xs -> switching z o v w f b xs.
Proof.
  intros R P Eq [I [[Q [Change [q [Move [Stable [F [Valid Image]]]]]]]|[Q [Done [Hard [Log Base]]]]]].
  - pose proof (extended _ _ P) as G. split;[exact I|left]. split;[exact Q|]. split;[exact Change|].
    exists q. rewrite Eq,(grows_media _ _ _ G Valid). split.
    + exact (grow_change _ _ _ _ G (present_image _ _ R) Move).
    + split;[exact Stable|]. split;[exact F|]. split;[exact (grow_represents _ _ _ G Valid)|exact Image].
  - split;[exact I|right]. split;[exact Q|]. split;[exact Done|].
    rewrite (disk_same _ _ _ R (extended _ _ P) Eq). unfold stable_hard. now rewrite Eq.
Qed.
Lemma vote_later s z n v f xs :
  registry s -> onward s z -> present_point z n = present_point s n ->
  switch_vote s n v f xs -> switch_vote z n v f xs.
Proof.
  intros R P Eq [Ready Pending]. split;intro Mode.
  - exact (campaign_later _ _ _ _ R P (Ready Mode)).
  - unfold stable_hard;rewrite Eq;exact (Pending Mode).
Qed.

Lemma switch_queued s o v w f b xs :
  waiting v = [] -> next_disk (current_image v) w = cut_view f b xs ->
  prospective s (opt_self o) f xs -> switching s o (enqueue v w) w f b xs.
Proof. intros Empty Data Move. split;[now left|left]. split;[cbn [enqueue waiting];now rewrite Empty|auto]. Qed.

Theorem ConnectExclusive s o v w f b xs a rest :
  registry s -> switching s o v w f b xs ->
  storage_shape o f b xs -> covered s xs (cut b) ->
  waiting v = a::rest ->
  let n := opt_self o in let u := expose v a rest in
  exists z, registry z /\ by_owner n s z /\ decisions z = decisions s /\
    elections z = elections s /\ tapes z = tapes s /\
    fixed_extends (stable_hard s n) (stable_hard z n) /\
    stable_hard z n = f /\ local_disk z n = xs /\
    installed z o (current_image u) /\ switching z o u w f b xs /\
    (switch_vote s n v f xs -> switch_vote z n u f xs).
Proof.
  intros R [Pending [[Q [Data [q [Move [Stable [Hard [Valid Image]]]]]]]|[Q _]]] Shape Cover Wait n u;
    [|congruence].
  rewrite Q in Wait. injection Wait as E L. subst a rest.
  set (z := disk_step s (opt_self o) q).
  pose proof (MediaArrival s (opt_self o) q R Move Stable) as Z.
  pose proof (disk_progress s (opt_self o) q) as Owner.
  pose proof (extended _ _ (progress _ _ _ Owner)) as G.
  assert (Epoch : stable_hard z (opt_self o) = f) by
    (unfold stable_hard,z;now rewrite disk_here).
  assert (Log : local_disk z (opt_self o) = xs) by
    (unfold local_disk,z;rewrite disk_here;exact Image).
  exists z. split;[exact Z|]. split;[exact Owner|]. do 3 (split;[reflexivity|]).
  split.
  - unfold n,stable_hard,z. rewrite disk_here. exact (conj (proj1 Move) Stable).
  - split;[exact Epoch|]. split;[exact Log|].
    assert (Next : current_image u = cut_view f b xs) by exact Data.
    split.
    + rewrite Next. exact (fresh_install _ _ _ _ _ _ R G Epoch Log Shape Cover).
    + split.
      * split;[exact Pending|right]. split;[reflexivity|]. split;[now left|].
        split;[exact Epoch|]. split;[exact Log|]. now rewrite Next.
      * intros [_ Prior]. split.
        -- intros _. apply (self_arrival s (campaign_id (hard_term f) n) xs q R Z).
           ++ apply Prior;congruence.
           ++ unfold point_term;now rewrite Hard.
           ++ exact Image.
        -- intro Bad;exfalso;apply Bad;reflexivity.
Qed.

Theorem ExclusiveNotification s o v w f b xs :
  switching s o v w f b xs -> settled v -> In (io_id w) (reached v) ->
  waiting v = [] /\ stable_hard s (opt_self o) = f /\ local_disk s (opt_self o) = xs /\
  recov_base (current_image v) = b.
Proof.
  intros [_ [[Q _]|[Q [Seen Rest]]]] Clear Done.
  - exfalso;exact (Clear _ _ Q Done).
  - auto.
Qed.

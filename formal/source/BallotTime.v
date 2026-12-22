Require Export Buffered.
Local Opaque ids Quorum.

(* The first point in the candidate's term fixes its advertised version.
   Comparing two such events does not require a globally unique leader. *)
Definition candidacy (s : scene) c v :=
  exists i, i < moment s /\
    point_term (path_of s i (nominee c)) < period c /\
    point_term (path_of s (S i) (nominee c)) = period c /\
    sample_at s (path_of s (S i) (nominee c)) = v.

Theorem CampaignVersion s c u v :
  registry s -> candidacy s c u -> candidacy s c v -> u = v.
Proof.
  intros R [i [I [Old [Now U]]]] [j [J [Lower [Epoch V]]]].
  destruct (Nat.lt_trichotomy i j) as [Before|[->|Later]];[|congruence|].
  - pose proof (epoch_order _ _ _ (S i) j (nominee c) (arrivals _ R) Before ltac:(lia)). lia.
  - pose proof (epoch_order _ _ _ (S j) i (nominee c) (arrivals _ R) Later ltac:(lia)). lia.
Qed.
Lemma campaign_later s z c u :
  registry s -> onward s z -> candidacy s c u -> candidacy z c u.
Proof.
  intros R P [i [I [Low [High Version]]]]. exists i. split;[pose proof (later _ _ P);lia|].
  rewrite (current_version s z (S i) _ R P I),(preserved_media _ _ P _ I),
    (preserved_media s z P i ltac:(lia));auto.
Qed.

Lemma disk_description s n : registry s ->
  sample_at s (present_point s n) = describes (local_disk s n).
Proof.
  intro R. rewrite (end_version _ _ (present_image s n R)). unfold describes.
  rewrite disk_length by auto;reflexivity.
Qed.

Lemma self_arrival s c xs q :
  registry s -> registry (disk_step s (nominee c) q) ->
  point_term (present_point s (nominee c)) < period c ->
  point_term q = period c -> media_log s q = xs ->
  candidacy (disk_step s (nominee c) q) c (describes xs).
Proof.
  intros R Z T Epoch Bytes. set (z := disk_step s (nominee c) q) in *.
  pose proof (progress _ _ _ (disk_progress s (nominee c) q)) as P.
  exists (moment s). split;[apply le_n|].
  rewrite (preserved_media s z P _ (le_n _)). split;[exact T|].
  change (point_term (present_point z (nominee c)) = period c /\
    sample_at z (present_point z (nominee c)) = describes xs).
  rewrite (disk_description _ _ Z). unfold local_disk,z. rewrite disk_here.
  split;[exact Epoch|]. rewrite <-Bytes;reflexivity.
Qed.

Lemma ready_ballot s c v n :
  registry s -> hard_term (stable_hard s n) = period c ->
  hard_vote (stable_hard s n) = nominee c -> nominee c <> 0 ->
  at_least_version v (describes (local_disk s n)) -> ballot s c v n.
Proof.
  intros R T V Pos Fresh. exists (moment s). split;[apply le_n|]. split;[exact T|].
  split;[exact V|]. split;[exact Pos|]. fold (present_point s n).
  now rewrite (disk_description _ _ R).
Qed.

Lemma as_fresh v w :
  at_least_version v w <->
  v_term w < v_term v \/ (v_term w = v_term v /\ v_length w <= v_length v).
Proof. unfold at_least_version. rewrite fresh_spec;lia. Qed.
Lemma own_version v : at_least_version v v.
Proof. rewrite as_fresh. auto. Qed.
Lemma newer_version v w u : at_least_version v w -> at_least_version w u -> at_least_version v u.
Proof. rewrite !as_fresh;lia. Qed.

Lemma prefix_fresh s xs ys t :
  registry s -> sourced s t ys -> prefix_of xs ys ->
  at_least_version (describes ys) (describes xs).
Proof.
  intros R Source Copy. rewrite as_fresh. cbn [describes v_term v_length].
  pose proof (proj1 Copy) as Size.
  assert (Monotone : end_term xs <= end_term ys).
  { destruct (Nat.eq_dec (length xs) 0) as [Empty|NZ].
    - rewrite end_key,Empty;apply Nat.le_0_l.
    - destruct Source as [->|[a [[A P] _]]];[cbn in Size;lia|].
      pose proof (prefix_extend _ _ _ Copy P) as X.
      pose proof (time_ordered s a (length xs) (length ys) (provenance _ R) A ltac:(lia)
        (proj1 P)) as E.
      change (period (written_by (tapes s a) (length xs)) <=
        period (written_by (tapes s a) (length ys))) in E.
      unfold written_by in E.
      rewrite (prefix_at _ _ (length xs) X ltac:(lia)),(prefix_at _ _ (length ys) P ltac:(lia)) in E.
      rewrite !end_key,(proj2 (Nat.eqb_neq (length xs) 0) NZ),
        (proj2 (Nat.eqb_neq (length ys) 0) ltac:(lia)). exact E. }
  lia.
Qed.
Lemma earlier_term h c k :
  origins h -> In c (elections h) -> 1 <= k <= tip h c ->
  period (who h c k) = period c -> inherited h c < k.
Proof.
  intros O C K Eq. destruct (le_dec k (inherited h c)) as [Old|Later];[|lia].
  pose proof (copied _ O _ C k ltac:(lia)) as [_ [T _]]. lia.
Qed.
Lemma latest_term s c k xs :
  registry s -> leader_history s c xs -> 0 < k <= length xs ->
  term_of xs k = period c -> inherited s c < k.
Proof.
  intros R [A <-] L Epoch. apply (earlier_term _ _ _ (provenance _ R) A L).
  rewrite term_position,(proj2 (Nat.eqb_neq k 0) ltac:(lia)) in Epoch by lia. exact Epoch.
Qed.

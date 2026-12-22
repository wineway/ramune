Require Export Route RelateProposal.

Definition prefix_config c i :=
  project_suffix (at_cut (c_opt c) (c_base c)) (src_core_start c)
    (map (contents c) (seq (src_core_start c + 1) (i - src_core_start c))).
Definition config_result c i := (snd (prefix_config c i),fst (prefix_config c i)).

Lemma prefix_zero c : prefix_config c (src_core_start c) = at_cut (c_opt c) (c_base c).
Proof. unfold prefix_config. now rewrite Nat.sub_diag. Qed.

Lemma prefix_top c : prefix_config c (c_last c) = image_config (c_opt c) (image c).
Proof.
  unfold prefix_config, image_config,image,suffix. cbn [recov_base recov_suffix].
  now rewrite start_index.
Qed.

Lemma prefix_last c i : src_core_start c < i ->
  prefix_config c i =
    if src_entry_membership (contents c i) then (entry_config (contents c i),i)
    else prefix_config c (Nat.pred i).
Proof.
  intro Above. unfold prefix_config.
  replace (i - src_core_start c) with (S (Nat.pred i - src_core_start c)) by lia.
  rewrite seq_S,map_app,project_join,length_map,length_seq.
  replace (src_core_start c + 1 + (Nat.pred i - src_core_start c)) with i by lia.
  cbn [map project_suffix].
  now replace (S (src_core_start c + (Nat.pred i - src_core_start c))) with i by lia.
Qed.

Lemma cached_prefix c i n :
  src_core_start c <= i -> i <= n -> snd (prefix_config c n) <= i ->
  prefix_config c i = prefix_config c n.
Proof.
  intros A B. induction B as [|n B IH];[reflexivity|].
  rewrite (prefix_last c (S n) ltac:(lia)).
  destruct (src_entry_membership (contents c (S n))).
  - cbn [snd]. lia.
  - exact IH.
Qed.

Lemma cache_fast c i : cache_ok c -> src_core_start c <= i <= c_last c ->
  c_config_index c <= i -> config_result c i = (c_config_index c,c_config c).
Proof.
  intros Cache Bounds Hit. unfold cache_ok in Cache. rewrite <-prefix_top in Cache.
  assert (I : snd (prefix_config c (c_last c)) <= i) by (rewrite <- Cache;exact Hit).
  unfold config_result. rewrite (cached_prefix _ _ _ (proj1 Bounds) (proj2 Bounds) I), <- Cache.
  reflexivity.
Qed.

Definition seek_config c (p : nat * nat) : flow (nat * nat) (nat * configuration_t) :=
  let '(i,origin) := p in
  if src_core_start c <? i then
    if src_entry_membership (contents c i) then answer (i,entry_config (contents c i))
    else again (Nat.pred i,origin)
  else leave (i,origin).

Definition check_config c (p : nat * nat) :=
  let '(i,_) := p in
  req_core_start c /\
  if src_core_start c <? i then
    req_log_ring_at (c_log c) (mk_log_index i) /\ req_entry_membership (contents c i) /\
    if src_entry_membership (contents c i) then req_log_ring_at (c_log c) (mk_log_index i)
    else 0 < i
  else True.

Definition ending c (result : (nat * nat) + (nat * configuration_t)) :=
  match result with
  | inl _ => (snd (at_cut (c_opt c) (c_base c)),fst (at_cut (c_opt c) (c_base c)))
  | inr r => r
  end.

Lemma scan_config c i origin fuel :
  retained c -> src_core_start c <= i -> i < fuel ->
  cycle_safe fuel (seek_config c) (check_config c) (i,origin) /\
  ending c (cycle fuel (seek_config c) (i,origin)) = config_result c i.
Proof.
  revert i. induction fuel;intros i R Position Room;[lia|].
  cbn [cycle_safe cycle]. unfold check_config,seek_config at 1 2 3. cbn beta iota zeta.
  pose proof (start_defined c) as Start.
  destruct (Nat.ltb_spec0 (src_core_start c) i).
  - pose proof (proj1 (access_defined _ i (valid_ring _ R) ltac:(lia))) as Safe.
    unfold config_result. rewrite prefix_last by lia.
    destruct (src_entry_membership (contents c i)).
    + split; [split; [split; [auto|split; [auto|split; [exact I|auto]]]|exact I]|reflexivity].
    + destruct (IHfuel (Nat.pred i) R ltac:(lia) ltac:(lia)) as [Check Found].
      split; [split;[split;[auto|split;[auto|split;[exact I|lia]]]|exact Check]|exact Found].
  - split;[split; [split;auto|exact I]|].
    replace i with (src_core_start c) by lia. unfold config_result. now rewrite prefix_zero.
Qed.

Lemma config_at_general c i origin :
  retained c -> src_core_start c <= i <= c_last c ->
  (c_config_index c <= i -> config_result c i = (c_config_index c,c_config c)) ->
  req_core_config_at c i origin /\ src_core_config_at c i origin = config_result c i.
Proof.
  intros R Range Cache.
  unfold req_core_config_at,src_core_config_at.
  rewrite (proj2 (Nat.ltb_ge _ _) (proj1 Range)), (proj2 (Nat.ltb_ge _ _) (proj2 Range)).
  cbn [orb]. destruct (Nat.leb_spec0 (c_config_index c) i).
  - split;[split;[apply start_defined|exact I]|symmetry;auto].
  - destruct (scan_config c i origin (S i) R (proj1 Range) ltac:(lia)) as [Safe Result].
    match goal with |- context [cycle _ ?f _] => change f with (seek_config c) end.
    match goal with |- context [cycle_safe _ _ ?f _] => change f with (check_config c) end.
    destruct (cycle (S i) (seek_config c) (i,origin)) as [[j h]|r].
    + split.
      * split; [apply start_defined|]. split;[exact Safe|].
        split;[auto|]. destruct (present (c_base c));auto.
      * rewrite <- Result. unfold ending. destruct (c_base c);reflexivity.
    + split; [split;[apply start_defined|now split]|exact Result].
Qed.

Theorem ConfigurationAt c i origin :
  retained c -> cache_ok c -> src_core_start c <= i <= c_last c ->
  req_core_config_at c i origin /\ src_core_config_at c i origin = config_result c i.
Proof. intros. apply config_at_general;auto. now apply cache_fast. Qed.

Definition refreshed c :=
  let pos := prefix_config c (c_last c) in
  set_c_read (set_c_config (set_c_config_index c (snd pos)) (fst pos)) empty_pending_read.

Theorem RefreshSource c : retained c ->
  req_core_refresh c /\ src_core_refresh c = refreshed c /\
  cache_ok (src_core_refresh c) /\ c_read (src_core_refresh c) = empty_pending_read.
Proof.
  intro R. set (d := set_c_config_index c log_limit).
  assert (RD : retained d) by (destruct R;constructor;auto).
  destruct (config_at_general d (c_last d) (c_config_index d) RD
    ltac:(pose proof (live_range _ RD);lia)
    ltac:(intro Bad;exfalso;exact (Nat.lt_irrefl _ (Nat.le_lt_trans _ _ _ Bad (top_range _ RD)))))
    as [Def State].
  split; [exact Def|]. unfold src_core_refresh. fold d. cbn zeta.
  rewrite State. unfold config_result.
  split;[reflexivity|]. split;[|reflexivity].
  change ((fst (prefix_config c (c_last c)), snd (prefix_config c (c_last c)))
    = image_config (c_opt c) (image c)).
  rewrite prefix_top. symmetry. apply surjective_pairing.
Qed.

Require Export DecisionStep.
Local Opaque ids Quorum family_eq.

Lemma slot_view xs k i : 1 <= i <= k ->
  occupied (firstn k xs) i = occupied xs i.
Proof.
  intro I. unfold occupied. rewrite nth_firstn,(proj2 (Nat.ltb_lt (i-1) k) ltac:(lia));reflexivity.
Qed.

Lemma whole_view xs ys k :
  k <= length xs -> k <= length ys ->
  (forall i, 1 <= i <= k -> occupied xs i = occupied ys i) ->
  firstn k xs = firstn k ys.
Proof.
  intros L U At. apply nth_ext with (d:=missing) (d':=missing).
  - rewrite !length_firstn;lia.
  - intros i I. rewrite length_firstn in I. rewrite !nth_firstn,(proj2 (Nat.ltb_lt i k) ltac:(lia)).
    specialize (At (S i) ltac:(lia)). unfold occupied in At. now rewrite Nat.sub_1_r in At.
Qed.
Lemma equal_view h a b k :
  exact_history h -> In a (elections h) -> In b (elections h) ->
  TSame h a b k -> firstn k (tapes h a) = firstn k (tapes h b).
Proof.
  intros E A B Same. apply whole_view;[exact (proj1 Same)|exact (proj1 (proj2 Same))|].
  exact (same_items _ _ _ _ E A B Same).
Qed.
Lemma view_equal h a b k :
  k <= tip h a -> k <= tip h b ->
  firstn k (tapes h a) = firstn k (tapes h b) -> TSame h a b k.
Proof.
  intros A B Copy. split;[exact A|]. split;[exact B|].
  intros i I. unfold who,written_by. now rewrite <-(slot_view _ _ _ I), Copy,(slot_view _ _ _ I).
Qed.

Lemma end_key xs : end_term xs =
  if length xs =? 0 then 0 else period (written_by xs (length xs)).
Proof.
  induction xs using rev_ind;[reflexivity|].
  unfold end_term,erase,written_by,occupied. rewrite map_app. cbn [map]. rewrite last_last,length_app.
  cbn [length]. rewrite Nat.add_1_r,Nat.sub_1_r. cbn [Nat.pred].
  rewrite app_nth2 by lia. now rewrite Nat.sub_diag.
Qed.

Lemma end_version h p : represents h p ->
  sample_at h p = log_version (end_term (media_log h p)) (extent_at p).
Proof.
  intros H. unfold sample_at,media_log. rewrite end_key.
  destruct (Nat.eq_dec (extent_at p) 0) as [->|Pos];[reflexivity|].
  specialize (H ltac:(lia)). unfold tip in H. rewrite length_firstn,Nat.min_l by lia.
  unfold who,written_by. rewrite slot_view by lia;reflexivity.
Qed.

Lemma genesis_family h c : TInitialFamily h c.
Proof.
  split;[reflexivity|]. split;[reflexivity|].
  change (family_eq (family (founding (genesis_mask h))) [ids (genesis_mask h)] = true).
  unfold family,founding,Sets. cbn [cfg_voters cfg_next].
  rewrite mask_empty by reflexivity. apply family_same.
Qed.

Lemma destination_of_index s a i :
  registry s -> In a (elections s) -> i <= tip s a ->
  TDest s a i = successor_at s a i.
Proof.
  intros R A I. unfold TDest. destruct (Nat.eqb_spec i 0) as [->|Nonzero].
  - change (ids (genesis_mask s) = destination (founding (genesis_mask s))).
    unfold destination,founding,Voters_Successor. cbn [cfg_next cfg_voters].
    now rewrite mask_empty by reflexivity.
  - destruct (origin s a i (provenance _ R) A ltac:(lia)) as [U [Same _]].
    unfold successor_at,at_position,config_prefix.
    rewrite (equal_view _ _ _ _ (contents_exact _ R) A U Same). reflexivity.
Qed.

Definition anchored h a xs := In a (elections h) /\ prefix_of xs (tapes h a).
Definition sourced h t xs :=
  xs = [] \/ exists a, anchored h a xs /\ period a <= t.

Lemma earlier_source h z a xs : growth h z -> anchored h a xs -> anchored z a xs.
Proof.
  intros G [A P]. split;[exact (growth_elections _ _ G _ A)|].
  exact (prefix_extend _ _ _ P (growth_tape _ _ G _ A)).
Qed.
Lemma preserved_source h z t xs : growth h z -> sourced h t xs -> sourced z t xs.
Proof.
  intros G [E|[a [A T]]];[now left|right;exists a;split;[now apply (earlier_source h)|exact T]].
Qed.
Lemma source_weaken h t u xs ys : sourced h t ys -> prefix_of xs ys -> t <= u -> sourced h u xs.
Proof.
  intros [->|[a [[A L] T]]] P I.
  - left. destruct P as [L _]. destruct xs;[reflexivity|cbn in L;lia].
  - right. exists a. split;[split;[exact A|exact (prefix_extend _ _ _ P L)]|lia].
Qed.
Lemma readable s t xs : registry s -> sourced s t xs -> sound_tape (genesis_mask s) t xs.
Proof.
  intros R [->|[a [[A L] T]]];[split;[exact I|now split;constructor]|].
  exact (tape_prior _ _ _ _ _ (tape_format _ _ (all_candidates _ R _ A)) L T).
Qed.
Lemma stated_prefix h c a : prefix_of (tapes h c) (tapes h a) ->
  TSame h c a (tip h c).
Proof.
  intro P. apply view_equal;[apply le_n|exact (proj1 P)|].
  unfold tip. rewrite firstn_all. exact (eq_sym (proj2 P)).
Qed.

Lemma record_copy h a c i : prefix_of (tapes h c) (tapes h a) -> i <= tip h c ->
  cfg_position h c i = cfg_position h a i /\ antecedent h c i = antecedent h a i /\
  electorate h c i = electorate h a i /\ TDest h c i = TDest h a i.
Proof.
  intros P I. pose proof (cfg_before h a i) as Limit.
  assert (Copy : forall k, k <= i -> at_position h c k = at_position h a k).
  { intros k K. unfold at_position,config_prefix. unfold tip in I.
    rewrite (prefix_part _ _ k P ltac:(lia)). reflexivity. }
  split;[unfold cfg_position;now rewrite Copy|]. split.
  - unfold antecedent,cfg_position. unfold cfg_position in Limit.
    rewrite (Copy i (le_n _)),(Copy (snd (at_position h a i)-1) ltac:(lia));reflexivity.
  - split;[unfold electorate;now rewrite Copy|].
    unfold TDest. destruct (Nat.eqb_spec i 0);[reflexivity|].
    unfold who,written_by. unfold tip in I. rewrite (prefix_at _ _ i P ltac:(lia)). reflexivity.
Qed.

Lemma inherited_record h a c k :
  prefix_of (tapes h c) (tapes h a) -> inherited h c = tip h c ->
  1 <= k <= tip h c -> (inherited h a + 1 <= k -> who h a k = a) ->
  TRecord h a k -> TRecord h c k.
Proof.
  intros P Tail K Born.
  destruct (record_copy _ _ _ k P (proj2 K)) as [I [J [F D]]].
  destruct (record_copy _ _ _ (k-1) P ltac:(lia)) as [L [M [H V]]].
  unfold TRecord. rewrite I,J,F,D,L,M,H,V.
  destruct (Nat.eqb_spec (cfg_position h a k) k) as [Same|Different];[|auto].
  rewrite Tail,(proj2 (Nat.ltb_ge (tip h c) k) (proj2 K)).
  assert (Owner : who h c k = who h a k) by (exact (proj2 (proj2 (stated_prefix _ _ _ P)) _ K)).
  rewrite Owner. intros [Previous [Finite [Family Authored]]].
  split;[exact Previous|]. split;[exact Finite|]. split;[exact Family|].
  destruct (Nat.ltb_spec (inherited h a) k);[rewrite Born by lia;auto|exact Authored].
Qed.

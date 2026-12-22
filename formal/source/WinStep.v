Require Export TapeView.
Local Opaque ids Quorum family_eq who.

Definition key_update {A: Type} (f : key -> A) c v :=
  fun a => if key_eq_dec a c then v else f a.
Lemma key_now {A} (f : key -> A) c v : key_update f c v c = v.
Proof. unfold key_update. now destruct (key_eq_dec c c). Qed.
Lemma key_other {A} (f : key -> A) c v a : a <> c -> key_update f c v a = f a.
Proof. unfold key_update. intro. now destruct (key_eq_dec a c). Qed.

Definition at_least_version (v w : version) :=
  Certificates_Fresh (v_term v) (v_length v) (v_term w) (v_length w) = true.
Definition describes xs := log_version (end_term xs) (length xs).
Definition receipt_at (s : scene) c v n i :=
  i <= moment s /\ point_term (path_of s i n) = period c /\
  point_vote (path_of s i n) = nominee c /\ nominee c <> 0 /\
  at_least_version v (sample_at s (path_of s i n)).
Definition ballot (s : scene) c v n := exists i, receipt_at s c v n i.

Lemma older_receipt s z c v n i :
  registry s -> onward s z -> receipt_at s c v n i -> receipt_at z c v n i.
Proof.
  intros R P [T Rest]. split;[pose proof (later _ _ P);lia|].
  now rewrite (current_version _ _ _ _ R P T),(preserved_media _ _ P _ T).
Qed.
Lemma older_ballot s z c v n :
  registry s -> onward s z -> ballot s c v n -> ballot z c v n.
Proof. intros R P [i B]. exists i. now apply (older_receipt s). Qed.

Definition election (s : scene) c xs supporters_list when :=
  let version := fun n => sample_at s (path_of s (when n) n) in
  pause s (archive (genesis_mask s) (c::elections s) (decisions s)
    (key_update (winners s) c (victory (S (moment s)) (length xs) supporters_list version))
    (key_update (tapes s) c xs) (grants s)).

Lemma election_progress (s : scene) c xs voters when : ~ In c (elections s) ->
  by_owner (nominee c) s (election s c xs voters when).
Proof.
  intro New. constructor.
  - apply pause_onward.
    + constructor;[reflexivity|apply incl_tl,incl_refl|apply incl_refl| |].
      * intros a A. cbn [winners]. apply key_other. congruence.
      * intros a A. cbn [tapes]. rewrite key_other by congruence. apply prefix_self.
    + intros a [<-|A];[right|now left].
      unfold elected_at. cbn [winners]. now rewrite key_now.
    + auto.
  - intros;apply pause_now.
  - intros a Diff [<-|A];tauto.
  - intros a Diff. unfold election,pause. cbn [catalog tapes]. apply key_other;congruence.
  - auto.
Qed.

Lemma voted_contents s z c a i :
  registry s -> growth s z -> In a (elections s) -> tapes z a = tapes s a ->
  prefix_of (tapes z c) (tapes z a) -> 1 <= i <= tip z c ->
  command_at z c i = command_at z (who z c i) i.
Proof.
  intros R G A Same Copy I.
  assert (Size : 1 <= i <= tip s a) by
    (unfold tip in *;rewrite Same in Copy;unfold prefix_of in Copy;lia).
  destruct (origin _ _ _ (provenance _ R) A Size) as [W [[_ [T _]] _]].
  rewrite (proj2 (proj2 (stated_prefix _ _ _ Copy)) i I),(prefix_who _ _ _ _ G A Size).
  rewrite (prefix_bytes _ _ _ i G W ltac:(lia)).
  transitivity (command_at s a i);[|exact (contents_exact _ R _ A _ Size)].
  unfold command_at. rewrite Same in Copy. rewrite (prefix_at _ _ _ Copy I). reflexivity.
Qed.

Lemma voted_records s z c a :
  registry s -> growth s z -> In a (elections s) -> tapes z a = tapes s a ->
  prefix_of (tapes z c) (tapes z a) -> inherited z c = tip z c ->
  forall k, 1 <= k <= tip z c -> TRecord z c k.
Proof.
  intros R G A Same Copy Tail k K.
  assert (Size : 1 <= k <= tip s a) by
    (unfold tip in *;rewrite Same in Copy;unfold prefix_of in Copy;lia).
  apply (inherited_record z a c k Copy Tail K).
  - unfold inherited. rewrite (growth_winner _ _ G _ A),(prefix_who _ _ _ _ G A Size).
    intro. apply (current_slots _ _ (all_candidates _ R _ A)). split;auto;exact (proj2 Size).
  - exact (grow_record _ _ _ _ (provenance _ R) G A Size
      (family_records _ _ (all_candidates _ R _ A) _ Size)).
Qed.
Lemma recorded s : registry s -> TRecorded s.
Proof. intro R. destruct (proj1 (RegistryProjection _ R)) as [_ [_ [_ [_ [_ [T _]]]]]]. exact T. Qed.
Lemma elected_prior s z c a :
  registry s -> growth s z -> In a (elections s) -> tapes z a = tapes s a ->
  prefix_of (tapes z c) (tapes z a) -> inherited z c = tip z c ->
  period a < period c -> elected_at z c = S (moment s) ->
  0 < antecedent z c (inherited z c) ->
  exists d, In d (decisions z) /\ TInVote z c d /\ TDT z d < period c /\
    antecedent z c (inherited z c) <= position d /\ decision_time d < elected_at z c.
Proof.
  intros R G A Same Copy Tail Epoch Order.
  assert (Bound : inherited z c <= tip s a) by
    (rewrite Tail;unfold tip;rewrite Same in Copy;exact (proj1 Copy)).
  rewrite (proj1 (proj2 (record_copy z a c _ Copy (Nat.eq_le_incl _ _ Tail)))),
          (proj1 (proj2 (config_stable _ _ _ _ G A Bound))).
  intro Pos. destruct (AuthorEvidence _ _ _ (provenance _ R) (recorded _ R) A Bound Pos)
    as [d [D [[X Owner] [Term [Low [High _]]]]]].
  exists d. split;[exact (growth_decisions _ _ G _ D)|].
  split.
  - split;[exact High|]. split;[lia|].
    pose proof (end_bound _ _ (registered_endpoints _ R) D).
    rewrite (proj2 (proj2 (stated_prefix _ _ _ Copy)) (position d) ltac:(lia)).
    now rewrite (prefix_who s z a (position d) G A ltac:(lia)).
  - change (TDT z d) with (TDT s d). pose proof (commit_times _ _ _ (backed_by_media _ R) _ D).
    lia.
Qed.
Lemma elected_facts s z c xs voters when :
  registry s -> onward s z -> S (moment s) <= moment z -> node (nominee c) -> 0 < period c ->
  sourced s (period c - 1) xs ->
  (forall a, In a (elections s) -> tapes z a = tapes s a) ->
  tapes z c = xs ->
  winners z c = victory (S (moment s)) (length xs) voters
    (fun n => sample_at s (path_of s (when n) n)) ->
  Quorum (family (fst (latest (genesis_mask s) xs))) voters = true ->
  (forall n, In n voters -> receipt_at s c (describes xs) n (when n)) ->
  new_vote z c.
Proof.
  intros R P Later Node Epoch History Earlier Self Won Support Ballots.
  pose proof (extended _ _ P) as G.
  assert (Tail : inherited z c = tip z c) by (unfold inherited,tip;now rewrite Won,Self).
  assert (Order : elected_at z c = S (moment s)) by (unfold elected_at;now rewrite Won).
  assert (End : TLast z c = end_term xs) by
    (rewrite end_key;unfold TLast;rewrite Tail;unfold tip;change (who z c) with (written_by (tapes z c));now rewrite Self).
  assert (Voters : supporters z c = voters) by (unfold supporters;now rewrite Won).
  assert (Inherit : 0 < tip z c -> exists a, In a (elections s) /\
    period a < period c /\ prefix_of (tapes z c) (tapes z a)).
  { unfold tip. rewrite Self. intro Size. destruct History as [->|[a [[A B] T]]].
    - cbn in Size;lia.
    - exists a. rewrite Earlier by auto. split;[exact A|split;[lia|exact B]]. }
  split.
  - constructor.
    + exact Node.
    + exact Epoch.
    + lia.
    + intros;lia.
    + rewrite Tail. intro Size. destruct (Inherit Size) as [a [A [T Copy]]].
      exists a. split;[exact (growth_elections _ _ G _ A)|split;[exact T|now apply stated_prefix]].
    + intros k K. destruct (Inherit ltac:(lia)) as [a [A [T Copy]]].
      exact (voted_contents _ _ _ _ _ R G A (Earlier _ A) Copy K).
    + rewrite Self,(growth_genesis _ _ G).
      exact (readable _ _ _ R (source_weaken _ _ (period c) _ _ History (prefix_self _) ltac:(lia))).
    + apply genesis_family.
    + intros k K. destruct (Inherit ltac:(lia)) as [a [A [T Copy]]].
      exact (voted_records _ _ _ _ R G A (Earlier _ A) Copy Tail _ K).
    + intro Positive.
      pose proof (cfg_before z c (cfg_position z c (inherited z c)-1)).
      pose proof (cfg_before z c (inherited z c)).
      assert (L : 0 < tip z c) by (unfold antecedent in Positive;lia).
      destruct (Inherit L) as [a [A [T Copy]]].
      exact (elected_prior _ _ _ _ R G A (Earlier _ A) Copy Tail T Order Positive).
    + unfold TEF,electorate,at_position. rewrite Voters,Tail. unfold tip.
      rewrite Self,latest_at_end,(growth_genesis _ _ G). exact Support.
    + rewrite Voters. intros n N. unfold sampled_term,sampled_size.
      rewrite End,Tail,Won. unfold tip. rewrite Self. exact (proj2 (proj2 (proj2 (proj2 (Ballots _ N))))).
  - split.
    + rewrite Order;exact Later.
    + rewrite Voters. intros n N. destruct (Ballots n N) as [I [Term [Vote [Positive _]]]].
      exists (when n). split;[lia|]. rewrite (current_version _ _ _ _ R P I),(preserved_media _ _ P _ I).
      unfold version_of. rewrite Won. auto.
Qed.
Definition leader_history (s : scene) c xs :=
  In c (elections s) /\ tapes s c = xs.

Theorem ElectionArrival s c xs voters :
  registry s -> node (nominee c) -> 0 < period c ->
  ~ In c (elections s) -> sourced s (period c - 1) xs ->
  Quorum (family (fst (latest (genesis_mask s) xs))) voters = true ->
  (forall n, In n voters -> ballot s c (describes xs) n) ->
  exists when, let z := election s c xs voters when in
    registry z /\ by_owner (nominee c) s z /\ leader_history z c xs /\
    (forall m, present_point z m = present_point s m) /\ decisions z = decisions s /\
    (forall a, In a (elections z) -> a = c \/ In a (elections s)).
Proof.
  intros R Identity Epoch New History Support Ballots.
  destruct (finite_times voters (receipt_at s c (describes xs)) Ballots) as [when Proofs].
  exists when. set (z := election s c xs voters when).
  pose proof (election_progress s c xs voters when New) as O.
  pose proof (progress _ s z O) as P.
  pose proof (extended _ _ P) as G.
  assert (Log : tapes z c = xs) by (unfold z,election,pause;cbn [catalog tapes];apply key_now).
  assert (Old : forall a, In a (elections s) -> tapes z a = tapes s a).
  { intros a A. unfold z,election,pause;cbn [catalog tapes]. apply key_other;congruence. }
  split.
  - apply (ExtendRegistry s z R P (pause_chronology _ _ R G eq_refl)).
    + intros a [<-|A].
      * right. apply (elected_facts s z c xs voters when R P (le_n _) Identity Epoch History Old Log);
          [|exact Support|exact Proofs].
        unfold z,election,pause;cbn [catalog winners];apply key_now.
      * left. split;[exact A|exact (untouched_tape _ _ _ R G A (Old _ A))].
    + intros;now left.
    + exact (append_only _ R).
  - split;[exact O|]. split;[split;[now left|exact Log]|].
    split;[intro;apply pause_now|]. split;[reflexivity|]. intros a [<-|A];auto.
Qed.

Require Export Survival.
Local Opaque ids.

Definition shares_to {A : Type} (xs ys : list A) n :=
  n <= length xs /\ n <= length ys /\ firstn n xs = firstn n ys.
Definition prefix_of {A : Type} (xs ys : list A) :=
  length xs <= length ys /\ firstn (length xs) ys = xs.

Lemma prefix_self {A} (xs : list A) : prefix_of xs xs.
Proof. split;[apply le_n|apply firstn_all]. Qed.
Lemma prefix_cut {A} (xs : list A) k : prefix_of (firstn k xs) xs.
Proof. unfold prefix_of. rewrite length_firstn. split;[lia|].
  destruct (le_dec k (length xs)).
  - now rewrite Nat.min_l.
  - rewrite Nat.min_r by lia. rewrite firstn_all,firstn_all2 by lia;reflexivity.
Qed.
Lemma prefix_part {A} (xs ys : list A) n :
  prefix_of xs ys -> n <= length xs -> firstn n ys = firstn n xs.
Proof.
  intros [Bound E] I. rewrite <- E. rewrite firstn_firstn,Nat.min_l by lia. reflexivity.
Qed.
Lemma prefix_extend {A} (xs ys zs : list A) : prefix_of xs ys -> prefix_of ys zs -> prefix_of xs zs.
Proof.
  intros [A1 B] R. split;[unfold prefix_of in R;lia|].
  rewrite (prefix_part _ _ _ R A1). exact B.
Qed.
Lemma prefix_app {A} (xs ys : list A) : prefix_of xs (xs ++ ys).
Proof.
  split;[rewrite length_app;lia|]. rewrite firstn_app, Nat.sub_diag,firstn_all. now rewrite app_nil_r.
Qed.
Lemma prefix_at x y i : prefix_of x y -> 1 <= i <= length x -> occupied y i = occupied x i.
Proof.
  intros [L H] I. unfold occupied.
  rewrite <-H,nth_firstn,(proj2 (Nat.ltb_lt (i-1) (length x)) ltac:(lia));reflexivity.
Qed.

(* Extending a history leaves every earlier, in-domain observation intact.
   A tape can grow in place. New keys may arrive in any term order. *)
Record growth (h z : ledger) : Prop := {
  growth_genesis : genesis_mask z = genesis_mask h;
  growth_elections : incl (elections h) (elections z);
  growth_decisions : incl (decisions h) (decisions z);
  growth_winner : forall a, In a (elections h) -> winners z a = winners h a;
  growth_tape : forall a, In a (elections h) -> prefix_of (tapes h a) (tapes z a)
}.

Lemma unchanged_history h : growth h h.
Proof. constructor;auto using incl_refl,prefix_self. Qed.
Lemma longer_history h g z : growth h g -> growth g z -> growth h z.
Proof.
  intros A B. constructor.
  - now rewrite (growth_genesis _ _ B),(growth_genesis _ _ A).
  - exact (incl_tran (growth_elections _ _ A) (growth_elections _ _ B)).
  - exact (incl_tran (growth_decisions _ _ A) (growth_decisions _ _ B)).
  - intros a W. rewrite (growth_winner _ _ B a (growth_elections _ _ A a W)).
    exact (growth_winner _ _ A a W).
  - intros a W. exact (prefix_extend _ _ _ (growth_tape _ _ A a W)
      (growth_tape _ _ B a (growth_elections _ _ A a W))).
Qed.
Lemma longer_tip h z a : growth h z -> In a (elections h) -> tip h a <= tip z a.
Proof. intros G A. exact (proj1 (growth_tape _ _ G _ A)). Qed.
Lemma prefix_who h z a i : growth h z -> In a (elections h) ->
  1 <= i <= tip h a -> who z a i = who h a i.
Proof. intros G A I. unfold who,written_by. now rewrite (prefix_at _ _ _ (growth_tape _ _ G _ A) I). Qed.
Lemma prefix_bytes h z a i : growth h z -> In a (elections h) ->
  1 <= i <= tip h a -> command_at z a i = command_at h a i.
Proof. intros G A I. unfold command_at. now rewrite (prefix_at _ _ _ (growth_tape _ _ G _ A) I). Qed.
Lemma prefix_config_at h z a i : growth h z -> In a (elections h) ->
  i <= tip h a -> at_position z a i = at_position h a i.
Proof.
  intros G A I. unfold at_position,config_prefix.
  now rewrite (growth_genesis _ _ G),(prefix_part _ _ _ (growth_tape _ _ G _ A) I).
Qed.
Lemma cfg_before h a i : cfg_position h a i <= i.
Proof.
  unfold cfg_position,at_position,config_prefix.
  pose proof (project_bound (founding (genesis_mask h),0) 0
    (erase (firstn i (tapes h a))) (le_n 0)) as L.
  unfold erase in L. rewrite length_map,length_firstn in L. unfold erase;lia.
Qed.
Lemma config_stable h z a i : growth h z -> In a (elections h) -> i <= tip h a ->
  cfg_position z a i = cfg_position h a i /\
  antecedent z a i = antecedent h a i /\
  electorate z a i = electorate h a i /\ successor_at z a i = successor_at h a i.
Proof.
  intros G A I. pose proof (cfg_before h a i).
  pose proof (prefix_config_at _ _ _ _ G A I) as E.
  unfold cfg_position,antecedent,electorate,successor_at. unfold cfg_position.
  rewrite E,(prefix_config_at h z a (snd (at_position h a i)-1) G A
    ltac:(unfold cfg_position in *;lia)). repeat split.
Qed.
Lemma grow_same h z a b k :
  growth h z -> In a (elections h) -> In b (elections h) ->
  TSame h a b k -> TSame z a b k.
Proof.
  intros G A B [X [Y E]]. pose proof (longer_tip _ _ _ G A). pose proof (longer_tip _ _ _ G B).
  split;[lia|]. split;[lia|]. intros i I.
  rewrite (prefix_who h z a i G A ltac:(lia)),(prefix_who h z b i G B ltac:(lia)). now apply E.
Qed.
Lemma before_same h z a b k :
  growth h z -> In a (elections h) -> In b (elections h) ->
  k <= tip h a -> k <= tip h b -> TSame z a b k -> TSame h a b k.
Proof.
  intros G A B X Y [_ [_ E]]. split;[auto|]. split;[auto|]. intros i I.
  rewrite <-(prefix_who h z a i G A ltac:(lia)),<-(prefix_who h z b i G B ltac:(lia)). now apply E.
Qed.

Lemma grow_destination h z a i :
  origins h -> growth h z -> In a (elections h) -> i <= tip h a ->
  TDest z a i = TDest h a i.
Proof.
  intros O G A L. unfold TDest. destruct (Nat.eqb_spec i 0).
  - unfold founding_set. now rewrite (growth_genesis _ _ G).
  - destruct (origin h a i O A ltac:(lia)) as [U [[_ [Size _]] _]].
    rewrite (prefix_who h z a i G A ltac:(lia)). exact (proj2 (proj2 (proj2 (config_stable _ _ _ _ G U Size)))).
Qed.

Lemma grow_end h z a :
  growth h z -> In a (elections h) -> TShape h -> TLast z a = TLast h a.
Proof.
  intros G A S. pose proof (tail_bound _ _ S A) as T.
  assert (E : inherited z a = inherited h a) by (unfold inherited;now rewrite (growth_winner _ _ G a A)).
  unfold TLast. rewrite E. destruct (Nat.eqb_spec (inherited h a) 0);[reflexivity|].
  now rewrite (prefix_who h z a (inherited h a) G A ltac:(lia)).
Qed.

Lemma grow_record h z a k :
  origins h -> growth h z -> In a (elections h) -> 1 <= k <= tip h a ->
  TRecord h a k -> TRecord z a k.
Proof.
  intros O G A I.
  destruct (config_stable h z a k G A (proj2 I)) as [C [J [F After]]].
  destruct (config_stable h z a (k-1) G A ltac:(lia)) as [B [P [V _]]].
  pose proof (grow_destination _ _ _ _ O G A (proj2 I)) as Dest.
  pose proof (grow_destination h z a (k-1) O G A ltac:(lia)) as Old.
  unfold TRecord. rewrite C,J,F,B,P,V,Dest,Old.
  destruct (Nat.eqb _ _);[|auto].
  assert (E : inherited z a = inherited h a) by (unfold inherited;now rewrite (growth_winner _ _ G _ A)).
  rewrite E. destruct (Nat.ltb _ _).
  - intros [Prior [Finite [Voters [d [D [Owner [Cap Pub]]]]]]].
    split;[auto|]. split;[auto|]. split;[auto|].
    exists d. split;[exact (growth_decisions _ _ G _ D)|]. unfold TPublishedAt.
    rewrite J,Old,Dest,F. auto.
  - destruct (origin _ _ _ O A I) as [W [[_ [Limit _]] _]].
    destruct (config_stable _ _ _ _ G W Limit) as [X [Y _]].
    rewrite (prefix_who _ _ _ _ G A I). cbn zeta. now rewrite X,Y.
Qed.

Lemma grow_in_time h z i p :
  growth h z -> in_time h i p -> in_time z i p.
Proof.
  intros G Active L. destruct (Active L) as [A [I [T N]]].
  split;[exact (growth_elections _ _ G _ A)|]. split;[pose proof (longer_tip _ _ _ G A);lia|].
  split;[exact T|]. unfold elected_at. rewrite (growth_winner _ _ G _ A). exact N.
Qed.

Lemma grow_change h z p q :
  growth h z -> represents h p -> changes_disk h p q -> changes_disk z p q.
Proof.
  intros G Prev [T [Eq|[Key [Term [Bound Cut]]]]];split;try assumption;[auto|].
  right. split;[exact (growth_elections _ _ G _ Key)|]. split;[exact Term|].
  split;[pose proof (longer_tip _ _ _ G Key);lia|].
  destruct (le_dec (extent_at p) (extent_at q));[auto|]. right.
  destruct (Prev ltac:(lia)) as [A Size]. intro Same.
  pose proof (before_same _ _ _ _ _ G Key A (proj2 Bound) ltac:(lia) Same).
  destruct Cut;auto;lia.
Qed.

Lemma grow_signed h z p d : growth h z -> In (custodian d) (elections h) ->
  signed h p d -> signed z p d.
Proof.
  intros G A [T [B [Bound Copy]]]. split;[exact T|]. split;[exact (growth_elections _ _ G _ B)|].
  split;[pose proof (longer_tip _ _ _ G B);lia|now apply (grow_same h)].
Qed.

Lemma grow_version h z p :
  growth h z -> represents h p -> sample_at z p = sample_at h p.
Proof.
  intros G Active. unfold sample_at. destruct (Nat.eqb_spec (extent_at p) 0);[reflexivity|].
  destruct (Active ltac:(lia)) as [W L]. now rewrite (prefix_who h z _ (extent_at p) G W ltac:(lia)).
Qed.

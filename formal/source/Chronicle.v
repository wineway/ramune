Require Export Archive.
Local Opaque ids tip who electorate antecedent.

Record onward (s z : scene) : Prop := {
  extended : growth s z;
  later : moment s <= moment z;
  preserved_media : forall i, i <= moment s -> path_of z i = path_of s i;
  later_election : forall a, In a (elections z) -> In a (elections s) \/ moment s < elected_at z a;
  later_decision : forall d, In d (decisions z) -> In d (decisions s) \/ moment s < decision_time d
}.

Lemma unchanged_scene s : onward s s.
Proof. constructor;auto using unchanged_history. Qed.

Lemma onward_trans s g z : onward s g -> onward g z -> onward s z.
Proof.
  intros [P A X C E] [Q B Y D F]. constructor.
  - now apply (longer_history _ g).
  - lia.
  - intros i I. rewrite Y by lia. now apply X.
  - intros a W. destruct (D _ W) as [Old|New];[|right;lia].
    unfold elected_at. rewrite (growth_winner _ _ Q _ Old). exact (C _ Old).
  - intros d M. destruct (F _ M) as [Old|New];[now apply E|right;lia].
Qed.

(* Isolate the effect on other owners. In particular, another owner cannot
   be responsible for growth of a currently serving replica's tape. *)
Record by_owner n (s z : scene) : Prop := {
  progress : onward s z;
  left_alone : forall m, m <> n -> path_of z (moment z) m = path_of s (moment s) m;
  other_wins : forall c, nominee c <> n -> In c (elections z) -> In c (elections s);
  other_log : forall c, nominee c <> n -> tapes z c = tapes s c;
  other_cert : forall d, nominee (custodian d) <> n -> In d (decisions z) -> In d (decisions s)
}.

Lemma stutter_owner n s : by_owner n s s.
Proof. constructor;auto using unchanged_scene. Qed.
Lemma owner_trans n s g z : by_owner n s g -> by_owner n g z -> by_owner n s z.
Proof.
  intros [P A W B D] [Q C E F L]. constructor;[now apply (onward_trans _ g)| | | |].
  - intros;now rewrite C,A.
  - intros;auto.
  - intros;now rewrite F,B.
  - intros;auto.
Qed.

Lemma current_version s z i n : registry s -> onward s z -> i <= moment s ->
  sample_at z (path_of z i n) = sample_at s (path_of s i n).
Proof.
  intros R P I. rewrite (preserved_media _ _ P _ I).
  exact (grow_version _ _ _ (extended _ _ P) (current_represents _ _ _ _ _ (arrivals _ R) I)).
Qed.

Lemma old_ballot s z c n :
  registry s -> onward s z -> In c (elections s) ->
  ballot_evidence s (path_of s) c n -> ballot_evidence z (path_of z) c n.
Proof.
  intros R P C [i [I [T [V [Key Version]]]]].
  pose proof (vote_times _ _ _ (backed_by_media _ R) c C).
  assert (Time : i <= moment s) by lia.
  exists i. unfold version_of,elected_at in *. rewrite (growth_winner _ _ (extended _ _ P) c C).
  rewrite (current_version _ _ _ _ R P Time),(preserved_media _ _ P _ Time). auto.
Qed.

Lemma old_signature s z d n :
  registry s -> onward s z -> In d (decisions s) ->
  signed_before s (path_of s) d n -> signed_before z (path_of z) d n.
Proof.
  intros R P D [i [I Sign]]. pose proof (commit_times _ _ _ (backed_by_media _ R) d D).
  exists i. split;[exact I|]. rewrite (preserved_media s z P i ltac:(lia)).
  exact (grow_signed _ _ _ _ (extended _ _ P) (decision_owner _ _ (all_direct _ R _ D)) Sign).
Qed.

Lemma old_direct h z d : growth h z -> direct_facts h d -> direct_facts z d.
Proof.
  intros G [C [T [Size I]] Order V].
  pose proof (growth_winner _ _ G _ C) as Same.
  constructor.
  - exact (growth_elections _ _ G _ C).
  - unfold inherited in *. rewrite Same. pose proof (longer_tip _ _ _ G C). lia.
  - unfold elected_at;rewrite Same;exact Order.
  - unfold TCF. rewrite (proj1 (proj2 (proj2 (config_stable _ _ _ _ G C I)))). exact V.
Qed.

Lemma old_epoch h z c i : growth h z -> In c (elections h) -> i <= tip h c ->
  (0 < antecedent h c i -> exists d, In d (decisions h) /\ TInVote h c d /\
    TDT h d < period c /\ antecedent h c i <= position d /\ decision_time d < elected_at h c) ->
  (0 < antecedent z c i -> exists d, In d (decisions z) /\ TInVote z c d /\
    TDT z d < period c /\ antecedent z c i <= position d /\ decision_time d < elected_at z c).
Proof.
  intros G A I Cert. rewrite (proj1 (proj2 (config_stable _ _ _ _ G A I))).
  intro Pos. destruct (Cert Pos) as [d [D [[Size [L Key]] [Term [B T]]]]].
  exists d. split;[exact (growth_decisions _ _ G _ D)|].
  unfold TInVote,THas,inherited,elected_at in *. rewrite (growth_winner _ _ G _ A).
  pose proof (longer_tip _ _ _ G A). rewrite (prefix_who h z c (position d) G A ltac:(lia)).
  split;[split;[exact Size|split;[lia|auto]]|auto].
Qed.
Definition extension_facts (s : scene) (z : ledger) c :=
  sound_tape (genesis_mask z) (period c) (tapes z c) /\
  forall k, tip s c < k <= tip z c ->
    who z c k = c /\ TRecord z c k.

Lemma previous_facts s z c :
  registry s -> growth s z -> In c (elections s) ->
  extension_facts s z c -> candidate_facts z c.
Proof.
  intros R G C [Legal Extend]. pose proof (provenance _ R) as O.
  destruct (all_candidates _ R _ C) as [Identity Term Size Born Received Exact Format Init
    Records Previous Votes Fresh].
  assert (Tail : inherited z c = inherited s c) by
    (unfold inherited;now rewrite (growth_winner _ _ G _ C)).
  pose proof (longer_tip _ _ _ G C).
  constructor.
  - exact Identity.
  - exact Term.
  - lia.
  - intros k K. destruct (le_dec k (tip s c)).
    + rewrite (prefix_who s z c k G C ltac:(lia)). apply Born;lia.
    + exact (proj1 (Extend k ltac:(lia))).
  - rewrite Tail. intro Live. destruct (Received Live) as [a [A [T Copy]]].
    exists a. split;[exact (growth_elections _ _ G _ A)|]. split;[exact T|now apply (grow_same s)].
  - intros i I. destruct (le_dec i (tip s c)) as [Old|New].
    + destruct (origin s c i O C ltac:(lia)) as [W [[_ [Bound _]] _]].
      rewrite (prefix_bytes s z c i G C ltac:(lia)),(prefix_who s z c i G C ltac:(lia)).
      rewrite (prefix_bytes s z _ i G W ltac:(lia)). apply Exact;lia.
    + now rewrite (proj1 (Extend i ltac:(lia))).
  - exact Legal.
  - destruct (config_stable s z c 0 G C (Nat.le_0_l _)) as [K [J [F _]]].
    unfold TInitialFamily,founding_set. rewrite K,J,F,(growth_genesis _ _ G). exact Init.
  - intros k K. destruct (le_dec k (tip s c)).
    + exact (grow_record s z c k O G C ltac:(lia) (Records k ltac:(lia))).
    + exact (proj2 (Extend k ltac:(lia))).
  - rewrite Tail. exact (old_epoch _ _ _ _ G C Size Previous).
  - unfold TEF,supporters. rewrite (growth_winner _ _ G _ C),Tail,
      (proj1 (proj2 (proj2 (config_stable _ _ _ _ G C Size)))). exact Votes.
  - unfold sampled_term,sampled_size,supporters. rewrite (growth_winner _ _ G _ C),Tail,
      (grow_end _ _ _ G C (shape _ O)). exact Fresh.
Qed.

Lemma untouched_tape s z c :
  registry s -> growth s z -> In c (elections s) ->
  tapes z c = tapes s c -> extension_facts s z c.
Proof.
  intros R G C Same. split.
  - rewrite Same,(growth_genesis _ _ G). exact (tape_format _ _ (all_candidates _ R _ C)).
  - intros k [L U]. change (k <= length (tapes z c)) in U. rewrite Same in U.
    change (tip s c < k) in L. exact (False_rect _ (Nat.lt_irrefl k (Nat.le_lt_trans _ _ _ U L))).
Qed.

Lemma chronology_kept s z :
  registry s -> onward s z ->
  (forall i, moment s < i <= moment z -> forall n, in_time z i (path_of z i n)) ->
  (forall i, moment s <= i < moment z -> forall n, changes_disk z (path_of z i n) (path_of z (S i) n)) ->
  (forall i n, i <= moment z -> point_vote (path_of z i n) <> 0 ->
    grants z (point_term (path_of z i n)) n =
      campaign_id (point_term (path_of z i n)) (point_vote (path_of z i n))) ->
  (forall i n, i <= moment z -> stable_grant (path_of z i n) (path_of z (moment z) n)) ->
  chronology z (path_of z) (moment z).
Proof.
  intros R P New Change Stamp Stable. pose proof (arrivals _ R) as Time.
  pose proof (extended _ _ P) as G.
  constructor;[| |exact Stamp|exact Stable].
  - intros i n I. destruct (le_dec i (moment s));[|apply New;lia].
    rewrite (preserved_media _ _ P _ l). exact (grow_in_time _ _ _ _ G (grounded _ _ _ Time _ n l)).
  - intros i n I. destruct (lt_dec i (moment s));[|apply Change;lia].
    rewrite (preserved_media s z P i ltac:(lia)),(preserved_media s z P (S i) l).
    exact (grow_change _ _ _ _ G (current_represents s (path_of s) (moment s) i n Time ltac:(lia)) (physical _ _ _ Time _ n l)).
Qed.

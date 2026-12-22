Require Export DiskStep.
Local Opaque Quorum ids tip who electorate.

Definition proof_at h p a k :=
  point_term p = period a /\ In (writer p) (elections h) /\
  k <= extent_at p <= tip h (writer p) /\ TSame h (writer p) a k.
Definition attested (s : scene) a k n :=
  exists i, i <= moment s /\ proof_at s (path_of s i n) a k.
Definition current_signature (s : scene) a k n :=
  k = 0 \/ attested s a k n.
Definition cutoff h a i :=
  forall d, In d (decisions h) -> custodian d = a -> position d <= i.

Lemma attest_lower s a j k n :
  current_signature s a k n -> j <= k -> current_signature s a j n.
Proof.
  intros [Z|[i [I [Epoch [W [Bound Same]]]]]] L;[left;lia|].
  right. exists i. split;[auto|]. split;[exact Epoch|]. split;[exact W|].
  split;[lia|exact (same_down _ _ _ _ _ Same L)].
Qed.
Lemma attest_later s z a k n : onward s z -> In a (elections s) ->
  current_signature s a k n -> current_signature z a k n.
Proof.
  intros P A [Z|[i [I [Epoch [W [Bound Same]]]]]];[now left|].
  pose proof (extended _ _ P) as G. pose proof (longer_tip _ _ _ G W).
  right. exists i. split;[pose proof (later _ _ P);lia|]. rewrite (preserved_media _ _ P _ I).
  split;[exact Epoch|]. split;[exact (growth_elections _ _ G _ W)|].
  split;[lia|exact (grow_same _ _ _ _ _ G W A Same)].
Qed.

Definition present_vote (s : scene) c k voters :=
  decision c k (tip s c) (S (moment s)) voters.
Definition decide (s : scene) d :=
  pause s (archive (genesis_mask s) (elections s) (d::decisions s)
    (winners s) (tapes s) (grants s)).

Lemma decision_progress s d : decision_time d = S (moment s) ->
  by_owner (nominee (custodian d)) s (decide s d).
Proof.
  intro T. constructor.
  - apply pause_onward;[|auto|intros q [<-|D];auto].
    constructor;auto using incl_refl,prefix_self;intros a A;right;exact A.
  - intros;apply pause_now.
  - auto.
  - reflexivity.
  - intros q Other [<-|D];tauto.
Qed.
Lemma decision_order s c k voters :
  registry s -> (forall d, In d (decisions s) -> custodian d = c -> position d < k) ->
  TIncreasing (decide s (present_vote s c k voters)).
Proof.
  intros R Next d [<-|D] q [<-|Q];cbn [present_vote custodian ceiling_at position].
  - lia.
  - intros [Eq Less]. destruct (decision_bounds _ _ (all_direct _ R _ Q)) as [_ [_ T]].
    now rewrite <-Eq in T;lia.
  - intros [E _]. now apply Next.
  - apply (append_only _ R _ D _ Q).
Qed.

Theorem DirectDecision s c k voters :
  registry s -> In c (elections s) ->
  inherited s c < k <= tip s c ->
  (forall d, In d (decisions s) -> custodian d = c -> position d < k) ->
  Quorum (electorate s c (tip s c)) voters = true ->
  (forall n, In n voters -> current_signature s c k n) ->
  let d := present_vote s c k voters in let z := decide s d in
  registry z /\ by_owner (nominee c) s z /\ cutoff z c k /\ In d (decisions z).
Proof.
  intros R C Size Next QuorumOK Support d z.
  pose proof (decision_progress s d eq_refl) as O.
  pose proof (progress _ _ _ O) as P.
  pose proof (extended _ _ P) as G.
  split.
  - apply (ExtendRegistry s z R P (pause_chronology _ _ R G eq_refl)).
    + intros a A. left. split;[exact A|exact (untouched_tape _ _ _ R G A eq_refl)].
    + intros q [<-|Q];[right|now left]. split.
      * apply (old_direct _ _ _ G). constructor;[exact C| | |exact QuorumOK].
        -- change (inherited s c < k /\ k <= tip s c /\ tip s c <= tip s c);lia.
        -- change (elected_at s c < S (moment s)).
           pose proof (vote_times _ _ _ (backed_by_media _ R) _ C);lia.
      * split;[apply le_n|]. intros n N. destruct (Support n N) as [Z|[i [Time Cert]]];[lia|].
        exists i. split;[change (i<=S (moment s));lia|].
        rewrite (preserved_media s z P _ Time). exact (grow_signed _ _ _ d G C Cert).
    + exact (decision_order _ _ _ _ R Next).
  - split;[exact O|]. split;[|now left].
    intros q [<-|Q] E;[apply le_n|specialize (Next _ Q E);lia].
Qed.

Require Export Chronicle.
Local Opaque ids tip who electorate.

Definition present_point (s : scene) n := path_of s (moment s) n.

Definition past_vote (s z : scene) c := In c (elections s) /\ extension_facts s z c.
Definition new_vote (z : scene) c :=
  candidate_facts z c /\ elected_at z c <= moment z /\
  forall n, In n (supporters z c) -> ballot_evidence z (path_of z) c n.
Definition new_decision (z : scene) d :=
  direct_facts z d /\ decision_time d <= moment z /\
  forall n, In n (signers d) -> signed_before z (path_of z) d n.

Theorem ExtendRegistry s z :
  registry s -> onward s z -> chronology z (path_of z) (moment z) ->
  (forall c, In c (elections z) -> past_vote s z c \/ new_vote z c) ->
  (forall d, In d (decisions z) -> In d (decisions s) \/ new_decision z d) ->
  TIncreasing z -> registry z.
Proof.
  intros R P M E D Inc.
  pose proof (extended _ _ P) as G. pose proof (later _ _ P) as N.
  pose proof (backed_by_media _ R) as W.
  constructor;[rewrite (growth_genesis _ _ G);exact (initial_quorum _ R)| | |exact Inc|exact M|].
  - intros c C. destruct (E c C) as [[A More]|[Facts _]];[exact (previous_facts _ _ _ R G A More)|exact Facts].
  - intros d I. destruct (D d I) as [A|[Facts _]];
      [exact (old_direct _ _ _ G (all_direct _ R _ A))|exact Facts].
  - constructor.
    + intros c C. destruct (E c C) as [[A _]|[_ [At _]]];[|exact At].
      unfold elected_at. rewrite (growth_winner _ _ G _ A).
      exact (Nat.le_trans _ _ _ (vote_times _ _ _ W _ A) N).
    + intros d I. destruct (D d I) as [A|[_ [At _]]];[|exact At].
      exact (Nat.le_trans _ _ _ (commit_times _ _ _ W _ A) N).
    + intros c C n V. destruct (E c C) as [[A _]|[_ [_ Ballot]]];[|auto].
      unfold supporters in V. rewrite (growth_winner _ _ G _ A) in V.
      exact (old_ballot _ _ _ _ R P A (actual_ballots _ _ _ W _ A _ V)).
    + intros d I n A. destruct (D d I) as [B|[_ [_ Signed]]];[|auto].
      exact (old_signature _ _ _ _ R P B (actual_signatures _ _ _ W _ B _ A)).
Qed.

Definition freeze_path (s : scene) (f : frame) : timeline :=
  fun i => if i <=? moment s then path_of s i else f.
Definition pause (s : scene) h :=
  at_time h (freeze_path s (path_of s (moment s))) (S (moment s)).
Definition amend (s : scene) h := at_time h (path_of s) (moment s).

Lemma pause_now s h n : present_point (pause s h) n = present_point s n.
Proof.
  unfold present_point,pause. cbn [path_of moment]. unfold freeze_path.
  now rewrite (proj2 (Nat.leb_gt _ _) (Nat.lt_succ_diag_r _)).
Qed.
Lemma pause_onward (s : scene) h :
  growth s h ->
  (forall c, In c (elections h) -> In c (elections s) \/ elected_at h c = S (moment s)) ->
  (forall d, In d (decisions h) -> In d (decisions s) \/ decision_time d = S (moment s)) ->
  onward s (pause s h).
Proof.
  intros G E D. constructor;[exact G|apply Nat.le_succ_diag_r| | |].
  - intros i I. unfold pause. cbn [path_of]. unfold freeze_path. now rewrite (proj2 (Nat.leb_le _ _) I).
  - intros c C. destruct (E _ C) as [A|B];[now left|right;change (moment s < elected_at h c);rewrite B;lia].
  - intros d Q. destruct (D _ Q) as [A|B];[now left|right;lia].
Qed.

Lemma frozen s i :
  freeze_path s (path_of s (moment s)) i = path_of s (Nat.min i (moment s)).
Proof.
  unfold freeze_path. destruct (Nat.leb_spec i (moment s));[now rewrite Nat.min_l|rewrite Nat.min_r;auto;lia].
Qed.

Lemma pause_chronology (s : scene) h :
  registry s -> growth s h -> grants h = grants s ->
  chronology h (path_of (pause s h)) (moment (pause s h)).
Proof.
  intros R G Eq. pose proof (arrivals _ R) as M.
  unfold pause. cbn [path_of moment].
  constructor.
  - intros i n I. rewrite frozen. intro Nonzero.
    pose proof (grow_in_time _ _ _ _ G (grounded _ _ _ M _ n (Nat.le_min_r i _)) Nonzero)
      as [A [Size [Term Order]]].
    split;[exact A|]. split;[exact Size|]. split;[exact Term|lia].
  - intros i n I. rewrite !frozen. exact (grow_change _ _ _ _ G
      (current_represents _ _ _ _ n M (Nat.le_min_r i _)) (bounded_tick _ _ _ i n M)).
  - intros i n I. rewrite frozen,Eq. apply (stamped _ _ _ M);lia.
  - intros i n I. rewrite !frozen,(Nat.min_r (S _) _) by lia. apply (kept_vote _ _ _ M);lia.
Qed.

Lemma same_chronology (s : scene) h : registry s -> growth s h -> grants h = grants s ->
  chronology h (path_of s) (moment s).
Proof.
  intros R G Eq. pose proof (arrivals _ R) as M.
  constructor.
  - intros i n I. exact (grow_in_time _ _ _ _ G (grounded _ _ _ M _ n I)).
  - intros i n I. exact (grow_change _ _ _ _ G
      (current_represents _ _ _ i n M (Nat.lt_le_incl _ _ I)) (physical _ _ _ M _ n I)).
  - rewrite Eq. exact (stamped _ _ _ M).
  - exact (kept_vote _ _ _ M).
Qed.

Lemma fixed_catalog (s z : scene) :
  registry s -> onward s z -> chronology z (path_of z) (moment z) ->
  elections z = elections s -> decisions z = decisions s -> tapes z = tapes s -> registry z.
Proof.
  intros R P M E D L. apply (ExtendRegistry s z R P M).
  - intros c C. rewrite E in C. left. split;[auto|]. apply (untouched_tape s z _ R (extended _ _ P) C).
    now rewrite L.
  - intros d Q. rewrite D in Q. auto.
  - unfold TIncreasing. rewrite D. exact (append_only _ R).
Qed.

Theorem InvocationTick s n : registry s ->
  let z := pause s s in
  registry z /\ by_owner n s z /\ moment z = S (moment s).
Proof.
  intro R. pose proof (pause_onward s s (unchanged_history s) ltac:(auto) ltac:(auto)) as P.
  split.
  - exact (fixed_catalog s _ R P (pause_chronology _ _ R (unchanged_history _) eq_refl)
      eq_refl eq_refl eq_refl).
  - split;[|reflexivity]. constructor;[exact P| | | |];try (intros;assumption);try reflexivity.
    intros m _. apply pause_now.
Qed.

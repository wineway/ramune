Require Export ObservationSafety.
Local Opaque ids Quorum tip.

Definition power_run (s : scene) d :=
  exists when, let history := projected_power (path_of s) (moment s) d when in
    TPowerSpec s history d /\
    (forall i, responded (history i) = true <-> decision_time d < i) /\
    (forall i, TPowerSafe s (history i) d).

Theorem PowerSafety s d :
  registry s -> In d (decisions s) ->
  power_run s d /\ Quorum (TCF s d) (signers d) = true /\
    forall n, In n (signers d) ->
      on_media s (present_point s n) d /\
      shares_to (local_disk s n) (tapes s (custodian d)) (position d).
Proof.
  intros R D.
  pose proof (arrivals _ R) as Time. pose proof (backed_by_media _ R) as Media.
  destruct (PowerProjection _ _ _ _ Time Media D) as [when [Spec [_ Answer]]].
  destruct (CrashSurvival _ _ _ _ (proj1 (RegistryProjection _ R)) Time Media D) as [Q Alive].
  pose proof (commit_times _ _ _ Media _ D) as Clock.
  split.
  - exists when. split;[exact Spec|]. split;[exact Answer|].
    intros i Done. apply Answer in Done. split;[exact Q|].
    intros n N. exact (Alive n N (Nat.min i (moment s)) ltac:(lia)).
  - split;[exact Q|]. intros n N.
    pose proof (Alive n N (moment s) (conj Clock (le_n _))) as Now.
    split;[exact Now|]. destruct Now as [Author [[Low High] Same]].
    pose proof (decision_owner _ _ (all_direct _ R d D)) as Owner.
    unfold local_disk,present_point,media_log. split.
    + rewrite length_firstn. change (extent_at (path_of s (moment s) n) <= length
        (tapes s (writer (path_of s (moment s) n)))) in High. lia.
    + split;[exact (proj1 (proj2 Same))|]. rewrite firstn_firstn,Nat.min_l by exact Low.
      exact (equal_view _ _ _ _ (contents_exact _ R) Author Owner Same).
Qed.

Lemma unused_media setup gid g actions cluster s events n :
  simulates setup gid g actions cluster s events -> ~ node n -> present_point s n = vacant_point.
Proof.
  intros Sim Other. induction Sim;[reflexivity|].
  unfold present_point. rewrite (left_alone _ _ _ (changed_stage _ _ _
    (verified_change _ _ _ _ _ H0)) n);[exact IHSim|].
  intros ->;exact (Other (verified_owner _ _ _ _ _ H0)).
Qed.

(* The full logical prefix may now be covered by a snapshot. Its ghost
   contents are omitted from the recovery constructor's argument. *)
Definition backed_image (s : scene) cluster n d :=
  let b := machines cluster n in
  let image := current_image (backend b) in
  let xs := local_disk s n in
  node n /\ installed s (c_opt (engine b)) image /\
  image = cut_view (stable_hard s n) (recov_base image) xs /\
  shares_to xs (tapes s (custodian d)) (position d).

Theorem GroupSurvival setup gid g actions cluster s events d :
  simulates setup gid g actions cluster s events -> In d (decisions s) ->
  power_run s d /\ Quorum (TCF s d) (signers d) = true /\
    forall n, In n (signers d) -> backed_image s cluster n d.
Proof.
  intros Sim D. pose proof (proj1 (now_related _ _ _ _ _ _ _ Sim)) as Group.
  pose proof (archive_ok _ (group_world _ _ _ Group)) as R.
  destruct (PowerSafety _ _ R D) as [Safe [Q Current]].
  split;[exact Safe|]. split;[exact Q|]. intros n N.
  destruct (Current n N) as [[W [[Low _] _]] Prefix].
  assert (Valid : node n).
  { destruct (le_dec 1 n), (le_dec n 64);try (unfold node;lia);
    rewrite (unused_media _ _ _ _ _ _ _ n Sim ltac:(unfold node;lia)) in Low;
    change (position d <= 0) in Low;
    pose proof (proj1 (decision_bounds _ _ (all_direct _ R _ D)));lia. }
  destruct (ProjectGroup _ _ _ _ Group Valid) as [Id [_ [_ [h [_ [_ [Disk _]]]]]]].
  split;[exact Valid|]. split;[exact Disk|]. split;[|exact Prefix].
  rewrite <-Id at 2 3. exact (proj1 Disk).
Qed.

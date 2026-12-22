Require Export ExtensionStep.
Local Opaque ids tip who electorate.

Definition rotate_ballot (s : scene) n q t i :=
  if (i =? n) && (t =? point_term q) && negb (point_vote q =? 0) then
    campaign_id (point_term q) (point_vote q)
  else grants s t i.

Definition disk_step (s : scene) n q :=
  at_time (archive (genesis_mask s) (elections s) (decisions s) (winners s)
                   (tapes s) (rotate_ballot s n q))
    (freeze_path s (update (path_of s (moment s)) n q)) (S (moment s)).

Lemma disk_now s n q m : present_point (disk_step s n q) m =
  if m =? n then q else present_point s m.
Proof.
  unfold present_point,disk_step. cbn [moment path_of]. unfold freeze_path,update.
  now rewrite (proj2 (Nat.leb_gt _ _) (Nat.lt_succ_diag_r _)).
Qed.
Lemma disk_here s n q : present_point (disk_step s n q) n = q.
Proof. now rewrite disk_now,Nat.eqb_refl. Qed.
Lemma disk_other s n q m : m <> n -> present_point (disk_step s n q) m = present_point s m.
Proof. intros M. now rewrite disk_now,(proj2 (Nat.eqb_neq _ _) M). Qed.
Lemma disk_progress s n q : by_owner n s (disk_step s n q).
Proof.
  constructor;[|intros;now apply disk_other|auto|reflexivity|auto].
  constructor;[constructor;auto using incl_refl,prefix_self|apply Nat.le_succ_diag_r| |auto|auto].
  intros i I. unfold disk_step. cbn [path_of]. unfold freeze_path.
  now rewrite (proj2 (Nat.leb_le _ _) I).
Qed.
Lemma advances_grant p r q : point_term p <= point_term r <= point_term q ->
  stable_grant p r -> stable_grant r q -> stable_grant p q.
Proof.
  unfold stable_grant. intros Bounds Before After Eq Vote.
  assert (point_vote r = point_vote p) by (apply Before;lia).
  rewrite After;lia.
Qed.

Theorem MediaArrival s n q :
  registry s -> changes_disk s (present_point s n) q -> stable_grant (present_point s n) q ->
  registry (disk_step s n q).
Proof.
  intros R Move Stable.
  pose proof (arrivals _ R) as M.
  pose proof (progress _ _ _ (disk_progress s n q)) as P.
  pose proof (preserved_media _ _ P) as Earlier.
  change (forall i, i <= moment s -> path_of (disk_step s n q) i = path_of s i) in Earlier.
  apply (fixed_catalog _ _ R P);try reflexivity.
  apply (chronology_kept _ _ R P).
  - intros i I m. change (moment s < i <= S (moment s)) in I.
    replace i with (S (moment s)) by lia.
    change (in_time s (S (moment s)) (present_point (disk_step s n q) m)).
    rewrite disk_now. destruct (Nat.eqb_spec m n) as [->|Other].
    + destruct Move as [Epoch [Same|[W [T [[A L] Rest]]]]].
      * injection Same as First Last.
        intro Size. rewrite First,Last. rewrite Last in Size.
        destruct (grounded _ _ _ M _ n (le_n _) Size) as [C [B [H J]]].
        unfold present_point in *. split;[exact C|]. split;[exact B|]. split;lia.
      * intro Size. split;[exact W|]. split;[exact L|]. split;[lia|].
        pose proof (vote_times _ _ _ (backed_by_media _ R) _ W). lia.
    + intro Size. destruct (grounded _ _ _ M _ m (le_n _) Size) as [C [B [H J]]].
      unfold present_point. split;[exact C|]. split;[exact B|]. split;lia.
  - intros i I m. change (moment s <= i < S (moment s)) in I.
    replace i with (moment s) by lia. rewrite Earlier by lia.
    change (changes_disk s (present_point s m) (present_point (disk_step s n q) m)).
    rewrite disk_now. destruct (Nat.eqb_spec m n) as [->|Other];[exact Move|].
    split;[apply le_n|now left].
  - intros i m I. change (i <= S (moment s)) in I.
    destruct (le_dec i (moment s)) as [Old|New].
    + rewrite Earlier by lia.
      intro V. change (grants (disk_step s n q)) with (rotate_ballot s n q). unfold rotate_ballot.
      destruct (Nat.eqb_spec m n) as [->|Other];[|now apply (stamped _ _ _ M)].
      destruct (Nat.eqb_spec (point_term (path_of s i n)) (point_term q)) as [Eq|Diff];
        [|now apply (stamped _ _ _ M)].
      assert (Middle : point_term (path_of s i n) <= point_term (present_point s n)) by
        (exact (epoch_order _ _ _ _ _ _ M Old (le_n _))).
      assert (Same : point_vote q = point_vote (path_of s i n)) by
        (apply (advances_grant _ (present_point s n));[split;[exact Middle|exact (proj1 Move)]|apply (kept_vote _ _ _ M);auto|exact Stable|exact Eq|exact V]).
      rewrite Same,(proj2 (Nat.eqb_neq _ _) V),Eq. reflexivity.
    + replace i with (moment (disk_step s n q)) by (unfold disk_step; cbn [moment];lia).
      fold (present_point (disk_step s n q) m). rewrite disk_now. intro Vote.
      change (grants (disk_step s n q)) with (rotate_ballot s n q). unfold rotate_ballot.
      destruct (Nat.eqb_spec m n) as [->|Other].
      * rewrite Nat.eqb_refl,(proj2 (Nat.eqb_neq _ _) Vote). reflexivity.
      * apply (stamped _ _ _ M);auto.
  - intros i m I. change (i <= S (moment s)) in I.
    destruct (le_dec i (moment s)) as [Old|New].
    + rewrite Earlier by lia. fold (present_point (disk_step s n q) m). rewrite disk_now.
      destruct (Nat.eqb_spec m n) as [->|Other];[|now apply (kept_vote _ _ _ M)].
      apply (advances_grant _ (present_point s n));[|apply (kept_vote _ _ _ M);auto|exact Stable].
      split;[exact (epoch_order _ _ _ _ _ _ M Old (le_n _))|exact (proj1 Move)].
    + replace i with (moment (disk_step s n q)) by (unfold disk_step; cbn [moment];lia).
      intros _ _;reflexivity.
Qed.

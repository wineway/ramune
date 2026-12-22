Require Export Medium.
Local Opaque ids tip inherited who electorate.

Definition in_time h i p :=
  0 < extent_at p ->
  In (writer p) (elections h) /\
  extent_at p <= tip h (writer p) /\ period (writer p) <= point_term p /\
  elected_at h (writer p) <= i.
Definition stable_grant (p q : point) :=
  point_term p = point_term q -> point_vote p <> 0 -> point_vote q = point_vote p.

Record chronology h (path : timeline) now : Prop := {
  grounded : forall i n, i <= now -> in_time h i (path i n);
  physical : forall i n, i < now -> changes_disk h (path i n) (path (S i) n);
  stamped : forall i n, i <= now -> point_vote (path i n) <> 0 ->
    grants h (point_term (path i n)) n = campaign_id (point_term (path i n)) (point_vote (path i n));
  kept_vote : forall i n, i <= now -> stable_grant (path i n) (path now n)
}.

Lemma current_represents h p t i n : chronology h p t -> i <= t -> represents h (p i n).
Proof.
  intros H I Active. destruct (grounded _ _ _ H i n I Active) as [A [Size _]]. auto.
Qed.

Lemma epoch_order h p t i j n : chronology h p t -> i <= j -> j <= t ->
  point_term (p i n) <= point_term (p j n).
Proof.
  intros Time IJ JT. induction IJ;[apply le_n|].
  now apply (Nat.le_trans _ _ _ (IHIJ ltac:(lia)) (proj1 (physical _ _ _ Time m n JT))).
Qed.

Definition version_of h c n := win_versions (winners h c) n.
Definition ballot_evidence h (p : timeline) c n :=
  exists j, j < elected_at h c /\ point_term (p j n) = period c /\
    point_vote (p j n) = nominee c /\ nominee c <> 0 /\
    version_of h c n = sample_at h (p j n).
Definition signed_before h (p : timeline) d n :=
  exists i, i <= decision_time d /\ signed h (p i n) d.
Definition earlier_rewrite h d i u :=
  exists w, In w (elections h) /\ TDT h d <= period w <= u /\
    elected_at h w <= i /\ ~ THas h w d.

(* The flight can be delayed past an election. It is the earlier instant
   of signing at the remote node that is compared with the ballot. *)
Theorem RetentionAlternative h p t d n i j :
  origins h -> chronology h p t -> In d (decisions h) ->
  i <= j -> j <= t -> signed h (p i n) d ->
  on_media h (p j n) d \/ earlier_rewrite h d j (point_term (p j n)).
Proof.
  intros O Path D IJ J [Time Disk]. induction IJ;[now left|].
  pose proof (physical _ _ _ Path m n J) as Move.
  destruct (IHIJ ltac:(lia)) as [Present|[w [W [Term [Old Lost]]]]].
  - assert (Bound : TDT h d <= point_term (p m n)) by
      (rewrite <-Time;exact (epoch_order _ _ _ _ _ _ Path IJ ltac:(lia))).
    destruct (surviving_signature _ _ _ _ O D Bound Present Move) as [Here|[W [T [L Gone]]]].
    + now left.
    + right. exists (writer (p (S m) n)). split;[exact W|]. split;[exact T|].
      split;[exact (proj2 (proj2 (proj2 (grounded _ _ _ Path _ n J L))))|exact Gone].
  - right. exists w. split;[exact W|]. split;[pose proof (proj1 Move);lia|auto].
Qed.

Record witnesses h (path : timeline) clock : Prop := {
  vote_times : forall c, In c (elections h) -> elected_at h c <= clock;
  commit_times : forall d, In d (decisions h) -> decision_time d <= clock;
  actual_ballots : forall c, In c (elections h) -> forall n, In n (supporters h c) ->
    ballot_evidence h path c n;
  actual_signatures : forall d, In d (decisions h) -> forall n, In n (signers d) ->
    signed_before h path d n
}.

Theorem BallotLedger h path clock :
  chronology h path clock -> witnesses h path clock ->
  forall c, In c (elections h) -> forall n, In n (supporters h c) ->
    grants h (period c) n = c.
Proof.
  intros Time R c C n N.
  destruct (actual_ballots _ _ _ R c C n N) as [j [J [T [V [Pos _]]]]].
  pose proof (vote_times _ _ _ R _ C).
  pose proof (stamped _ _ _ Time j n ltac:(lia) ltac:(congruence)) as Stable.
  rewrite T,V in Stable. rewrite Stable. destruct c;reflexivity.
Qed.

Theorem DurableMedia h path clock :
  origins h -> chronology h path clock -> witnesses h path clock -> TMedia h.
Proof.
  intros O Time R d D c C n [V A] Higher.
  destruct (actual_signatures _ _ _ R d D n A) as [i [I Sign]].
  destruct (actual_ballots _ _ _ R c C n V) as [j [J [Epoch [_ [_ Version]]]]].
  pose proof (vote_times _ _ _ R _ C).
  pose proof (commit_times _ _ _ R _ D).
  assert (Order : i <= j).
  { destruct (le_dec i j);[auto|]. pose proof (proj1 Sign).
    pose proof (epoch_order h path clock j i n Time ltac:(lia) ltac:(lia)). lia. }
  destruct (RetentionAlternative _ _ _ _ _ _ _ O Time D Order ltac:(lia) Sign)
    as [Alive|[w [W [Between [Before Missing]]]]].
  - left. unfold sampled_term,sampled_size. fold (version_of h c n). rewrite Version.
    exact (signed_version _ _ _ O D Alive).
  - right. exists w. split;[auto|]. split;[lia|]. split;[unfold TBefore;lia|exact Missing].
Qed.

Theorem ConfirmationSeparation h path clock replies mark epoch :
  chronology h path clock -> witnesses h path clock ->
  (forall n, In n replies -> exists j, mark <= j <= clock /\ point_term (path j n) = epoch) ->
  forall c, In c (elections h) -> epoch < period c -> elected_at h c < mark ->
    set_eq (intersection replies (supporters h c)) [] = true.
Proof.
  intros Time R Signed c C Higher Earlier.
  rewrite equal_ids. intro n. rewrite intersection_in. split;[|contradiction].
  intros [A B]. destruct (Signed n A) as [j [[J K] T]].
  destruct (actual_ballots _ _ _ R c C n B) as [i [I [V _]]].
  pose proof (epoch_order h path clock i j n Time ltac:(lia) K). lia.
Qed.

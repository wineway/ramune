Require Export Timeline.
Local Opaque ids tip inherited who electorate.

Lemma finite_times xs (P : nat -> nat -> Prop) :
  (forall n, In n xs -> exists i, P n i) ->
  exists when : nat -> nat, forall n, In n xs -> P n (when n).
Proof.
  induction xs as [|n ns IH];intro H.
  - exists (fun _ => 0). intros;contradiction.
  - destruct (H n (or_introl eq_refl)) as [i I].
    destruct (IH (fun m M => H m (or_intror M))) as [times Rest].
    exists (update times n i). intros m [Eq|InTail];unfold update;
      destruct (Nat.eqb_spec m n);try congruence;auto.
Qed.

Definition receipts_before d (when : nat -> nat) t :=
  filter (fun n => when n <? t) (signers d).
Definition projected_power path clock d when t :=
  power_at (path (Nat.min t clock)) (receipts_before d when t) (decision_time d <? t).

Lemma receipt_time d when t n :
  In n (receipts_before d when t) <-> In n (signers d) /\ when n < t.
Proof. unfold receipts_before. now rewrite filter_In,Nat.ltb_lt. Qed.

Lemma bounded_tick h path clock t n :
  chronology h path clock ->
  changes_disk h (path (Nat.min t clock) n) (path (Nat.min (S t) clock) n).
Proof.
  intro Time. destruct (lt_dec t clock).
  - rewrite !Nat.min_l by lia. exact (physical _ _ _ Time t n l).
  - rewrite !Nat.min_r by lia. split;[auto|now left].
Qed.

Theorem PowerProjection h path clock d :
  chronology h path clock -> witnesses h path clock -> In d (decisions h) ->
  exists when, TPowerSpec h (projected_power path clock d when) d /\
    (forall n, In n (signers d) -> when n <= decision_time d /\ signed h (path (when n) n) d) /\
    forall i, responded (projected_power path clock d when i) = true <-> decision_time d < i.
Proof.
  intros Time R D.
  destruct (finite_times (signers d) (fun n i => i <= decision_time d /\ signed h (path i n) d)
    (actual_signatures _ _ _ R d D)) as [when Recorded].
  pose proof (commit_times _ _ _ R _ D).
  exists when. split;[|split;[exact Recorded|intro;apply Nat.ltb_lt]].
  split.
  - split;[rewrite equal_ids;intro n;change (In n (receipts_before d when 0) <-> In n []);rewrite receipt_time;cbn [In];lia|].
    apply Nat.ltb_ge;lia.
  - intro i. left. unfold TPowerStep,projected_power. split.
    + intros n _. exact (proj1 (PhysicalProjection _ _ _ _ _ _ _ _) (bounded_tick _ _ _ i n Time)).
    + cbn [receipts responded media_period power_at]. split.
      * intros n A. rewrite receipt_time in A |- *. destruct A as [X Y];split;[exact X|lia].
      * split.
        -- intros n N [New Old]. rewrite !receipt_time in New,Old.
           destruct (Recorded n N) as [Earlier Sign].
           assert (Older : ~ when n < i) by (intro L;exact (Old (conj N L))).
           assert (Eq : Nat.min i clock = when n) by lia. rewrite Eq. exact Sign.
        -- destruct (Nat.ltb_spec (decision_time d) (S i));[right|left].
           ++ split;[reflexivity|]. intros n N. rewrite receipt_time.
              split;[exact N|pose proof (proj1 (Recorded n N));lia].
           ++ symmetry. apply Nat.ltb_ge;lia.
Qed.

(* For each direct commit, retain the actual durable quorum through every
   subsequent image. This argument does not require another successful
   campaign, a local leader flush, or delivery of any pending callback. *)
Theorem CrashSurvival h path clock d :
  THistoryInputs h -> chronology h path clock -> witnesses h path clock ->
  In d (decisions h) ->
  Quorum (TCF h d) (signers d) = true /\
  forall n, In n (signers d) -> forall j, decision_time d <= j <= clock ->
    on_media h (path j n) d.
Proof.
  intros Inputs Time R D. pose proof (input_laws h Inputs) as Law.
  split;[exact (durable_votes _ Law _ D)|].
  intros n N j J. destruct (actual_signatures _ _ _ R _ D n N) as [i [I Sign]].
  destruct (RetentionAlternative h path clock d n i j (known_origins _ Law) Time D
    ltac:(lia) (proj2 J) Sign) as [Alive|[w [W [[Earlier _] [_ Conflict]]]]];[exact Alive|].
  exfalso. exact (Conflict (NoConflictingLeader _ _ _ Law D W Earlier)).
Qed.

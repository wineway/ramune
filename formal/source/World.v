Require Export TransferImage.
Local Opaque ids Quorum tip electorate.

(* Invocation records are unique by campaign and serial. A previously
   used serial may reappear after a boot, under a different campaign. *)
Record world := context_at {
  stage : scene;
  invocations : list (nat * read_mark)
}.
Coercion stage : world >-> scene.
Definition caller_of m := custodian (proof_decision m).
Definition used (s : world) a serial m :=
  In (serial,m) (invocations s) /\ caller_of m = a.
Definition current_tags s a serial :=
  forall i m, used s a i m -> i <= serial.

Record coherent (s : world) : Prop := {
  archive_ok : registry s;
  calls_started : forall i m, In (i,m) (invocations s) -> began s m;
  call_unique : forall a i m p, used s a i m -> used s a i p -> m = p
}.
Record future (s z : world) : Prop := {
  future_stage : onward s z;
  future_reads : incl (invocations s) (invocations z)
}.
Record changes_at n (s z : world) : Prop := {
  changed_stage : by_owner n s z;
  changed_reads : incl (invocations s) (invocations z);
  other_reads : forall a i m, nominee a <> n -> used z a i m -> used s a i m
}.

Definition beginning g := context_at (start_scene g) [].
Definition carry (s : world) z := context_at z (invocations s).
Lemma initial_world g : quorum_ok (founding g) -> coherent (beginning g).
Proof.
  intro Q. constructor;[exact (GenesisRegistry _ Q)|intros;contradiction|].
  intros a i m p [H _];contradiction.
Qed.
Lemma change_self s n : changes_at n s s.
Proof. constructor;auto using stutter_owner,incl_refl. Qed.
Lemma change_trans n s u z :
  changes_at n s u -> changes_at n u z -> changes_at n s z.
Proof.
  intros [A C X] [B D Y]. constructor;[exact (owner_trans _ _ _ _ A B)|exact (incl_tran C D)|].
  intros a i m Diff U. apply X;[auto|now apply Y].
Qed.
Lemma changed n s z : changes_at n s z -> future s z.
Proof. intros [A B _]. constructor;[exact (progress _ _ _ A)|exact B]. Qed.
Lemma persists s z : future s z -> growth s z.
Proof. intro F. exact (extended _ _ (future_stage _ _ F)). Qed.
Lemma same_future s : future s s.
Proof. constructor;auto using unchanged_scene,incl_refl. Qed.
Lemma prior_call s z a i m :
  future s z -> used s a i m -> used z a i m.
Proof.
  intros F [I E]. split;[exact (future_reads _ _ F _ I)|exact E].
Qed.
Lemma used_ready s a i m : coherent s -> used s a i m -> began s m.
Proof. intros C [I _]. exact (calls_started _ C _ _ I). Qed.
Lemma used_owner s a i m : coherent s -> used s a i m -> In a (elections s).
Proof.
  intros C I. pose proof (proj1 (proj2 (used_ready _ _ _ _ C I))) as D.
  rewrite <- (proj2 I). exact (decision_owner _ _ (all_direct _ (archive_ok _ C) _ D)).
Qed.
Lemma no_old_tags s a i : coherent s -> ~In a (elections s) -> current_tags s a i.
Proof. intros C A j m U. exfalso. exact (A (used_owner _ _ _ _ C U)). Qed.
Lemma later_tags (s : world) g a i j :
  current_tags s a i -> i <= j -> current_tags (carry s g) a j.
Proof. intros H L k m U. exact (Nat.le_trans _ _ _ (H k m U) L). Qed.

Lemma carried s z n :
  coherent s -> registry z -> by_owner n s z ->
  coherent (carry s z) /\ changes_at n s (carry s z).
Proof.
  intros [R Began Unique] Z O. split.
  - constructor;[exact Z| |exact Unique]. intros i m M.
    exact (earlier_mark _ _ _ R (progress _ _ _ O) (Began i m M)).
  - constructor;[exact O|apply incl_refl|auto].
Qed.

Definition request_mark (s : world) d := opening_at d (S (moment s)) (tip s (custodian d)).
Definition ask (s : world) d i :=
  context_at (pause s s) ((i,request_mark s d)::invocations s).

Theorem RegisterRead s d i :
  coherent s -> In d (decisions s) -> cutoff s (custodian d) (position d) ->
  current_tags s (custodian d) i ->
  let n := nominee (custodian d) in let z := ask s d (S i) in
  coherent z /\ changes_at n s z /\
  used z (custodian d) (S i) (request_mark s d) /\ current_tags z (custodian d) (S i).
Proof.
  intros C D Cut Seq n z.
  pose proof (archive_ok _ C) as R.
  destruct (InvocationTick s n R) as [Z [O T]].
  assert (Next : forall a j m, used z a j m ->
    (j = S i /\ m = request_mark s d /\ a = custodian d) \/ used s a j m).
  { intros a j m [[Eq|Old] Who].
    - injection Eq as <- <-. left. split;[reflexivity|]. split;[reflexivity|exact (eq_sym Who)].
    - right. now split. }
  split.
  - constructor;[exact Z| |].
    + intros j m [Eq|Call]. injection Eq as <- <-. exact (new_mark _ _ R D Cut).
      exact (earlier_mark _ _ _ R (progress _ _ _ O) (calls_started _ C _ _ Call)).
    + intros a j m p M P. destruct (Next _ _ _ M) as [[-> [-> ->]]|A].
      * destruct (Next _ _ _ P) as [[_ [-> _]]|B];[reflexivity|specialize (Seq _ _ B);lia].
      * destruct (Next _ _ _ P) as [[-> [-> ->]]|B];[specialize (Seq _ _ A);lia|].
        exact (call_unique _ C _ _ _ _ A B).
  - split.
    + constructor;[exact O|apply incl_tl,incl_refl|].
      intros a j m Other U. destruct (Next _ _ _ U) as [[_ [_ ->]]|B];[contradiction|exact B].
    + split;[split;[now left|reflexivity]|].
      intros j m U. destruct (Next _ _ _ U) as [[A _]|B];[lia|specialize (Seq _ _ B);lia].
Qed.

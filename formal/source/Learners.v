Require Export ReadRound.
Require Import Cpp Masks.

Definition add_peer c i :=
  set_c_replication c (src_replication_window_add_learner (c_replication c) i).
Definition enroll := fun '(c,o) i =>
  let '(d,q) := src_core_replicate (add_peer c i) i false o in (d,q).
Definition enroll_check := fun '(c,o) i =>
  req_replication_window_add_learner (c_replication c) i /\
  req_core_replicate (add_peer c i) i false o.

Lemma learner_order c i : rep_ok (c_replication c) -> pipeline c -> node i ->
  let b := add_peer c i in
  req_replication_window_add_learner (c_replication c) i /\ rep_ok (c_replication b) /\
  pipeline b /\ peer (c_replication b) i = empty_peer_state /\
  (forall j, node j -> j <> i -> matched (c_replication b) j = matched (c_replication c) j) /\
  (forall trace, live_requests c trace -> live_requests b trace).
Proof.
  intros W P I b. destruct (AddLearnerSource _ _ W I) as [Def [V [Clean Other]]].
  change (src_replication_window_add_learner (c_replication c) i) with (c_replication b)
    in V,Clean,Other.
  split;[exact Def|]. split;[exact V|]. split.
  - intros j J. destruct (Nat.eq_dec j i) as [->|D].
    + apply empty_order;unfold matched,cursor,inflight_count;rewrite Clean.
      * change (0 < 1 <= c_last b + 1). lia.
      * reflexivity.
    + destruct (Other _ J D) as [State Flights]. apply (order_same (c_replication c));auto.
  - split;[exact Clean|]. split.
    + intros j J D. unfold matched. now rewrite (proj1 (Other _ J D)).
    + intros trace H j n J Active.
      destruct (Nat.eq_dec j i) as [->|D].
      * unfold inflight_count in Active. rewrite Clean in Active. inversion Active.
      * destruct (Other _ J D) as [State Flights]. unfold inflight_count in Active.
        rewrite State in Active. cbn zeta. rewrite Flights. exact (H _ _ J Active).
Qed.

Inductive learner_path : core_t -> effects_t -> list nat -> core_t -> effects_t -> Prop :=
| no_learners c o : learner_path c o [] c o
| add_learner c o i ns d q z r :
    let b := add_peer c i in
    peer (c_replication b) i = empty_peer_state ->
    transmitted b o (packets b (c_serial b) [i]) d q ->
    learner_path d q ns z r -> learner_path c o (i::ns) z r.

Record enrolled c o ns d q : Prop := {
  learner_trace : learner_path c o ns d q;
  learner_frame : d = with_flights c (c_serial d) (c_replication d);
  learner_serial : c_serial c <= c_serial d <= c_serial c + length ns;
  learner_window : rep_ok (c_replication d);
  learner_pipe : pipeline d;
  learner_match : forall i, node i -> matched (c_replication d) i =
     if in_dec Nat.eq_dec i ns then 0 else matched (c_replication c) i;
  learner_effect : q = set_out_sends o (out_sends q);
  learner_requests : forall trace, live_requests c trace ->
    exists sent, out_sends q = out_sends o ++ sent /\ live_requests d (sent ++ trace)
}.

Lemma enroll_one c i o :
  retained c -> rep_ok (c_replication c) -> pipeline c -> node i ->
  enroll_check (c,o) i /\
  let '(d,q) := enroll (c,o) i in enrolled c o [i] d q.
Proof.
  intros R W P I.
  destruct (learner_order c i W P I) as [Def [V [Order [Clean [Others History]]]]].
  set (b := add_peer c i) in *.
  assert (B : retained b) by (now apply (same_storage c)).
  destruct (ReplicateSource b i o B V I) as [Safe Issue].
  pose proof (single_sent b i o true B V I) as Sent.
  split;[exact (conj Def Safe)|]. unfold enroll. cbn beta iota zeta. fold b. rewrite Issue.
  cbn beta zeta iota in Sent. destruct (send_one b i o) as [d q].
  set (ms := packets b (c_serial b) [i]) in *.
  pose proof (wire_frame _ _ _ _ _ Sent) as Frame.
  pose proof (wire_out _ _ _ _ _ Sent) as Out.
  constructor.
  - exact (add_learner _ _ _ _ _ _ _ _ Clean Sent (no_learners _ _)).
  - now rewrite Frame.
  - pose proof (wire_serial _ _ _ _ _ Sent) as Serial.
    pose proof (packet_count b (c_serial b) [i]) as Cap. fold ms in Cap.
    change (c_serial b) with (c_serial c) in Serial. lia.
  - exact (wire_ready _ _ _ _ _ Sent).
  - exact (IssueOrder _ _ _ _ _ B V Order Sent).
  - intros j J. rewrite (wire_matches _ _ _ _ _ Sent j J).
    destruct (in_dec Nat.eq_dec j [i]) as [[<-|[]]|D].
    + unfold matched. rewrite Clean. reflexivity.
    + apply Others;auto. intro. apply D. now left.
  - rewrite Out;reflexivity.
  - intros trace H. exists ms. split;[now rewrite Out|].
    exact (PacketsSource _ _ _ _ _ _ B V (History _ H) Sent).
Qed.
Lemma enroll_cons c o i d q ns z r :
  enrolled c o [i] d q -> enrolled d q ns z r -> enrolled c o (i::ns) z r.
Proof.
  intros [Path Frame Serial Valid Order Same Out Trace] [Tail E Limit W P Match End H].
  constructor.
  - inversion Path as [|? ? ? ? ? u ? ? b Clear Sent Next];subst.
    inversion Next;subst. eapply add_learner;eauto.
  - rewrite E,Frame. reflexivity.
  - cbn [length] in *. lia.
  - exact W.
  - exact P.
  - intros j J. rewrite Match,Same by auto.
    destruct (in_dec Nat.eq_dec j ns),(in_dec Nat.eq_dec j [i]),(in_dec Nat.eq_dec j (i::ns));cbn [In] in *;tauto.
  - rewrite End,Out. reflexivity.
  - intros l L. destruct (Trace _ L) as [ms [S Old]].
    destruct (H _ Old) as [more [F New]].
    exists (ms ++ more). split;[now rewrite F,S,app_assoc|].
    eapply more_trace;[exact New|].
    unfold incl;intros m Mem;repeat rewrite in_app_iff in *;tauto.
Qed.

Theorem LearnerSource c o ns :
  retained c -> rep_ok (c_replication c) -> pipeline c -> Forall node ns ->
  fold_safe enroll enroll_check ns (c,o) /\
  let '(d,q) := fold_left enroll ns (c,o) in enrolled c o ns d q.
Proof.
  revert c o. induction ns as [|i ns IH]; intros c o R W P A.
  - split;[exact I|]. constructor;auto;try reflexivity.
    + constructor.
    + split;lia.
    + intros. exists []. now rewrite app_nil_r.
  - inversion A as [|? ? I Nodes];subst.
    destruct (enroll_one c i o R W P I) as [Def Post].
    cbn [fold_safe fold_left].
    destruct (enroll (c,o) i) as [d q].
    assert (Log : retained d) by (rewrite (learner_frame _ _ _ _ _ Post);now apply retained_flights).
    destruct (IH d q Log (learner_window _ _ _ _ _ Post) (learner_pipe _ _ _ _ _ Post)
      Nodes) as [Checks Last].
    split;[now split|]. destruct (fold_left enroll ns (d,q)) as [z r].
    exact (enroll_cons _ _ _ _ _ _ _ _ Post Last).
Qed.

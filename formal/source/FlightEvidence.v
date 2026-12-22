Require Export Wire.
Local Opaque ids Quorum.

Definition addressed c (pool : list message_t) :=
  filter (fun m => msg_to m =? here c) pool.
Definition stream pool o := out_sends o ++ pool.

Record traffic c pool : Prop := {
  active_requests : live_requests c pool;
  observed_replies : receipt_log c pool (addressed c pool)
}.

Lemma addressed_to c m pool : In m (addressed c pool) <-> In m pool /\ msg_to m = here c.
Proof. unfold addressed. rewrite filter_In,Nat.eqb_eq. reflexivity. Qed.

Lemma stream_contains pool o : incl pool (stream pool o).
Proof. apply incl_appr,incl_refl. Qed.
Lemma split_stream pool o q ms : out_sends q = out_sends o ++ ms ->
  incl (stream pool o) (stream pool q) /\ incl (ms ++ stream pool o) (stream pool q).
Proof.
  intro E. unfold stream. rewrite E. split;intros m I;
    repeat rewrite in_app_iff in *;tauto.
Qed.
Lemma traffic_with c d pool larger :
  traffic c pool -> incl pool larger -> c_opt d = c_opt c -> c_hard d = c_hard c ->
  (forall i, node i -> matched (c_replication d) i = 0 \/
                       matched (c_replication d) i = matched (c_replication c) i) ->
  live_requests d larger -> traffic d larger.
Proof.
  intros [_ H] More Opt Hard Same Requests. constructor;[exact Requests|].
  intros i I. destruct (Same _ I) as [->| ->];[now left|].
  destruct (H _ I) as [Zero|[f [r [m [Seen [Req [InM Info]]]]]]];[now left|].
  right. exists f,r,m. split;[now apply More|]. unfold request,term,here.
  rewrite Opt,Hard. split;[exact Req|]. split;[|exact Info].
  apply addressed_to in InM as [Mem To]. apply addressed_to. unfold here. rewrite Opt. auto.
Qed.

Lemma traffic_frame c d pool larger :
  traffic c pool -> incl pool larger -> c_opt d = c_opt c -> c_hard d = c_hard c ->
  c_replication d = c_replication c -> c_serial c <= c_serial d ->
  c_last c <= c_last d -> traffic d larger.
Proof.
  intros H More Opt Hard W S L.
  apply (traffic_with c d pool larger H More Opt Hard);[intros;rewrite W;now right|].
  intros i a I A. rewrite W in A. cbn zeta. rewrite W.
  destruct (active_requests _ _ H _ _ I A) as [J [K [P [m [M R]]]]].
  split;[lia|]. split;[exact K|]. split;[lia|]. exists m. split;[now apply More|].
  unfold request;rewrite Opt,Hard;exact R.
Qed.
Lemma traffic_include c pool larger : traffic c pool -> incl pool larger -> traffic c larger.
Proof. intros. apply (traffic_frame c c pool);auto. Qed.

Lemma traffic_wire c pool o ns d q :
  traffic c (stream pool o) -> retained c -> rep_ok (c_replication c) ->
  transmitted c o (packets c (c_serial c) ns) d q -> traffic d (stream pool q).
Proof.
  intros H D W T. pose proof (wire_frame _ _ _ _ _ T) as Frame.
  destruct (split_stream pool o q (packets c (c_serial c) ns)
    ltac:(rewrite (wire_out _ _ _ _ _ T);reflexivity)) as [Prior All].
  apply (traffic_with c d _ _ H Prior);try (rewrite Frame;reflexivity).
  - intros i I. right. exact (wire_matches _ _ _ _ _ T _ I).
  - exact (more_trace _ _ _ (PacketsSource c _ _ _ _ ns D W (active_requests _ _ H) T) All).
Qed.
Lemma traffic_pulse c pool o ns d q :
  traffic c (stream pool o) -> pulse_post c o ns d q -> traffic d (stream pool q).
Proof.
  intros H T.
  destruct (beat_requests _ _ _ _ _ T _ (active_requests _ _ H)) as [ms [E More]].
  destruct (split_stream pool _ _ _ E) as [Prior All].
  apply (traffic_with c d _ _ H Prior);try (rewrite (beat_frame _ _ _ _ _ T);reflexivity).
  - intros i I. right. exact (beat_match _ _ _ _ _ T _ I).
  - exact (more_trace _ _ _ More All).
Qed.
Lemma traffic_learn c pool o ns d q :
  traffic c (stream pool o) -> enrolled c o ns d q -> traffic d (stream pool q).
Proof.
  intros H T.
  destruct (learner_requests _ _ _ _ _ T _ (active_requests _ _ H)) as [ms [E More]].
  destruct (split_stream pool _ _ _ E) as [Prior All].
  apply (traffic_with c d _ _ H Prior);try (rewrite (learner_frame _ _ _ _ _ T);reflexivity).
  - intros i I. rewrite (learner_match _ _ _ _ _ T _ I). destruct (in_dec _ _ _);auto.
  - exact (more_trace _ _ _ More All).
Qed.

Theorem TrafficReply c m pool d q :
  traffic c pool -> retained c -> rep_ok (c_replication c) -> pipeline c ->
  node (msg_from m) -> msg_term m = term c ->
  msg_to m = here c -> In m pool -> response_action_post c m empty_effects d q ->
  traffic d (stream pool q).
Proof.
  intros [Live Replied] Log W P A T To Mem [E Path].
  pose proof (ResponseHistory c m empty_effects pool _ Log W P A T Live Replied) as Post.
  rewrite E in Post. destruct Post as [ms [Out [Requests History]]].
  destruct (after_reply c m) as [w more].
  destruct Path as [_ [_ Sent]].
  assert (Self : here d = here c) by (rewrite (wire_frame _ _ _ _ _ Sent);reflexivity).
  unfold stream. rewrite Out. constructor;[exact Requests|].
  intros i I. destruct (History _ I) as [Zero|[f [r [a [Prior [Req [InM Info]]]]]]];[now left|].
  right. exists f,r,a. split;[exact Prior|]. split;[exact Req|]. split;[|exact Info].
  apply addressed_to. rewrite Self. destruct InM as [<-|M].
  - split;[apply in_or_app;now right|exact To].
  - apply addressed_to in M as [M B]. split;[apply in_or_app;now right|exact B].
Qed.
Lemma remote_signature s c pool k i :
  authentic s pool -> supporter c pool (addressed c pool) k i ->
  (i = here c /\ k <= c_durable c) \/ current_signature s (key_here c) k i.
Proof.
  intros H [Self|[_ [f [r [m [_ [_ [Mem [Time [[Ack [From _]] [Limit _]]]]]]]]]]];[now left|].
  apply addressed_to in Mem as [M To]. right.
  pose proof (sent_packet _ _ _ H M) as Proof. unfold certified in Proof.
  rewrite Ack in Proof. cbn [rpc_ack] in Proof. unfold target_key in Proof.
  rewrite Time,To,From in Proof. exact (attest_lower _ _ _ _ _ (proj1 Proof) Limit).
Qed.

Lemma leader_electorate s c xs :
  leader_history s (key_here c) xs -> displays c xs ->
  opt_initial (c_opt c) = genesis_mask s ->
  electorate s (key_here c) (tip s (key_here c)) = family (c_config c).
Proof.
  intros [_ E] D Origin.
  rewrite (proj2 (proj2 (prior_configuration _ _))),E,<-Origin,<-(displayed _ _ D). reflexivity.
Qed.

Theorem CommitByReplies s c xs v pool k :
  coherent s -> authentic s pool -> traffic c pool -> journal s c xs v ->
  open_gate c -> sender s c xs -> leader_history s (key_here c) xs ->
  cutoff s (key_here c) (c_commit c) -> direct c k ->
  let d := present_vote s (key_here c) k (acknowledgers c k) in
  let z := decide s d in registry z /\ by_owner (here c) s z /\
    cutoff z (key_here c) k /\ In d (decisions z).
Proof.
  intros C A Traffic J O [D G Owner Cover Base] L Previous Proof.
  destruct (DecisionReceipts _ _ _ _ (observed_replies _ _ Traffic) Proof) as [QuorumOK Evidence].
  pose proof (decision_advances _ _ Proof) as Next.
  pose proof (decision_in_log _ _ Proof) as Bound.
  pose proof (display_length _ _ D) as Len.
  pose proof (archive_ok _ C) as R.
  apply (DirectDecision s (key_here c) k _ R (proj1 L)).
  - split.
    + apply (latest_term _ _ k _ R L ltac:(lia)).
      rewrite <-(shown_term _ _ k D ltac:(lia)). exact (decision_current _ _ Proof).
    + unfold tip. rewrite (proj2 L);lia.
  - intros d E K. specialize (Previous _ E K);lia.
  - rewrite (leader_electorate _ _ _ L D G). exact QuorumOK.
  - intros n N. destruct (remote_signature _ _ _ _ _ A (Evidence _ N)) as [[-> Stable]|Y];[|exact Y].
    apply (PresentSignature _ _ _ _ R).
    + rewrite (device_stable _ _ _ _ J O);reflexivity.
    + exact (same_anchor _ _ _ _ _ (anchor_only _ _ _ k Owner ltac:(lia))
        (short_share _ _ _ _ (device_prefix _ _ _ _ J) Stable)).
Qed.

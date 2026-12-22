Require Export RunProof AbstractSafety.
Local Opaque ids Quorum tip.

Definition output_witness (s : world) events i n event d :=
  In d (decisions s) /\ 0 < level event /\ TObserve s (custodian d) (level event) d /\
  describes_notice s n (tapes s (custodian d)) event /\
  exists j xs,
    i <= j /\ nth_error events j = Some (observe_at n xs (level event) d) /\
    In (announce d) (firstn j events) /\
    firstn (level event) xs = firstn (level event) (tapes s (custodian d)) /\
    let post := playback s events (S j) in
      locations post n = level event /\ views post n = log_keys s (custodian d) /\
      level event <= committed_size post.

Lemma copy_notice s n event xs ys :
  firstn (level event) xs = firstn (level event) ys ->
  describes_notice s n xs event -> describes_notice s n ys event.
Proof.
  destruct event;try exact (fun _ H => H).
  - intros X [Low [High Data]]. split;[exact Low|]. split;[exact High|].
    unfold interval in *. now rewrite <-X.
  - cbn [level describes_notice]. unfold term_of. intros X. now rewrite X.
Qed.

Theorem OutputProjection (s : world) labels events i n event :
  registry s -> playback_of s labels events -> nth_error labels i = Some (n,event) ->
  exists d, output_witness s events i n event d.
Proof.
  intros R [Align [Account All]] At.
  pose proof (endpoints _ (known_origins _ (registered _ R))) as End.
  destruct (aligned_index _ _ _ _ _ _ Align At) as [j [xs [d [J [Here Meaning]]]]].
  destruct (recorded_step _ _ _ _ Account Here) as [_ [Pos [Before [D [K Copy]]]]].
  destruct (ObservedBytes _ _ _ _ _ _ _ End Account Here) as [Loc [Views [Size [Same _]]]].
  exists d. split;[exact D|]. split;[exact Pos|]. split;[exact (owner_observes _ _ _ End D K)|].
  split;[exact (copy_notice _ _ _ _ _ Same Meaning)|]. exists j,xs. auto 7.
Qed.

Theorem SpanSafety (s : world) labels events i n a :
  registry s -> playback_of s labels events -> nth_error labels i = Some (n,span_out a) ->
  exists d, output_witness s events i n (span_out a) d /\
    app_batch a = interval (tapes s (custodian d)) (app_first a - 1) (level (span_out a)) /\
    forall j e, nth_error (app_batch a) j = Some e ->
      1 <= app_first a + j <= position d /\
      e = command_at s (custodian d) (app_first a + j).
Proof.
  intros R A At. destruct (OutputProjection _ _ _ _ _ _ R A At) as [d Result].
  exists d;split;[exact Result|]. destruct Result as [D [Pos [[Bound [_ [Tip _]]] [[First [_ Data]] _]]]].
  split;[exact Data|]. intros j e Entry.
  assert (Index : j < length (app_batch a)) by (apply nth_error_Some;congruence).
  assert (Range : app_first a - 1 < app_first a + j <= level (span_out a)) by (cbn [level];lia).
  split;[lia|].
  pose proof (interval_item _ _ _ _ Tip Range) as Actual.
  replace (app_first a + j - 1 - (app_first a - 1)) with j in Actual by lia.
  rewrite Data in Entry;unfold command_at;congruence.
Qed.

(* Neither the issuing replicas nor the span boundaries need to match. *)
Theorem SameApplicationBytes (s : world) labels events i n a j e p m b q f :
  registry s -> playback_of s labels events ->
  nth_error labels i = Some (n,span_out a) -> nth_error (app_batch a) j = Some e ->
  nth_error labels p = Some (m,span_out b) -> nth_error (app_batch b) q = Some f ->
  app_first a + j = app_first b + q -> e = f.
Proof.
  intros R A Left X Right Y Eq.
  destruct (SpanSafety _ _ _ _ _ _ R A Left) as [d [[D _] [_ L]]].
  destruct (SpanSafety _ _ _ _ _ _ R A Right) as [g [[G _] [_ U]]].
  destruct (L _ _ X) as [[Pos I] B]. destruct (U _ _ Y) as [[_ J] C].
  rewrite B,C,Eq. rewrite Eq in I,Pos.
  destruct (RegistryProjection _ R) as [Inputs [Bytes _]].
  pose proof (endpoints _ (known_origins _ (registered _ R))) as End.
  exact (AgreedEntryBytes _ _ _ _ _ _ Inputs Bytes D G
    (decision_owner _ _ (all_direct _ R _ D)) (decision_owner _ _ (all_direct _ R _ G))
    (owner_observes _ _ _ End D I) (owner_observes _ _ _ End G J) _ (conj Pos (le_n _))).
Qed.

Theorem SuccessfulRead (s : world) labels events i n epoch r k :
  registry s -> playback_of s labels events -> nth_error labels i = Some (n,read_out epoch r k) ->
  exists m voters, used s (campaign_id epoch n) (rd_round r) m /\
    rd_round r <> 0 /\ rd_index r = position (proof_decision m) /\
    evidence_read s m voters k /\ TTiming s (reported m voters k) /\
    successful_read s (reported m voters k).
Proof.
  intros R Play At. destruct (OutputProjection _ _ _ _ _ _ R Play At)
    as [d [_ [_ [_ [[m [voters [U [NZ [Key E]]]]] _]]]]].
  exists m,voters. split;[exact U|]. split;[exact NZ|]. split;[exact Key|].
  split;[exact E|]. split;[exact (proj2 (proj2 (RegistryProjection _ R)) _)|].
  exact (ReadProjection _ _ _ _ R E).
Qed.

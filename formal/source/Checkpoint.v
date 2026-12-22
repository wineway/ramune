Require Export Receive.

Definition snapshot_write c s op keep :=
  mk_write (fresh_ticket c (snap_index s)) op (c_hard c) [] (Some s) keep.
Definition publish c s := snapshot_write c s operation_publish true.

Lemma snapshot_submit c s op keep :
  open_gate c -> op <> operation_hard ->
  req_write_barrier_submit (c_barrier c) (snapshot_write c s op keep).
Proof.
  intros G Kind. unfold open_gate in G. unfold req_write_barrier_submit.
  change (io_type _) with op. rewrite G,(proj2 (Nat.eqb_neq _ _) Kind). split;reflexivity.
Qed.

Definition invalid_image c s :=
  (snap_index s <=? src_core_start c) ||
  (c_applied c <? snap_index s) || (c_durable c <? snap_index s) ||
  negb (snap_term s =? src_core_term_at c (snap_index s)) ||
  negb (src_valid_snapshot s (c_opt c) (term c)).
Definition wrong_origin c s :=
  let p := prefix_config c (snap_index s) in
  negb (configuration_eq (snap_config s) (fst p)) || negb (snap_config_index s =? snd p).
Definition checked_image c s := invalid_image c s || wrong_origin c s.

Lemma same_origin c s :
  wrong_origin c s = false <->
  (snap_config s,snap_config_index s) = prefix_config c (snap_index s).
Proof.
  unfold wrong_origin. rewrite orb_false_iff,!negb_false_iff,config_equal,Nat.eqb_eq.
  destruct (prefix_config c (snap_index s));cbn. intuition congruence.
Qed.

Theorem PublishBounds c s :
  checked_image c s = false <->
  src_core_start c < snap_index s /\ snap_index s <= c_applied c /\
  snap_index s <= c_durable c /\ snap_term s = src_core_term_at c (snap_index s) /\
  snapshot_ok s (c_opt c) (term c) /\
  (snap_config s,snap_config_index s) = prefix_config c (snap_index s).
Proof.
  unfold checked_image, invalid_image.
  rewrite !orb_false_iff,Nat.leb_gt,!Nat.ltb_ge,!negb_false_iff,Nat.eqb_eq,
    (proj2 (ValidateSnapshot _ _ _)),same_origin. tauto.
Qed.

Definition checkpoint_result c v o :=
  match v with
  | None => (c,o,status_invalid)
  | Some s =>
    if checked_image c s then (c,o,status_invalid)
    else if src_core_writing c then (c,o,status_busy)
    else (submit_write c (publish c s),set_out_io o (publish c s),status_ok)
  end.

Theorem CheckpointSource c ev o :
  retained c -> cache_ok c -> c_durable c <= c_last c ->
  req_core_handle_checkpoint c ev o /\
  src_core_handle_checkpoint c ev o = checkpoint_result c (checkpoint_value ev) o.
Proof.
  intros R Cache Dur.
  unfold req_core_handle_checkpoint,src_core_handle_checkpoint,checkpoint_result.
  destruct (checkpoint_value ev) as [s|];cbn beta iota zeta delta [present or_default negb orb].
  2: split;[repeat split;discriminate|reflexivity].
  fold (term c) (invalid_image c s). unfold checked_image.
  pose proof (term_defined c (snap_index s) R) as Term.
  pose proof (start_defined c) as Start.
  assert (Valid : req_valid_snapshot s (c_opt c) (term c)) by exact I.
  destruct (invalid_image c s) eqn:Bad.
  - split;[do 5 (split;[auto|]);exact I|reflexivity].
  - pose proof Bad as Range. unfold invalid_image in Range.
    rewrite !orb_false_iff,Nat.leb_gt,!Nat.ltb_ge in Range.
    destruct (ConfigurationAt c (snap_index s) 0 R Cache ltac:(lia)) as [Def E].
    rewrite E. cbn [config_result orb]. fold (wrong_origin c s).
    split.
    + split;[auto|]. split;[auto|]. split;[auto|]. split;[auto|]. split;[auto|].
      split;[auto|]. split;[auto|]. split;[exact Def|]. split;[auto|].
      destruct (wrong_origin c s);[exact I|]. split;[exact I|].
      destruct (src_core_writing c) eqn:W;[exact I|].
      split;[auto|]. exact (snapshot_submit c s operation_publish true
        (idle_gate _ W) ltac:(discriminate)).
    + destruct (wrong_origin c s), (src_core_writing c);reflexivity.
Qed.
Definition segment c a k := map (contents c) (seq (a+1) (k-a)).
Lemma segment_split c a k n : a <= k <= n ->
  segment c a n = segment c a k ++ segment c k n.
Proof.
  intro H. unfold segment. replace (n-a) with ((k-a)+(n-k)) by lia.
  rewrite seq_app,map_app. now replace (a+1+(k-a)) with (k+1) by lia.
Qed.

Lemma cut_cache c k : retained c -> cache_ok c -> src_core_start c <= k <= c_last c ->
  projected c = project_suffix (prefix_config c k) k (segment c k (c_last c)).
Proof.
  intros R Cache Range. rewrite Cache,<-prefix_top.
  unfold prefix_config. fold (segment c (src_core_start c) (c_last c)).
  rewrite (segment_split _ _ _ _ Range),project_join.
  unfold segment at 2. rewrite length_map,length_seq.
  now replace (src_core_start c+(k-src_core_start c)) with k by lia.
Qed.

Lemma cut_valid c d s :
  retained c -> src_core_start c <= snap_index s <= c_last c ->
  c_log d = c_log c -> c_opt d = c_opt c -> c_last d = c_last c ->
  c_base d = Some s -> retained d /\ suffix d = segment c (snap_index s) (c_last c).
Proof.
  intros [V L Top Size Cap Mirror] Range G O N B.
  assert (K : src_core_start d = snap_index s) by (rewrite start_index,B;reflexivity).
  split.
  - constructor; rewrite ?G,?K,?O,?N;auto;lia.
  - unfold suffix,segment,contents. now rewrite K,G,N.
Qed.

Theorem CheckpointRelease c s o :
  retained c -> cache_ok c -> checked_image c s = false -> c_durable c <= c_last c ->
  closed_gate c -> pending_or_empty (c_barrier c) ->
  io_type (active_write c) = operation_publish -> io_checkpoint (active_write c) = Some s ->
  req_core_release_barrier c o /\
  let '(d,q) := src_core_release_barrier c o in
  d = set_c_base (reopen c) (Some s) /\ q = unblocked c o /\
  retained d /\ cache_ok d /\ suffix d = segment c (snap_index s) (c_last c) /\
  snap_index s <= c_durable d.
Proof.
  intros R Cache Checked D Mode Reply Kind Checkpoint.
  destruct (PublishRelease _ o Mode Reply Kind) as [Def Result].
  apply PublishBounds in Checked. destruct Checked as [Low [Applied [Dur [T [Valid Origin]]]]].
  split;[exact Def|]. rewrite Result,Checkpoint.
  set (d := set_c_base (reopen c) (Some s)).
  destruct (cut_valid c d s R ltac:(lia) eq_refl eq_refl eq_refl eq_refl) as [Ret Suffix].
  do 2 (split;[reflexivity|]). split;[exact Ret|]. split;[|split;[exact Suffix|exact Dur]].
  change (projected c = project_suffix (snap_config s,snap_config_index s) (snap_index s) (suffix d)).
  rewrite Origin,Suffix. apply cut_cache;auto;lia.
Qed.

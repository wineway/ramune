Require Export Packets.
Local Opaque ids Quorum.

Record sender (s : scene) c xs : Prop := {
  sending_log : displays c xs;
  sending_origin : opt_initial (c_opt c) = genesis_mask s;
  sending_owner : anchored s (key_here c) xs;
  sending_commit : covered s xs (c_commit c);
  sending_base : src_core_start c <= c_commit c
}.

Lemma display_same c d xs : displays c xs ->
  c_opt d = c_opt c -> c_base d = c_base c -> c_last d = c_last c ->
  c_log d = c_log c -> projected d = projected c -> displays d xs.
Proof.
  intros [Log Cache L Root Contents] O B Last G Cfg.
  assert (Start : src_core_start d = src_core_start c) by (rewrite !start_index,B;auto).
  constructor.
  - apply (same_storage c);auto.
  - unfold cache_ok,image_config,image,suffix,contents. cbn [recov_suffix recov_base].
    rewrite Cfg,Last,Start,G,O,B. exact Cache.
  - now rewrite Last.
  - now rewrite O,B.
  - intros i I. rewrite Start,Last in I. unfold contents. rewrite G. exact (Contents i I).
Qed.
Lemma sender_flights s c xs i w :
  sender s c xs -> sender s (with_flights c i w) xs.
Proof.
  intros [D G A Covered Index]. constructor;try assumption.
  apply (display_same c);auto.
Qed.

Lemma broadcast_append s c xs peer tag k batch :
  sender s c xs -> src_core_start c <= k -> k + length batch <= c_last c ->
  batch = interval xs k (k+length batch) ->
  let m := mk_message (opt_group (c_opt c)) (here c) peer rpc_append (term c)
    tag k (src_core_term_at c k) (c_commit c) batch None in
  append_packet s m xs.
Proof.
  intros [D G Anchor Index Low] Start High Body m. pose proof (display_length _ _ D) as Size.
  constructor.
  - exact Anchor.
  - rewrite Size. exact (top_range _ (display_log _ _ D)).
  - exact Index.
  - change (k + length batch <= length xs). lia.
  - exact (shown_term _ _ k D ltac:(lia)).
  - exact Body.
Qed.

Lemma snapshot_body s c xs m snap :
  sender s c xs -> source_key m = key_here c ->
  c_base c = Some snap -> msg_checkpoint m = Some snap ->
  image_packet s m snap (firstn (snap_index snap) xs).
Proof.
  intros [D G [A P] Index Low] Key B Attached.
  pose proof (display_base _ _ D) as Root. rewrite B in Root.
  pose proof (root_bounds _ _ _ Root) as Bound. cbn [cut] in Bound.
  rewrite start_index,B in Low. cbn [cut] in Low.
  constructor.
  - rewrite Key. split;[exact A|exact (prefix_extend _ _ _ (prefix_cut _ _) P)].
  - exact Attached.
  - rewrite length_firstn;lia.
  - rewrite <-G. exact (root_config _ _ _ Root).
  - exact (root_term _ _ _ Root).
  - apply (covered_copy _ xs);[exact (covered_down _ _ _ _ Index Low)|].
    apply share_sym,share_prefix;[apply prefix_cut|rewrite length_firstn;lia].
Qed.

Theorem Outbound (s : world) c xs i tag :
  sender s c xs -> rep_ok (c_replication c) -> node i ->
  ready_to_send c i = true -> certified s (outgoing c i tag).
Proof.
  intros Send W I Ready. destruct (ready_bounds _ _ W I Ready) as [_ [Positive Top]].
  pose proof (sending_log _ _ _ Send) as D. pose proof (display_log _ _ D) as R.
  unfold outgoing. cbn zeta.
  destruct (Nat.leb_spec (send_next c i) (src_core_start c)) as [Old|New].
  - destruct (c_base c) as [snap|] eqn:Base.
    + cbn [certified msg_type rpc_install]. exists snap,(firstn (snap_index snap) xs).
      apply (snapshot_body _ _ _ _ _ Send);auto.
    + rewrite start_index,Base in Old. cbn [cut] in Old;lia.
  - cbn [certified msg_type rpc_append]. exists xs.
    pose proof (proj2 (sliced _ _ R New Top)) as Bound.
    apply (broadcast_append _ _ _ i tag (send_next c i - 1) (slice c (send_next c i)) Send ltac:(lia) Bound).
    rewrite <-(segment_exact _ _ (send_next c i - 1) (send_next c i - 1 + length (slice c (send_next c i))) D ltac:(lia) ltac:(lia)).
    unfold segment.
    replace (send_next c i - 1 + length (slice c (send_next c i)) - (send_next c i - 1)) with (length (slice c (send_next c i))) by lia. replace (send_next c i - 1 + 1) with (send_next c i) by lia.
    unfold slice. rewrite length_map,length_seq. reflexivity.
Qed.
Lemma heartbeat_authentic (s : world) c xs i :
  sender s c xs -> pipeline c -> node i -> certified s (empty_append c i).
Proof.
  intros Send Order I. pose proof (send_position _ _ _ (Order _ I)).
  pose proof (live_range _ (display_log _ _ (sending_log _ _ _ Send))).
  set (k := heartbeat_position c i).
  assert (L : src_core_start c <= k <= c_last c) by (unfold k,heartbeat_position;lia).
  cbn [certified empty_append msg_type rpc_append]. exists xs. fold k.
  apply (broadcast_append _ _ _ _ _ k [] Send (proj1 L) ltac:(cbn [length];lia)).
  unfold interval. rewrite Nat.add_0_r,skipn_all2 by (rewrite length_firstn;lia);reflexivity.
Qed.

Lemma all_packets (s : world) c xs ns serial :
  sender s c xs -> rep_ok (c_replication c) -> Forall node ns ->
  authentic s (packets c serial ns).
Proof.
  intros Send W Nodes. revert serial. induction Nodes;intro k;cbn [packets];[constructor|].
  destruct (ready_to_send c x) eqn:Ready;[constructor;[exact (Outbound _ _ _ _ _ Send W H Ready)|apply IHNodes]|apply IHNodes].
Qed.
Lemma append_out (s : world) c xs ns o d q :
  sender s c xs -> rep_ok (c_replication c) -> Forall node ns ->
  authentic s (out_sends o) ->
  transmitted c o (packets c (c_serial c) ns) d q -> authentic s (out_sends q).
Proof.
  intros Send W N Sent Step. rewrite (wire_out _ _ _ _ _ Step). cbn [set_out_sends out_sends].
  apply Forall_app. split;[exact Sent|exact (all_packets _ _ _ _ _ Send W N)].
Qed.
Lemma voters_valid c : quorum_ok (c_config c) -> word (chg_target (c_change c)) -> Forall node (recipients c).
Proof.
  intros Q W. apply Forall_forall. exact (proj1 (proj2 (proj2 (RecipientsSource c (target_width _ Q W))))).
Qed.

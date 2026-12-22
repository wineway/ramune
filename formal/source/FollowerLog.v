Require Export Choice.

Lemma same_storage c d : c_opt d = c_opt c -> src_core_start d = src_core_start c ->
  c_last d = c_last c -> c_log d = c_log c -> retained c -> retained d.
Proof. intros O A L G [V R H S B M]. constructor;rewrite ?O,?A,?L,?G;auto. Qed.

Lemma same_configuration c d : c_opt d = c_opt c -> c_base d = c_base c ->
  c_last d = c_last c -> (forall i, contents d i = contents c i) ->
  projected d = projected c -> cache_ok c -> cache_ok d.
Proof.
  intros O B L G P Cache. unfold cache_ok,image_config,image,suffix in *.
  cbn [recov_base recov_suffix] in *.
  assert (A : src_core_start d = src_core_start c) by (rewrite !start_index,B;reflexivity).
  rewrite O,B,L,P,A. rewrite (map_ext _ _ G). exact Cache.
Qed.

Lemma cache_extended c xs :
  retained c -> cache_ok c -> log_delta c xs (append_many c xs) ->
  cache_ok (append_many c xs).
Proof.
  intros R Cache D. pose proof (suffix_delta _ _ _ R D) as Next.
  pose proof (AppendFrame c xs) as Shape. cbn zeta in Shape.
  assert (P : projected (append_many c xs) = project_suffix (projected c) (c_last c) xs)
    by (rewrite Shape;destruct (project_suffix (projected c) (c_last c) xs);reflexivity).
  assert (B : c_base (append_many c xs) = c_base c) by (rewrite Shape;reflexivity).
  unfold cache_ok,image_config,image in *. cbn [recov_base recov_suffix] in *.
  rewrite Next, project_join, (delta_opt _ _ _ D), B, <-Cache.
  rewrite <-start_index,suffix_length. pose proof (live_range _ R).
  replace (src_core_start c + (c_last c - src_core_start c)) with (c_last c) by lia. exact P.
Qed.

Definition trimmed c k :=
  set_c_learned (set_c_last (set_c_durable c (k-1)) (k-1)) (Nat.min (c_learned c) (k-1)).
Definition trim_to c k := src_core_refresh (trimmed c k).
Lemma trim_valid c k : retained c -> src_core_start c < k <= c_last c ->
  req_core_refresh (trimmed c k) /\
  trim_to c k = refreshed (trimmed c k) /\
  retained (trim_to c k) /\ cache_ok (trim_to c k) /\
  c_read (trim_to c k) = empty_pending_read.
Proof.
  intros R [A H]. assert (T : retained (trimmed c k)).
  { destruct R as [V B L C Size Mirror]. constructor;[exact V| | | |exact Size|exact Mirror].
    - change (src_core_start c <= k - 1). lia.
    - change (k-1 < log_limit). lia.
    - change (k-1-src_core_start c <= ring_capacity (c_log c)). lia. }
  destruct (RefreshSource _ T) as [Def [Result Tail]].
  split; [exact Def|]. split; [exact Result|]. split;[|exact Tail].
  unfold trim_to. rewrite Result. apply (same_storage (trimmed c k)); [reflexivity|reflexivity|reflexivity|reflexivity|exact T].
Qed.

Record append_base c k d : Prop := {
  base_retains : retained d;
  base_cache : cache_ok d;
  base_position : c_last d = k - 1;
  base_log : c_log d = c_log c;
  base_snapshot : c_base d = c_base c;
  base_option : c_opt d = c_opt c;
  base_commit : c_commit d = c_commit c;
  base_term : c_hard d = c_hard c;
  base_serial : c_serial d = c_serial c;
  base_open : open_gate d
}.
Lemma trim_base c k : retained c -> open_gate c -> src_core_start c < k <= c_last c ->
  req_core_refresh (trimmed c k) /\ append_base c k (trim_to c k) /\
  c_durable (trim_to c k) = k-1 /\ c_learned (trim_to c k) = Nat.min (c_learned c) (k-1).
Proof.
  intros R Open A. destruct (trim_valid c k R A) as [Def [E [B [Cache _]]]].
  split; [auto|]. split.
  - constructor;[exact B|exact Cache|..];rewrite E;[reflexivity..|exact Open].
  - rewrite E;split;reflexivity.
Qed.

Definition extend_from c m k := append_many c (remaining m k).
Lemma follower_append c m k b :
  append_allowed c m k -> append_base c k b -> batch_end m < log_limit ->
  let d := extend_from b m k in
  fold_safe src_core_append_entry req_core_append_entry (remaining m k) b /\
  log_delta b (remaining m k) d /\ cache_ok d /\ c_last d = batch_end m /\
  (forall i, src_core_start c < i < k ->
     contents d i = contents c i /\ metadata d i = metadata c i) /\
  forall i, msg_index m < i <= batch_end m -> contents d i = incoming m i.
Proof.
  intros [Shared Scan Position Bytes Space Window Idle Valid]
    [R Cache L G A O Commit Hard Serial Gate] Top d.
  pose proof (overlap_range _ _ _ _ Scan) as Bounds. destruct Shared as [[Low High] Matched].
  destruct (remaining_size m k ltac:(lia)) as [Size Eq].
  assert (Start : src_core_start b = src_core_start c) by (rewrite !start_index,A;auto).
  assert (Fit : fits b (length (remaining m k))) by (unfold fits;rewrite L,O,Start;lia).
  destruct (AppendRange _ _ R Fit (extension_data _ _ _ _ Valid)) as [Def Delta].
  split; [exact Def|]. split; [exact Delta|].
  split;[exact (cache_extended _ _ R Cache Delta)|].
  destruct Delta as [Next Last _ _ _ Old New]. fold (extend_from b m k) in Last,Old,New. fold d in Last,Old,New.
  assert (Before : forall i, src_core_start c < i < k ->
       contents d i = contents c i /\ metadata d i = metadata c i).
  { intros i I. specialize (Old i ltac:(lia)). unfold contents,metadata in *. now rewrite G in Old. }
  split;[lia|]. split;[auto|]. intros i I.
  destruct (lt_dec i k).
  - rewrite (proj1 (Before i ltac:(lia))). apply (overlap_entries _ _ _ _ Scan). lia.
  - specialize (New (i-k) _ (remaining_at m k i ltac:(lia) ltac:(lia))).
    replace (c_last b + 1 + (i-k)) with i in New by lia. apply New.
Qed.

Require Export FollowerLog.

Definition pending_io d op k xs :=
  if exclusive d op k (length xs)
  then submit_write d (new_write d op k xs) else mark d k (length xs).
Definition follower_write b m k op :=
  pending_io (extend_from b m k) op k (remaining m k).
Definition request_io c m k op o := set_out_io o (new_write c op k (remaining m k)).

Record matches_request c m d : Prop := {
  matched_log : retained d;
  matched_cache : cache_ok d;
  matched_base : c_base d = c_base c;
  matched_opt : c_opt d = c_opt c;
  matched_commit : c_commit d = c_commit c;
  matched_hard : c_hard d = c_hard c;
  matched_finish : batch_end m <= c_last d;
  matched_previous : src_core_term_at d (msg_index m) = msg_log_term m;
  matched_inherited : forall i, src_core_start c < i <= msg_index m -> contents d i = contents c i;
  matched_entries : forall i, msg_index m < i <= batch_end m -> contents d i = incoming m i;
  matched_prefix : forall i, src_core_start c < i <= c_commit c -> contents d i = contents c i
}.

Lemma pending_fields d op k xs :
  let z := pending_io d op k xs in
  c_serial z = S (c_serial d) /\ c_durable z = c_durable d /\
  c_learned z = c_learned d /\ c_last z = c_last d /\ c_base z = c_base d /\
  c_opt z = c_opt d /\ c_hard z = c_hard d /\ c_commit z = c_commit d /\
  projected z = projected d /\ (forall i, contents z i = contents d i) /\
  (retained d -> retained z).
Proof.
  unfold pending_io. destruct (exclusive _ _ _ _);cbn zeta.
  - do 9 (split;[reflexivity|]). split;[intro;reflexivity|]. intro. now apply (same_storage d).
  - do 9 (split;[reflexivity|]). split;[intro;reflexivity|].
    intro. apply meta_retained,meta_retained. now apply (same_storage d).
Qed.

Lemma prefix_term c d i : src_core_start c <= i <= c_last c -> i <= c_last d ->
  c_base d = c_base c ->
  (src_core_start c < i -> contents d i = contents c i) ->
  src_core_term_at d i = src_core_term_at c i.
Proof.
  intros [Low H] L B Same.
  assert (A : src_core_start d = src_core_start c) by (rewrite !start_index,B;auto).
  destruct (Nat.eq_dec i (src_core_start c)) as [E|N].
  - unfold src_core_term_at. rewrite A,B,(proj2 (Nat.ltb_ge _ _) H),(proj2 (Nat.ltb_ge _ _) L).
    now rewrite E,Nat.eqb_refl.
  - rewrite !term_slot,Same by lia. reflexivity.
Qed.

Lemma pending_defined c m k b op o :
  append_allowed c m k -> append_base c k b -> batch_end m < log_limit ->
  envelope m (c_opt c) -> fresh_io o ->
  (op = operation_append \/ op = operation_replace) ->
  let xs := remaining m k in let d := extend_from b m k in
  fold_safe src_core_append_entry req_core_append_entry xs b /\
  req_core_issue d op k (length xs) o /\
  src_core_issue d op k (length xs) o = (follower_write b m k op,request_io c m k op o).
Proof.
  intros Allow Base Top E F Op xs d.
  destruct (follower_append _ _ _ _ Allow Base Top) as [Defs [Delta [Cache [Last [Old New]]]]].
  pose proof (proj1 (write_shared _ _ _ Allow)) as Range.
  pose proof (overlap_range _ _ _ _ (write_overlap _ _ _ Allow)) as [Low High].
  pose proof (write_position _ _ _ Allow) as Position.
  destruct (remaining_size m k ltac:(lia)) as [[Pos Len] End].
  destruct Base as [R Config L G A O C H Ser Gate].
  assert (Begin : src_core_start b = src_core_start c) by (rewrite !start_index,A;auto).
  pose proof (rpc_size _ _ E) as Bound.
  fold xs in Pos,Len,End,Delta,Defs. fold d in Delta,Cache,Last,Old,New.
  pose proof (delta_view _ _ _ R Delta Pos ltac:(rewrite O;lia)) as View.
  destruct Delta as [D Size Opt Start Hard Before After].
  replace (c_last b + 1) with k in View by lia.
  rewrite ViewExact in View by (auto;rewrite ?Opt,?O;lia).
  pose proof (AppendFrame b xs) as Frame. cbn zeta in Frame.
  change (d = append_frame b (c_last d) (c_log d) (project_suffix (projected b) (c_last b) xs)
      (read_after (c_read b) xs)) in Frame.
  assert (Open : open_gate d) by (rewrite Frame;exact Gate).
  assert (S : c_serial d = c_serial c) by (rewrite Frame;exact Ser).
  destruct (IssueSource d op k (length xs) o D Open F Op
    ltac:(lia) Pos ltac:(lia) ltac:(rewrite Opt,O;lia)) as [Def Result].
  split; [exact Defs|]. split;[exact Def|]. cbn zeta in Result.
  rewrite View in Result. rewrite Result.
  unfold follower_write,pending_io,request_io. fold d xs.
  unfold new_write,fresh_ticket. now rewrite S,Opt,O,Hard,H.
Qed.
Theorem FollowerWriteSource c m k b op :
  append_allowed c m k -> append_base c k b -> batch_end m < log_limit ->
  let z := follower_write b m k op in
  matches_request c m z /\ c_durable z = c_durable b /\
  c_learned z = c_learned b /\ c_last z = batch_end m /\
  c_serial z = S (c_serial c).
Proof.
  intros Allow Base Top z.
  destruct (follower_append _ _ _ _ Allow Base Top) as [Defs [Delta [Cache [Last [Old New]]]]].
  pose proof (write_shared _ _ _ Allow) as [Range Matched].
  pose proof (overlap_range _ _ _ _ (write_overlap _ _ _ Allow)) as [Low High].
  pose proof (write_position _ _ _ Allow) as Position.
  destruct Base as [R Config L G A O C H Ser Gate].
  set (d := extend_from b m k) in *.
  destruct (pending_fields d op k (remaining m k))
    as [Serial [Dur [Learn [Size [Snap [Opt [Hard [Commit [P [Same Ret]]]]]]]]]].
  unfold follower_write in z. fold d in z.
  fold z in Serial,Dur,Learn,Size,Snap,Opt,Hard,Commit,P,Same,Ret.
  pose proof (AppendFrame b (remaining m k)) as Frame. cbn zeta in Frame.
  fold (extend_from b m k) in Frame. fold d in Frame.
  assert (Bc : c_base z = c_base c) by (rewrite Snap,Frame;exact A).
  split.
  - constructor.
    + apply Ret. exact (delta_retained _ _ _ Delta).
    + exact (same_configuration _ _ Opt Snap Size Same P Cache).
    + exact Bc.
    + rewrite Opt,Frame. exact O.
    + rewrite Commit,Frame. exact C.
    + rewrite Hard,Frame. exact H.
    + lia.
    + rewrite (prefix_term c z (msg_index m) Range ltac:(lia) Bc).
      * now apply Nat.eqb_eq.
      * intro. rewrite Same. apply Old. lia.
    + intros i I. rewrite Same. apply Old. lia.
    + intros i I. rewrite Same. auto.
    + intros i I. rewrite Same. apply Old. lia.
  - rewrite Dur,Learn,Size,Last,Serial,Frame. split;[reflexivity|]. split;[reflexivity|].
    split;[reflexivity|]. now f_equal.
Qed.

Theorem ShortDuplicate c m k :
  retained c -> cache_ok c -> shares c m -> overlap c m (msg_index m + 1) k ->
  batch_end m < k -> matches_request c m c.
Proof.
  intros R Cache [Range T] Scan Short.
  destruct (overlap_duplicate _ _ _ Scan Short) as [Last Same].
  constructor;auto;now apply Nat.eqb_eq.
Qed.

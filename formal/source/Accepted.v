Require Export WriteBase.
Local Opaque ids Quorum.

Lemma agreed_write s c xs m k ys :
  registry s -> local_log s c xs -> append_packet s m ys -> append_allowed c m k ->
  shares_to xs (delivered_prefix m ys) (k-1).
Proof.
  intros R L A W. exact (ScanPrefix _ _ _ _ _ _ R L A (write_shared _ _ _ W) (write_overlap _ _ _ W)).
Qed.
Lemma sent_bound s m ys :
  append_packet s m ys -> batch_end m < log_limit.
Proof.
  intro A. exact (Nat.le_lt_trans _ _ _ (append_point _ _ _ A) (append_limit _ _ _ A)).
Qed.
Lemma accepted_log s c xs d m k ys :
  registry s -> local_log s c xs -> append_packet s m ys ->
  msg_term m = term c -> append_allowed c m k ->
  matches_request c m d -> c_last d = batch_end m ->
  local_log s d (delivered_prefix m ys).
Proof.
  intros R L A Epoch W M Last.
  pose proof (matched_opt _ _ _ M) as Opt. pose proof (matched_hard _ _ _ M) as Hard.
  pose proof (matched_base _ _ _ M) as Base.
  pose proof (agreed_write _ _ _ _ _ _ R L A W) as Copy.
  pose proof (proj1 (write_shared _ _ _ W)) as B.
  pose proof (proj1 (overlap_range _ _ _ _ (write_overlap _ _ _ W))) as Prev.
  pose proof (site_log _ _ _ L) as D.
  constructor.
  - rewrite Opt;exact (site_options _ _ _ L).
  - rewrite Opt;exact (site_origin _ _ _ L).
  - constructor.
    + exact (matched_log _ _ _ M).
    + exact (matched_cache _ _ _ M).
    + rewrite Last;exact (delivered_size _ _ _ A).
    + rewrite Opt,Base. apply (root_copy _ _ _ _ (display_base _ _ D)).
      apply (short_share _ _ _ _ Copy);rewrite <-start_index;lia.
    + intros i I. rewrite Last,!start_index,Base,<-start_index in I.
      destruct (le_dec i (msg_index m)).
      * rewrite (matched_inherited _ _ _ M i ltac:(lia)),(display_contents _ _ D i ltac:(lia)).
        rewrite (share_slot _ _ _ i Copy ltac:(lia));reflexivity.
      * rewrite (matched_entries _ _ _ M i ltac:(lia)),(body_item _ _ _ i A ltac:(lia)).
        unfold delivered_prefix;rewrite slot_view by lia;reflexivity.
  - rewrite Hard;exact (site_hard _ _ _ L).
  - unfold term;rewrite Hard,Opt,Base;exact (site_base _ _ _ L).
  - right. exists (source_key m). split;[exact (delivered_origin _ _ _ A)|].
    unfold term;rewrite Hard;exact (Nat.eq_le_incl _ _ Epoch).
Qed.

Lemma previous_learned s c xs m k ys b op :
  registry s -> local_log s c xs -> positions s c xs ->
  append_packet s m ys -> append_allowed c m k -> edit_base c k b op ->
  covered s (delivered_prefix m ys) (c_learned b).
Proof.
  intros R L P A W B.
  pose proof (agreed_write _ _ _ _ _ _ R L A W) as Copy.
  pose proof (site_learned _ _ _ P) as Learn.
  pose proof (local_length _ _ _ L) as Size.
  pose proof (covered_size _ _ _ Learn).
  destruct (base_control _ _ _ _ _ (local_retained _ _ _ L) (site_application _ _ _ P)
    (proj2 (site_durable _ _ _ P)) W B) as [_ [_ [_ [_ [_ [Before _]]]]]].
  destruct Before as [->|[-> E]].
  - exact (covered_copy _ _ _ _ (covered_down _ _ _ _ Learn (Nat.le_min_l _ _))
       (short_share _ _ _ _ Copy (Nat.le_min_r _ _))).
  - apply (covered_copy _ _ _ _ Learn);apply (short_share _ _ _ _ Copy);lia.
Qed.

Lemma accepted_positions s c xs m k ys b op :
  registry s -> local_log s c xs -> positions s c xs -> c_state c = phase_follower ->
  append_packet s m ys -> append_allowed c m k -> edit_base c k b op ->
  let d := follower_write b m k op in
  src_core_start c <= c_durable d <= batch_end m ->
  pending_acks s d (delivered_prefix m ys) ->
  positions s d (delivered_prefix m ys).
Proof.
  intros R L P F A W B d Bound Pend.
  pose proof (agreed_write _ _ _ _ _ _ R L A W) as Copy.
  destruct (FollowerWriteSource _ _ _ _ op W (edit_ready _ _ _ _ B) (sent_bound _ _ _ A))
    as [M [_ [Learn [Last _]]]].
  pose proof (site_application _ _ _ P) as Cursor.
  pose proof (matched_commit _ _ _ M) as Com.
  pose proof (write_position _ _ _ W) as K.
  destruct (control_base _ _ _ _ _ (local_retained _ _ _ L) F Cursor W B)
    as [[Opt [App Busy]] _].
  fold d in Com,Learn,Last,M,App,Busy.
  assert (Start : src_core_start d = src_core_start c)
    by (rewrite !start_index,(matched_base _ _ _ M);reflexivity).
  constructor.
  - rewrite Start,Last;exact Bound.
  - apply (monotone_cursors _ _ Cursor Start App Busy);lia.
  - rewrite Com. apply (covered_copy _ _ _ _ (site_committed _ _ _ P)).
    apply (short_share _ _ _ _ Copy);lia.
  - rewrite Learn;exact (previous_learned _ _ _ _ _ _ _ _ R L P A W B).
  - exact Pend.
Qed.

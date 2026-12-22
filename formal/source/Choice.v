Require Export Plan.

Record append_allowed c m k : Prop := {
  write_shared : shares c m;
  write_overlap : overlap c m (msg_index m+1) k;
  write_position : c_commit c < k <= batch_end m;
  write_agrees : malformed c m k = false;
  write_space : batch_end m - src_core_start c <= opt_capacity (c_opt c);
  write_window : batch_end m - Nat.min (c_durable c) (k-1) <= opt_window (c_opt c);
  write_idle : (k <= c_last c \/ existsb src_entry_membership (remaining m k) = true) ->
    src_core_writing c = false;
  write_extension : extension (suffix_config c k) (src_core_term_at c (k-1))
    (term c) (remaining m k)
}.

Inductive choice c m k : label -> Prop :=
| too_old : msg_index m < src_core_start c -> choice c m k L_compacted
| refused : choice c m k L_reject
| repeated : shares c m -> overlap c m (msg_index m+1) k ->
    batch_end m < k -> choice c m k L_duplicate
| enlarged : append_allowed c m k -> k = c_last c + 1 -> choice c m k L_extend
| rewritten : append_allowed c m k -> k <= c_last c -> choice c m k L_replace.

Theorem AppendChoice c m k : append_check c m k -> choice c m k (plan_label c m k).
Proof.
  intro Check. unfold plan_label,AppendPlan_Plan.
  destruct (Nat.ltb_spec (msg_index m) (src_core_start c));[constructor;auto|].
  destruct (Nat.ltb_spec (c_last c) (msg_index m));[apply refused|].
  destruct (at_previous c m) eqn:T;[|apply refused]. cbn [orb negb].
  assert (Shared : shares c m) by (split;[lia|exact T]).
  pose proof (scanned_entries _ _ _ Check Shared) as Scan.
  destruct (Nat.ltb_spec (batch_end m) k);[now apply repeated|].
  destruct ((k <=? c_commit c) || negb (writable c m k)) eqn:G;[apply refused|].
  rewrite orb_false_iff,Nat.leb_gt,negb_false_iff in G.
  destruct G as [Position W].
  unfold writable,over_capacity,over_window,writing_conflict,suffix_valid in W.
  rewrite andb_true_iff,negb_true_iff,!orb_false_iff,!Nat.ltb_ge,andb_false_iff,
    (proj2 (ExtensionSource _ _ _ _ _)) in W.
  destruct W as [[[[B F] Room] Idle] Valid].
  assert (OK : append_allowed c m k).
  { constructor;auto. intros Case. destruct Idle as [Idle|Idle];auto.
    rewrite orb_false_iff,Nat.leb_gt in Idle. intuition (try lia;congruence). }
  destruct (Nat.leb_spec k (c_last c));[now apply rewritten|].
  apply enlarged;auto. pose proof (overlap_range _ _ _ _ Scan).
  unfold common in *. lia.
Qed.

Lemma replace_conflict c m k : append_allowed c m k -> k <= c_last c ->
  entry_term (contents c k) <> entry_term (incoming m k).
Proof.
  intros [_ _ [_ End] Test _ _ _ _] Conflict.
  unfold malformed in Test.
  rewrite (proj2 (Nat.leb_le k (common c m)) ltac:(unfold common;lia)) in Test.
  exact (proj1 (Nat.eqb_neq _ _) Test).
Qed.

Lemma remaining_size m k :
  msg_index m < k <= batch_end m ->
  0 < length (remaining m k) <= length (msg_batch m) /\
  k + length (remaining m k) = batch_end m + 1.
Proof. unfold remaining,batch_end. rewrite length_skipn. lia. Qed.

Lemma remaining_at m k i :
  msg_index m < k -> k <= i <= batch_end m ->
  nth_error (remaining m k) (i-k) = Some (incoming m i).
Proof.
  intros A B. unfold remaining,incoming. unfold batch_end in B.
  rewrite nth_error_skipn.
  replace (k - 1 - msg_index m + (i - k)) with (i - 1 - msg_index m) by lia.
  apply nth_error_nth'. lia.
Qed.

Lemma overlap_duplicate c m k : overlap c m (msg_index m+1) k -> batch_end m < k ->
  batch_end m <= c_last c /\ forall i, msg_index m < i <= batch_end m -> contents c i = incoming m i.
Proof. intros [[L U] Same _] H. unfold common in U. split;[lia|intros;apply Same;lia]. Qed.

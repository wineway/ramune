Require Export Win.

Definition batch_end m := msg_index m + length (msg_batch m).
Definition incoming m i := nth (i - 1 - msg_index m) (msg_batch m) empty_entry.
Definition remaining m i := skipn (i - 1 - msg_index m) (msg_batch m).
Definition common c m := Nat.min (batch_end m) (c_last c).

Definition seek_hint c t n : flow nat append_plan_t :=
  if (src_core_start c + 1 <? n) && (src_core_term_at c (n-1) =? t)
  then again (Nat.pred n) else leave n.
Definition check_hint c t n :=
  req_core_start c /\ src_core_start c + 1 <= max_serial /\
  ((src_core_start c + 1 <? n) = true -> 1 <= n /\ req_core_term_at c (n-1)) /\
  if (src_core_start c + 1 <? n) && (src_core_term_at c (n-1) =? t) then 0 < n else True.

Lemma conflict_hint c n t fuel :
  retained c -> src_core_start c <= n -> n < fuel ->
  cycle_safe fuel (seek_hint c t) (check_hint c t) n /\
  exists k, cycle fuel (seek_hint c t) n = inl k /\
    src_core_start c <= k <= n /\
    (src_core_start c + 1 < k -> src_core_term_at c (k-1) <> t) /\
    (forall i, k <= i < n -> src_core_term_at c i = t).
Proof.
  revert n. induction fuel;intros n R A N; [lia|].
  cbn [cycle cycle_safe]. unfold check_hint,seek_hint at 1 2 3.
  pose proof (start_defined c). pose proof (live_range _ R). pose proof (top_range _ R).
  pose proof machine_bounds.
  assert (F : (src_core_start c + 1 <? n) = true -> 1 <= n /\ req_core_term_at c (n-1)).
  { rewrite Nat.ltb_lt. split;[lia|apply term_defined;auto]. }
  destruct ((src_core_start c + 1 <? n) && (src_core_term_at c (n-1) =? t)) eqn:Step.
  - rewrite andb_true_iff,Nat.ltb_lt,Nat.eqb_eq in Step.
    destruct (IHfuel (Nat.pred n) R ltac:(lia) ltac:(lia)) as [Safe [k [E [I [K Same]]]]].
    split;[split;[split;[auto|split;[lia|now split;[|lia]]]|exact Safe]|].
    exists k. split;[exact E|]. split;[lia|]. split;[auto|].
    intros i J. destruct (Nat.eq_dec i (n-1)) as [->|Diff];[tauto|apply Same;lia].
  - rewrite andb_false_iff,Nat.ltb_ge,Nat.eqb_neq in Step.
    split;[split;[split;[auto|split;[lia|now split]]|exact I]|].
    exists n. split;[reflexivity|]. split;[lia|]. split;[intuition lia|intros;lia].
Qed.

Lemma term_slot c i : src_core_start c < i <= c_last c ->
  src_core_term_at c i = entry_term (contents c i).
Proof.
  intros [A B]. unfold src_core_term_at.
  rewrite (proj2 (Nat.ltb_ge _ _) B), (proj2 (Nat.ltb_ge i (src_core_start c)) ltac:(lia)),
          (proj2 (Nat.eqb_neq i (src_core_start c)) ltac:(lia)). reflexivity.
Qed.

Definition same_term c m i := entry_term (contents c i) =? entry_term (incoming m i).
Definition seek_overlap c m (p : nat * nat) : flow (nat * nat) append_plan_t :=
  let '(i,t) := p in
  if i <=? common c m then
    if negb (same_term c m i) then leave (i,t)
    else if negb (entry_eq (contents c i) (incoming m i))
         then answer (mk_append_plan plan_action_reject i)
         else again (S i,entry_term (contents c i))
  else leave (i,t).
Definition check_overlap c m (p : nat * nat) :=
  let '(i,t) := p in
  if i <=? common c m then
    req_log_ring_at (c_log c) (mk_log_index i) /\
    1 <= i /\ msg_index m <= i-1 /\ i-1-msg_index m < length (msg_batch m) /\
    if negb (same_term c m i) then True
    else req_entry_eq (contents c i) (incoming m i) /\
         if negb (entry_eq (contents c i) (incoming m i)) then True
         else i < max_serial
  else True.
Definition malformed c m i := (i <=? common c m) && same_term c m i.
Definition overlap_exit c m i : (nat * nat) + append_plan_t :=
  if malformed c m i then inr (mk_append_plan plan_action_reject i)
  else inl (i,src_core_term_at c (i-1)).
Record overlap c m a k : Prop := {
  overlap_range : a <= k <= common c m + 1;
  overlap_entries : forall i, a <= i < k -> contents c i = incoming m i;
  overlap_stop : k <= common c m -> contents c k <> incoming m k
}.

Lemma overlap_now c m i : i <= common c m + 1 ->
  (i <= common c m -> contents c i <> incoming m i) -> overlap c m i i.
Proof. intros. constructor;auto;intros;lia. Qed.

Lemma overlap_step c m i k : contents c i = incoming m i ->
  overlap c m (S i) k -> overlap c m i k.
Proof.
  intros Equal [B Same End]. constructor;auto;[lia|]. intros j J.
  destruct (Nat.eq_dec j i) as [->|Other];auto. apply Same;lia.
Qed.
Lemma overlap_loop c m i t fuel :
  retained c -> src_core_start c <= msg_index m -> msg_index m < i ->
  i <= common c m + 1 -> common c m + 1 < i + fuel ->
  t = src_core_term_at c (i-1) ->
  cycle_safe fuel (seek_overlap c m) (check_overlap c m) (i,t) /\
  exists k, cycle fuel (seek_overlap c m) (i,t) = overlap_exit c m k /\ overlap c m i k.
Proof.
  revert i t. induction fuel;intros i t R A Low High Fuel T;[lia|].
  cbn [cycle_safe cycle]. unfold check_overlap,seek_overlap at 1 2 3. cbn beta iota zeta.
  destruct (i <=? common c m) eqn:Inside.
  - pose proof (proj1 (Nat.leb_le _ _) Inside) as B.
    pose proof B as J. unfold common,batch_end in J.
    pose proof (top_range _ R). pose proof machine_bounds.
    pose proof (proj1 (access_defined _ i (valid_ring _ R) ltac:(lia))) as Def.
    pose proof (ComparisonBounds _ i (incoming m i) R) as Compare.
    destruct (same_term c m i) eqn:Tag; cbn [negb].
    + destruct (entry_eq (contents c i) (incoming m i)) eqn:Test;cbn [negb].
      * assert (E : entry_term (contents c i) = src_core_term_at c (S i-1)).
        { rewrite Nat.sub_1_r. cbn [Nat.pred]. symmetry. apply term_slot;lia. }
        destruct (IHfuel (S i) _ R A ltac:(lia) ltac:(lia) ltac:(lia) E)
          as [Safe [k [Found Later]]].
        split;[split;[split;[exact Def|split;[lia|split;[lia|split;[lia|split;[exact Compare|lia]]]]]|exact Safe]|].
        exists k. split; [exact Found|]. apply overlap_step;[apply EntryEquality|];auto.
      * split;[split;[split;[exact Def|split;[lia|split;[lia|split;[lia|split;[exact Compare|exact I]]]]]|exact I]|].
        exists i. split;[unfold overlap_exit,malformed;now rewrite Inside,Tag|].
        apply overlap_now;[auto|]. intros _ E. apply EntryEquality in E. congruence.
    + split;[split;[split;[exact Def|repeat split;lia]|exact I]|].
      exists i. split;[unfold overlap_exit,malformed;now rewrite Inside,Tag,T|].
      apply overlap_now;[auto|]. intros _ E. unfold same_term in Tag.
      rewrite E,Nat.eqb_refl in Tag. discriminate.
  - split;[split;exact I|]. exists i. split;[unfold overlap_exit,malformed;now rewrite Inside,T|].
    apply overlap_now;[auto|]. apply Nat.leb_gt in Inside. intros;lia.
Qed.

Definition scan_start c m := (msg_index m + 1,src_core_term_at c (msg_index m)).
Definition scan_length c := S (c_last c).

Theorem OverlapSource c m :
  retained c -> src_core_start c <= msg_index m <= c_last c ->
  cycle_safe (scan_length c) (seek_overlap c m) (check_overlap c m) (scan_start c m) /\
  exists k, cycle (scan_length c) (seek_overlap c m) (scan_start c m) = overlap_exit c m k /\
    overlap c m (msg_index m+1) k.
Proof.
  intros R [A B]. apply overlap_loop;auto;unfold common,batch_end,scan_length;try lia.
  now replace (msg_index m + 1 - 1) with (msg_index m) by lia.
Qed.

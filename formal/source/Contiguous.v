Require Export Relation Gate.

(* A complete bit is set only at a batch head. A descriptor may be on
   media even if that bit is false. The scan may not jump such a gap. *)
Definition well_formed_heads c :=
  forall i, c_durable c < i <= c_last c -> slot_complete (metadata c i) = true ->
    0 < slot_length (metadata c i) /\ i - 1 + slot_length (metadata c i) <= c_last c.

Inductive chain c : nat -> nat -> Prop :=
| Gap : forall i, i = c_last c \/ slot_complete (metadata c (i+1)) = false ->
    chain c i i
| Link : forall i n j, i < c_last c -> 0 < n -> i+n <= c_last c ->
    slot_complete (metadata c (i+1)) = true -> slot_length (metadata c (i+1)) = n ->
    chain c (i+n) j -> chain c i j.

Lemma chain_order c i j : chain c i j -> i <= j.
Proof. intro C. induction C; lia. Qed.

Lemma chain_gap c i j : chain c i j ->
  (j = c_last c \/ slot_complete (metadata c (j+1)) = false).
Proof. intro C. induction C; auto. Qed.

Lemma chain_progress c i j : chain c i j -> i < j ->
  slot_complete (metadata c (i+1)) = true.
Proof. intros C Distinct. inversion C; [lia|auto]. Qed.

Definition covered_head c i k :=
  i <= k < i + slot_length (metadata c i) /\ slot_complete (metadata c i) = true.

Lemma chain_covers c i j : chain c i j -> forall k, i < k <= j ->
  exists head, i < head <= j /\ covered_head c head k.
Proof.
  intro C. induction C; intros k K; [lia|].
  destruct (le_dec k (i+n)) as [Here|Later].
  - exists (i+1). split; [lia|]. unfold covered_head. split; [lia|assumption].
  - destruct (IHC k ltac:(lia)) as [head [Hhead Cover]]. exists head. split; auto;lia.
Qed.

Definition advance_head c : flow core_t (core_t * effects_t) :=
  if c_durable c <? c_last c then
    let s := metadata c (c_durable c + 1) in
    if negb (slot_complete s) then leave c
    else again (set_c_durable c (c_durable c + slot_length s))
  else leave c.

Definition check_head c :=
  if c_durable c <? c_last c then
    c_durable c + 1 <= max_serial /\
    req_log_ring_metadata (c_log c) (mk_log_index (c_durable c + 1)) /\
    let s := metadata c (c_durable c + 1) in
    if negb (slot_complete s) then True
    else truth (slot_length s) = true /\ c_durable c + slot_length s <= max_serial
  else True.

Lemma head_chain c i fuel :
  retained c -> well_formed_heads c -> c_durable c <= i <= c_last c ->
  c_last c - i < fuel ->
  cycle_safe fuel advance_head check_head (set_c_durable c i) /\
  exists j, i <= j <= c_last c /\ chain c i j /\
    cycle fuel advance_head (set_c_durable c i) = inl (set_c_durable c j).
Proof.
  revert i. induction fuel as [|fuel IH]; intros i Log Slots Range Fuel; [lia|].
  cbn [cycle_safe cycle]. unfold check_head,advance_head at 1 2 3.
  cbn beta iota zeta delta [set_c_durable c_last c_durable c_log].
  change (metadata (set_c_durable c i) (i+1)) with (metadata c (i+1)).
  destruct (Nat.ltb_spec0 i (c_last c)) as [Before|AtTip].
  - pose proof (proj2 machine_bounds). pose proof (top_range _ Log).
    pose proof (proj2 (access_defined _ (i+1) (valid_ring _ Log) ltac:(lia))) as Bounds.
    destruct (slot_complete (metadata c (i + 1))) eqn:Done; cbn [negb].
    + destruct (Slots (i+1) ltac:(lia) Done) as [Live Cap].
      destruct (IH (i + slot_length (metadata c (i+1))) Log Slots ltac:(lia) ltac:(lia))
        as [Safe [j [J [Tail Result]]]].
      split.
      * split; [|exact Safe]. split; [lia|]. split;auto. rewrite truth_spec. lia.
      * exists j. split; [lia|]. split; [|exact Result]. eapply Link;eauto;lia.
    + split.
      * split;[split; [lia|now split]|exact I].
      * exists i. split;[lia|]. split;[constructor;auto|reflexivity].
  - split; [split; exact I|]. exists i. split; [lia|]. split;[constructor;left;lia|reflexivity].
Qed.
Definition ack c to seq k :=
  mk_message (opt_group (c_opt c)) (opt_self (c_opt c)) to rpc_ack (hard_term (c_hard c))
    seq k 0 0 [] None.

Theorem AcknowledgeSource c to seq k o : k <= c_durable c ->
  req_core_acknowledge c to seq k o /\
  src_core_acknowledge c to seq k o =
    (c, if truth seq then send o (ack c to seq k) else o).
Proof.
  intro Bound. unfold req_core_acknowledge,src_core_acknowledge.
  destruct (truth seq); split;try reflexivity; cbn [negb];auto.
  split;[now apply Nat.leb_le|exact I].
Qed.

Definition eligible_ack c i :=
  let s := metadata c i in
  truth (slot_ack s) && (slot_ack_term s =? hard_term (c_hard c)) && (slot_sender s =? c_leader c).
Definition ack_at c i := ack c (c_leader c) (slot_ack (metadata c i)) i.
Definition seek_ack c previous o i : flow nat (core_t * effects_t) :=
  if previous <? i then
    if eligible_ack c i then
      let '(d,q) := src_core_acknowledge c (c_leader c) (slot_ack (metadata c i)) i o in
      answer (d,q)
    else again (Nat.pred i)
  else leave i.
Definition check_ack c previous o i :=
  if previous <? i then
    req_log_ring_metadata (c_log c) (mk_log_index i) /\
    if eligible_ack c i then req_core_acknowledge c (c_leader c) (slot_ack (metadata c i)) i o
    else 0 < i
  else True.

Definition none_eligible c lo hi := forall k, lo < k <= hi -> eligible_ack c k = false.

Inductive ack_search c previous o i : nat + (core_t * effects_t) -> Prop :=
| Exhausted : none_eligible c previous i -> ack_search c previous o i (inl previous)
| Found : forall k, previous < k <= i -> eligible_ack c k = true -> none_eligible c k i ->
    ack_search c previous o i (inr (c,send o (ack_at c k))).

Lemma seek_result c p o i fuel : retained c -> p <= i <= c_durable c -> i < fuel ->
  cycle_safe fuel (seek_ack c p o) (check_ack c p o) i /\
  ack_search c p o i (cycle fuel (seek_ack c p o) i).
Proof.
  revert i. induction fuel; intros i Log Range Fuel; [lia|].
  cbn [cycle cycle_safe]. unfold check_ack,seek_ack at 1 2 3.
  destruct (Nat.ltb_spec0 p i) as [Before|Done].
  - pose proof (proj2 (access_defined _ i (valid_ring _ Log) ltac:(lia))) as Check.
    destruct (eligible_ack c i) eqn:Hit.
    + destruct (AcknowledgeSource c (c_leader c) (slot_ack (metadata c i)) i o (proj2 Range))
        as [Safe Output].
      assert (Key : truth (slot_ack (metadata c i)) = true).
      { unfold eligible_ack in Hit. cbn zeta in Hit. rewrite !andb_true_iff in Hit. tauto. }
      rewrite Output,Key. split; [split; [now split|exact I]|].
      apply (Found _ _ _ _ i); auto; unfold none_eligible; intros;lia.
    + destruct (IHfuel (Nat.pred i) Log ltac:(lia) ltac:(lia)) as [Safe Search].
      split; [split;[split;auto;lia|exact Safe]|].
      destruct Search as [No|k K Eligible No].
      * constructor. intros j J. destruct (Nat.eq_dec j i);[now subst|apply No;lia].
      * apply (Found _ _ _ _ k); [lia|auto|].
        intros j J. destruct (Nat.eq_dec j i);[now subst|apply No;lia].
  - split; [split;exact I|]. replace i with p by lia. constructor. intros j H;lia.
Qed.

Definition muted c :=
  negb (c_state c =? phase_follower) || src_write_barrier_blocked (c_barrier c).
Inductive cumulative c previous o : effects_t -> Prop :=
| Suppressed : muted c = true -> cumulative c previous o o
| Silent : muted c = false -> none_eligible c previous (c_durable c) -> cumulative c previous o o
| Acknowledged : muted c = false -> forall i, previous < i <= c_durable c ->
    eligible_ack c i = true -> none_eligible c i (c_durable c) ->
    cumulative c previous o (send o (ack_at c i)).

Theorem CompleteAppendsSource c o :
  retained c -> well_formed_heads c -> c_durable c <= c_last c ->
  req_core_complete_appends c o /\
  let '(d,q) := src_core_complete_appends c o in
  d = set_c_durable c (c_durable d) /\
  c_durable c <= c_durable d <= c_last c /\
  chain c (c_durable c) (c_durable d) /\ cumulative d (c_durable c) o q.
Proof.
  intros Log Heads Tip.
  destruct (head_chain c (c_durable c) (S (c_last c)) Log Heads ltac:(lia) ltac:(lia))
    as [Safe [j [J [Path Result]]]].
  change (set_c_durable c (c_durable c)) with c in Safe,Result.
  unfold req_core_complete_appends,src_core_complete_appends. cbn zeta.
  match goal with |- context [@cycle core_t _ _ ?f _] => change f with advance_head end.
  match goal with |- context [@cycle_safe core_t _ _ _ ?f _] => change f with check_head end.
  rewrite Result. set (d := set_c_durable c j).
  fold (muted d).
  destruct (muted d) eqn:Hold.
  - split; [split;[exact Safe|split;[intro|];exact I]|].
    split;[reflexivity|]. split;[exact J|]. split; [exact Path|now apply Suppressed].
  - assert (R : retained d) by (destruct Log;constructor;auto).
    destruct (seek_result d (c_durable c) o (c_durable d) (S (c_durable d)) R
      ltac:(change (c_durable c <= j <= j);lia) ltac:(lia)) as [Checks Search].
    match goal with |- context [@cycle nat _ _ ?f _] => change f with (seek_ack d (c_durable c) o) end.
    match goal with |- context [@cycle_safe nat _ _ _ ?f _] => change f with (check_ack d (c_durable c) o) end.
    destruct Search.
    + split; [split; [exact Safe|split; [intro;exact I|split;auto]]|].
      split;[reflexivity|]. split; [exact J|]. split;[exact Path|now apply Silent].
    + split; [split; [exact Safe|split; [intro;exact I|split;auto]]|].
      split;[reflexivity|]. split; [exact J|]. split;[exact Path|now apply Acknowledged].
Qed.

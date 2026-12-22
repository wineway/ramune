Require Export Overlap.

Definition at_previous c m :=
  src_core_term_at c (msg_index m) =? msg_log_term m.
Definition shares c m :=
  src_core_start c <= msg_index m <= c_last c /\ at_previous c m = true.
Definition over_capacity c m :=
  opt_capacity (c_opt c) <? batch_end m - src_core_start c.
Definition over_window c m k :=
  opt_window (c_opt c) <? batch_end m - Nat.min (c_durable c) (k-1).
Definition writing_conflict c m k :=
  src_core_writing c && ((k <=? c_last c) || existsb src_entry_membership (remaining m k)).
Definition suffix_config c k :=
  if k <=? c_last c then fst (prefix_config c (k-1)) else c_config c.
Definition suffix_valid c m k :=
  src_core_valid_extension c (suffix_config c k) (remaining m k)
    (src_core_term_at c (k-1)) (term c).
Definition writable c m k :=
  negb (malformed c m k || over_capacity c m || over_window c m k ||
        writing_conflict c m k) && suffix_valid c m k.
Definition plan_label c m k :=
  AppendPlan_Plan (src_core_start c) (c_last c) (msg_index m) (at_previous c m)
    (batch_end m) k (c_commit c) (writable c m k).
Definition encode_plan a k :=
  match a with
  | L_compacted => mk_append_plan plan_action_compacted k
  | L_duplicate => mk_append_plan plan_action_duplicate 0
  | L_extend => mk_append_plan plan_action_extend k
  | L_replace => mk_append_plan plan_action_replace k
  | _ => mk_append_plan plan_action_reject k
  end.

Record append_check c m k : Prop := {
  scanned_entries : shares c m -> overlap c m (msg_index m + 1) k;
  short_hint : c_last c < msg_index m -> k = c_last c + 1;
  prefix_hint : msg_index m < src_core_start c -> k = src_core_start c + 1;
  term_hint : src_core_start c <= msg_index m <= c_last c -> at_previous c m = false ->
    src_core_start c <= k <= msg_index m /\
    (src_core_start c + 1 < k -> src_core_term_at c (k-1) <> src_core_term_at c (msg_index m)) /\
    forall i, k <= i < msg_index m -> src_core_term_at c i = src_core_term_at c (msg_index m)
}.

Definition evaluate_suffix c m k t :=
  if batch_end m <? k then mk_append_plan plan_action_duplicate 0
  else if (k <=? c_commit c) || over_capacity c m || over_window c m k ||
          writing_conflict c m k then mk_append_plan plan_action_reject k
  else
    let g := if k <=? c_last c then
        let '(_,cfg) := src_core_config_at c (k-1) 0 in cfg
      else c_config c in
    if negb (src_core_valid_extension c g (remaining m k) t (term c))
    then mk_append_plan plan_action_reject k
    else mk_append_plan (if k <=? c_last c then plan_action_replace else plan_action_extend) k.

Definition evaluate c m (s : nat * nat + append_plan_t) :=
  match s with inl (k,t) => evaluate_suffix c m k t | inr q => q end.

Lemma suffix_context c m k :
  retained c -> cache_ok c -> shares c m -> overlap c m (msg_index m+1) k ->
  req_core_config_at c (k-1) 0 /\
  (if k <=? c_last c then let '(_,g) := src_core_config_at c (k-1) 0 in g
   else c_config c) = suffix_config c k.
Proof.
  intros R Cache [[A B] T] [[L U] _ _]. unfold common in U.
  destruct (ConfigurationAt c (k-1) 0 R Cache ltac:(lia)) as [Safe Config].
  split;[auto|]. now rewrite Config.
Qed.

Lemma shared_plan c m k : shares c m ->
  plan_label c m k =
    if batch_end m <? k then L_duplicate
    else if (k <=? c_commit c) || negb (writable c m k) then L_reject
    else if k <=? c_last c then L_replace else L_extend.
Proof.
  intros [[A B] T]. unfold plan_label,AppendPlan_Plan.
  now rewrite (proj2 (Nat.ltb_ge _ _) A), (proj2 (Nat.ltb_ge _ _) B), T.
Qed.

Lemma plan_choice c m k :
  retained c -> cache_ok c -> shares c m -> overlap c m (msg_index m+1) k ->
  evaluate c m (overlap_exit c m k) = encode_plan (plan_label c m k) k.
Proof.
  intros R Cache Shared Scan.
  pose proof (proj2 (suffix_context _ _ _ R Cache Shared Scan)) as C.
  rewrite shared_plan by auto. unfold overlap_exit,writable.
  destruct (malformed c m k) eqn:Bad.
  - unfold malformed, common in Bad. rewrite andb_true_iff, Nat.leb_le in Bad.
    rewrite (proj2 (Nat.ltb_ge (batch_end m) k) ltac:(lia)). cbn [orb negb andb].
    now rewrite orb_true_r.
  - unfold evaluate,evaluate_suffix. rewrite C. fold (suffix_valid c m k).
    destruct (batch_end m <? k);[reflexivity|].
    destruct (k <=? c_commit c), (over_capacity c m), (over_window c m k),
      (writing_conflict c m k), (suffix_valid c m k), (k <=? c_last c);reflexivity.
Qed.
Lemma length_safe c m : options_ok (c_opt c) -> envelope m (c_opt c) ->
  batch_end m <= max_serial /\ msg_index m + 1 <= max_serial.
Proof.
  intros Opt E. pose proof (rpc_index _ _ E). pose proof (rpc_size _ _ E).
  pose proof (batch_ok _ Opt). pose proof (window_ok _ Opt). pose proof (capacity_ok _ Opt).
  unfold batch_end. pose proof machine_bounds. lia.
Qed.

Theorem AppendPlanSource c m :
  options_ok (c_opt c) -> retained c -> cache_ok c -> envelope m (c_opt c) ->
  req_core_plan_append c m /\
  exists k, append_check c m k /\
    src_core_plan_append c m = encode_plan (plan_label c m k) k.
Proof.
  intros Opt R Cache E.
  pose proof (start_defined c) as Start. pose proof (top_range _ R) as Limit.
  pose proof (live_range _ R) as Live. pose proof machine_bounds.
  unfold req_core_plan_append,src_core_plan_append. cbn beta zeta.
  destruct (Nat.ltb_spec (msg_index m) (src_core_start c)) as [Below|Above].
  - split;[split;[auto|now split;[|lia]]|]. exists (src_core_start c + 1).
    split;[constructor;unfold shares;intros;intuition lia|].
    unfold plan_label,AppendPlan_Plan. now rewrite (proj2 (Nat.ltb_lt _ _) Below).
  - destruct (Nat.ltb_spec (c_last c) (msg_index m)) as [Beyond|Inside].
    + split;[split;[auto|lia]|]. exists (c_last c + 1).
      split;[constructor;unfold shares;intros;intuition lia|].
      unfold plan_label,AppendPlan_Plan.
      now rewrite (proj2 (Nat.ltb_ge _ _) Above),(proj2 (Nat.ltb_lt _ _) Beyond).
    + pose proof (term_defined c (msg_index m) R) as Prev.
      fold (at_previous c m). destruct (at_previous c m) eqn:T;cbn [negb].
      * destruct (OverlapSource c m R (conj Above Inside)) as [Def [k [Result Scan]]].
        assert (Shared : shares c m) by (exact (conj (conj Above Inside) T)).
        pose proof (proj1 (suffix_context _ _ _ R Cache Shared Scan)) as C.
        pose proof (overlap_range _ _ _ _ Scan) as [Low High].
        destruct (length_safe _ _ Opt E) as [Sum Increment].
        match goal with |- context [cycle _ ?f _] => change f with (seek_overlap c m) end.
        match goal with |- context [cycle_safe _ _ ?f _] => change f with (check_overlap c m) end.
        unfold scan_length, scan_start in Result. rewrite Result.
        split.
        -- split;[auto|]. split;[auto|]. split;[exact Sum|]. split;[auto|]. split;[exact Def|].
           unfold overlap_exit. destruct (malformed c m k);[exact I|]. cbn beta iota zeta.
           fold (batch_end m). destruct (Nat.ltb_spec (batch_end m) k) as [Done|More];[exact I|].
           unfold batch_end in More. split;[lia|]. split;[lia|]. split;[lia|].
           split;[intro;split;[auto|unfold batch_end;lia]|].
           split;[intro;unfold batch_end;lia|].
           split;[intro;split;[exact I|intros;apply Forall_forall;intros;exact I]|].
           destruct (orb _ _); [exact I|]. split;[intro;split;[lia|exact C]|apply extension_defined].
        -- exists k. split.
           ++ constructor;intros;auto;try lia;congruence.
           ++ change (evaluate c m (overlap_exit c m k) = encode_plan (plan_label c m k) k). now apply plan_choice.
      * set (t := src_core_term_at c (msg_index m)).
        destruct (conflict_hint c (msg_index m) t (S (msg_index m)) R Above ltac:(lia))
          as [Def [k [Found Info]]].
        match goal with |- context [cycle _ ?f _] => change f with (seek_hint c t) end.
        match goal with |- context [cycle_safe _ _ ?f _] => change f with (check_hint c t) end.
        rewrite Found. split.
        -- split;[auto|]. split;[auto|]. now split.
        -- exists k. split.
           ++ constructor;unfold shares;intros;auto;try lia;intuition congruence.
           ++ unfold plan_label,AppendPlan_Plan.
              now rewrite (proj2 (Nat.ltb_ge _ _) Above),(proj2 (Nat.ltb_ge _ _) Inside),T.
Qed.

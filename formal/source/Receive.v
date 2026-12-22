Require Export Learn.

Definition reject_append c m k t o :=
  if truth (msg_seq m) then send o
    (mk_message (opt_group (c_opt c)) (opt_self (c_opt c)) (msg_from m) rpc_reject (term c)
      (msg_seq m) k t 0 [] None) else o.

Definition receive_write b m k op o :=
  let d := extend_from b m k in
  let '(z,q) := src_core_issue d op k (length (remaining m k)) o in learn_result z m q.
Definition receive_checks b m k op o :=
  1 <= k /\ msg_index m <= k-1 /\ k-1-msg_index m <= length (msg_batch m) /\
  fold_safe src_core_append_entry req_core_append_entry (remaining m k) b /\
  let d := extend_from b m k in
  req_core_issue d op k (length (remaining m k)) o /\
  let '(z,q) := src_core_issue d op k (length (remaining m k)) o in learn_check z m q.

Definition planned c m o p :=
  let k := plan_first p in
  match plan_next p with
  | 0 | 1 => (c,reject_append c m k
        (if plan_next p =? plan_action_compacted then src_core_term_at c (src_core_start c) else 0) o)
  | 3 => receive_write c m k operation_append o
  | 4 => receive_write (trim_to c k) m k operation_replace o
  | _ => learn_result c m o
  end.

Definition planned_safe c m o p :=
  let k := plan_first p in
  match plan_next p with
  | 0 | 1 => if truth (msg_seq m) then req_core_packet c (msg_from m) rpc_reject /\
       ((plan_next p =? plan_action_compacted) = true ->
        req_core_start c /\ req_core_term_at c (src_core_start c))
    else True
  | 3 => receive_checks c m k operation_append o
  | 4 => 1 <= k /\ req_core_refresh (trimmed c k) /\
      receive_checks (trim_to c k) m k operation_replace o
  | _ => learn_check c m o
  end.

Lemma plan_dispatch c m o :
  src_core_receive_append c m o = planned c m o (src_core_plan_append c m) /\
  (req_core_receive_append c m o <->
    req_core_plan_append c m /\ planned_safe c m o (src_core_plan_append c m)).
Proof.
  unfold req_core_receive_append,src_core_receive_append,planned,planned_safe.
  cbn beta zeta. destruct (plan_next (src_core_plan_append c m)) as [|[|[|[|[|x]]]]].
  1,2: unfold reject_append; destruct (truth (msg_seq m));split;reflexivity.
  all: split;reflexivity.
Qed.

Lemma receive_new c m k b op o :
  append_allowed c m k -> append_base c k b -> batch_end m < log_limit ->
  envelope m (c_opt c) -> fresh_io o ->
  (op = operation_append \/ op = operation_replace) ->
  c_durable b < k ->
  let d := follower_write b m k op in
  let z := after_learn d m in
  receive_checks b m k op o /\
  receive_write b m k op o = (z, request_io c m k op o) /\
  matches_request c m z /\ c_last z = batch_end m /\ c_durable z = c_durable b /\
  c_learned z = Nat.max (c_learned b) (Nat.min (msg_commit m) (batch_end m)) /\
  c_serial z = S (c_serial c) /\ c_barrier z = c_barrier d.
Proof.
  intros Allow Base Top E F Op Dur d z.
  destruct (pending_defined _ _ _ _ _ _ Allow Base Top E F Op) as [Def [Check Effect]].
  destruct (FollowerWriteSource _ _ _ _ op Allow Base Top) as [Match [Durable [Prev [Last Next]]]].
  destruct (Learned _ _ _ Match) as [New [Tail [Stay [Hint [Ticket Gate]]]]].
  destruct (learn_end d m (request_io c m k op o) (matched_log _ _ _ Match)
     (matched_finish _ _ _ Match)) as [Safe Ack].
  fold d in Effect,Match,Durable,Prev,Last,Next,Tail,Stay,Hint,Ticket,Gate.
  fold z in New,Tail,Stay,Hint,Ticket,Gate,Ack.
  pose proof (write_position _ _ _ Allow) as Bounds.
  pose proof (overlap_range _ _ _ _ (write_overlap _ _ _ Allow)) as Low.
  unfold receive_checks,receive_write. rewrite Effect.
  split.
  - unfold batch_end in Bounds. split;[lia|]. split;[lia|]. split;[lia|].
    split;[exact Def|]. now split.
  - rewrite Ack. unfold ack_effect.
    rewrite (proj2 (Nat.leb_gt (batch_end m) (c_durable d)) ltac:(lia)).
    split;[reflexivity|]. rewrite Tail,Stay,Hint,Ticket,Durable,Prev,Last,Next.
    split;[exact New|]. repeat split;auto.
Qed.
Definition reject_term c a :=
  if label_beq a L_compacted then src_core_term_at c (src_core_start c) else 0.
Definition cut_learned c a k :=
  if label_beq a L_replace then Nat.min (c_learned c) (k-1) else c_learned c.
Definition operation_for a := if label_beq a L_replace then operation_replace else operation_append.
Definition prior c a k := if label_beq a L_replace then trim_to c k else c.

Definition received c m o k a d q :=
  if AppendPlan_Accepted a then
    matches_request c m d /\
    c_last d = AppendPlan_Size a (c_last c) (batch_end m) /\
    c_durable d = AppendPlan_Cut a k (c_durable c) /\
    c_learned d = Nat.max (cut_learned c a k) (Nat.min (msg_commit m) (batch_end m)) /\
    if label_beq a L_duplicate
    then d = after_learn c m /\ q = ack_effect c m o
    else d = after_learn (follower_write (prior c a k) m k (operation_for a)) m /\
         q = request_io c m k (operation_for a) o
  else d = c /\ q = reject_append c m k (reject_term c a) o.

Lemma planned_result c m o k a :
  retained c -> cache_ok c -> open_gate c -> fresh_io o ->
  envelope m (c_opt c) -> c_durable c <= c_last c -> batch_end m < log_limit ->
  choice c m k a ->
  planned_safe c m o (encode_plan a k) /\
  let '(d,q) := planned c m o (encode_plan a k) in received c m o k a d q.
Proof.
  intros R Cache Open F E Dur Top Decision.
  destruct Decision as [Old| |Shared Scan End|Allow First|Allow First].
  1,2: split;[cbn [planned_safe encode_plan plan_next plan_action_compacted plan_action_reject];
    destruct (truth _);[split;[exact I|intro;split;[apply start_defined|apply term_defined;auto]]|exact I]
    |split;reflexivity].
  - pose proof (ShortDuplicate _ _ _ R Cache Shared Scan End) as Match.
    destruct (learn_end c m o R (matched_finish _ _ _ Match)) as [Def Out].
    destruct (Learned _ _ _ Match) as [New [Last [Stable [Hint _]]]].
    split;[exact Def|]. change (let '(d,q) := learn_result c m o in received c m o k L_duplicate d q).
    rewrite Out. split;[exact New|]. split;[exact Last|]. split;[exact Stable|].
    split;[exact Hint|split;reflexivity].
  - assert (B : append_base c k c) by (constructor;auto;lia).
    destruct (receive_new _ _ _ _ operation_append _ Allow B Top E F
      (or_introl eq_refl) ltac:(lia)) as [Def [Out [New [Last [Stable [Hint _]]]]]].
    split;[exact Def|].
    change (let '(d,q) := receive_write c m k operation_append o in received c m o k L_extend d q).
    rewrite Out. split;[exact New|]. split;[exact Last|]. split;[exact Stable|].
    split;[exact Hint|split;reflexivity].
  - pose proof (proj1 (write_shared _ _ _ Allow)). pose proof (overlap_range _ _ _ _ (write_overlap _ _ _ Allow)).
    destruct (trim_base c k R Open ltac:(lia)) as [Refresh [B [D Prev]]].
    destruct (receive_new _ _ _ _ operation_replace _ Allow B Top E F
      (or_intror eq_refl) ltac:(lia)) as [Def [Out [New [Last [Stable [Hint _]]]]]].
    split;[split;[change (1 <= k);lia|split;[exact Refresh|exact Def]]|].
    change (let '(d,q) := receive_write (trim_to c k) m k operation_replace o in
      received c m o k L_replace d q).
    rewrite Out. split;[exact New|]. split;[exact Last|]. split;[exact (eq_trans Stable D)|].
    rewrite Prev in Hint. split;[exact Hint|split;reflexivity].
Qed.

Theorem ReceiveAppendSource c m o :
  options_ok (c_opt c) -> retained c -> cache_ok c -> open_gate c -> fresh_io o ->
  envelope m (c_opt c) -> c_durable c <= c_last c ->
  batch_end m < log_limit ->
  req_core_receive_append c m o /\
  let '(d,q) := src_core_receive_append c m o in
  exists k, append_check c m k /\ received c m o k (plan_label c m k) d q.
Proof.
  intros Opt R Cache Open F E Dur Top.
  destruct (AppendPlanSource _ _ Opt R Cache E) as [Def [k [Info Action]]].
  destruct (plan_dispatch c m o) as [Result Checked].
  destruct (planned_result _ _ _ _ _ R Cache Open F E Dur Top (AppendChoice _ _ _ Info))
    as [Checks Post].
  split;[apply Checked;rewrite Action;now split|].
  rewrite Result,Action. destruct (planned c m o (encode_plan (plan_label c m k) k)) as [d q].
  exists k. now split.
Qed.

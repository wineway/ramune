Require Export Lookup.

Definition advance_match w a j k :=
  let x := update_peer w a (set_peer_match (peer w a) (Nat.max (matched w a) k)) in
  let y := update_peer x a (set_peer_head (peer x a)
      ((peer_head (peer x a) + j + 1) mod rep_depth x)) in
  update_peer y a (set_peer_count (peer y a) (inflight_count y a - (j+1))).

Definition cancel_after w a j first :=
  let x := update_peer w a (set_peer_next (peer w a) first) in
  update_peer x a (set_peer_count (peer x a) j).
Definition cancel_all w a :=
  let x := update_peer w a (set_peer_count (peer w a) 0) in
  update_peer x a (set_peer_head (peer x a) (inflight_count x a)).
Definition reposition w a k :=
  let x := cancel_all w a in update_peer x a (set_peer_next (peer x a) k).
Definition correlated_tip m first last lookup :=
  truth (msg_log_term m) && (first <? msg_index m) &&
  (msg_index m <=? last + 1) && (lookup (msg_index m-1) =? msg_log_term m).
Definition hint_position w a m first :=
  Nat.max (matched w a + 1) (clamp (msg_index m) 1 first).

Definition response_at w m last lookup j :=
  let a := msg_from m in
  let f := packet_at w a j in
  if msg_type m =? rpc_ack then
    if negb (msg_index m =? flight_through f) || (last <? msg_index m)
    then (w,false) else (advance_match w a j (msg_index m),true)
  else if truth j then (cancel_after w a j (flight_first f),false)
  else if correlated_tip m (flight_first f) last lookup then (reposition w a (msg_index m),true)
  else
    let z := reposition w a (hint_position (cancel_all w a) a m (flight_first f)) in
    (z,cursor z a <? flight_first f).

Definition response_body w m last lookup j : flow nat (replication_window_t * bool) :=
  let a := msg_from m in
  let f := packet_at w a j in
  if j <? inflight_count w a then
  if negb (msg_seq m =? flight_seq f) then again (S j) else
  if msg_type m =? rpc_ack then
    if negb (msg_index m =? flight_through f) || (last <? msg_index m)
    then answer (w,false) else answer (advance_match w a j (msg_index m),true)
  else if truth j then answer (cancel_after w a j (flight_first f),false)
  else if correlated_tip m (flight_first f) last lookup then answer (reposition w a (msg_index m),true)
  else
    let z := reposition w a (hint_position (cancel_all w a) a m (flight_first f)) in
    answer (z,cursor z a <? flight_first f)
  else leave j.

Lemma body_same w m n t j :
  response_body w m n t j = find_flight w m (response_at w m n t) j.
Proof.
  unfold response_body, find_flight,response_at. cbn beta zeta.
  destruct (j <? _);[|reflexivity]. destruct (negb _);[reflexivity|].
  destruct (msg_type m =? rpc_ack);[destruct (orb _ _);reflexivity|].
  destruct (truth j);[reflexivity|]. destruct (correlated_tip _ _ _ _);reflexivity.
Qed.

Lemma cycle_same {A B} n (l r : A -> flow A B) s :
  (forall i, l i = r i) -> cycle n l s = cycle n r s.
Proof.
  intros E. revert s. induction n;intros;[reflexivity|].
  cbn [cycle]. rewrite E. destruct (r s);auto.
Qed.
Lemma checks_same {A B} n (l r : A -> flow A B) check s :
  (forall i, l i = r i) -> cycle_safe n r check s -> cycle_safe n l check s.
Proof.
  intros E. revert s. induction n;intros s Safe; [exact Safe|].
  cbn [cycle_safe] in *. rewrite E. destruct (r s);intuition.
Qed.

Definition active_bounds w a last :=
  matched w a <= last /\
  forall j, j < inflight_count w a -> 1 <= flight_first (packet_at w a j).

Lemma respond_safe w m last lookup :
  rep_ok w -> node (msg_from m) -> last < log_limit ->
  active_bounds w (msg_from m) last ->
  req_replication_window_respond w m (mk_log_index last) lookup.
Proof.
  intros W Node Last [Bound Active].
  pose proof (depth_range _ W) as [D Max].
  destruct (live_peer _ W _ Node) as [Head [Count Next]].
  destruct (peer_defined _ _ W Node) as [Nonzero Valid].
  pose proof machine_bounds.
  unfold req_replication_window_respond. cbn beta zeta.
  match goal with |- context [cycle _ ?f _] =>
    change f with (response_body w m last lookup) end.
  split;[auto|]. split;[auto|]. split;[auto|]. split.
  2: match goal with |- context [cycle ?fuel ?f 0] => destruct (cycle fuel f 0);exact I end.
  fold (peer w (msg_from m)) (inflight_count w (msg_from m)).
  eapply checks_same;[apply body_same|].
  apply search_defined;[|lia|lia].
  intros j J. cbn beta zeta. fold (peer w (msg_from m)) (inflight_count w (msg_from m)).
  split;[exact Valid|]. destruct (Nat.ltb_spec j (inflight_count w (msg_from m))) as [Inside|];[|exact I].
  specialize (Active j Inside). split;[exact Valid|]. split;[lia|].
  split;[apply inflight_defined;auto|].
  change (src_replication_window_inflight _ _ _) with (packet_at w (msg_from m) j).
  destruct (negb _);[lia|].
  destruct (msg_type m =? rpc_ack).
  - destruct (orb _ _);[exact I|].
    cbn [set_rep_peers rep_peers rep_depth put extent cell].
    rewrite !Nat.eqb_refl. cbn [peer_count peer_head set_peer_head set_peer_match].
    unfold inflight_count in Count,Inside. repeat split;lia.
  - destruct (truth j);[repeat split;exact Valid|].
    cbn [set_rep_peers rep_peers rep_depth put extent cell idx_value].
    rewrite !Nat.eqb_refl. cbn [peer_count peer_match set_peer_count set_peer_head].
    do 6 (split;[exact Valid|]). split;[intro;lia|].
    split;[rewrite !andb_true_iff,Nat.ltb_lt;intros;lia|].
    destruct (andb _ _);[repeat split;exact Valid|].
    split;[exact Active|]. split;[exact Valid|].
    unfold matched in Bound. split;[lia|]. repeat split;exact Valid.
Qed.
Definition response w m n t := src_replication_window_respond w m (mk_log_index n) t.
Lemma response_search w m n t :
  (unmatched w m 0 /\ response w m n t = (w,false)) \/
  exists j, first_match w m 0 j /\ response w m n t = response_at w m n t j.
Proof.
  unfold response,src_replication_window_respond. cbn beta zeta.
  match goal with |- context [cycle _ ?f _] => change f with (response_body w m n t) end.
  fold (peer w (msg_from m)) (inflight_count w (msg_from m)).
  rewrite (cycle_same _ _ _ _ (body_same w m n t)).
  destruct (search_result w m (response_at w m n t) (S (inflight_count w (msg_from m))) 0
    ltac:(lia) ltac:(lia)) as [[E Absent]|[j [Found E]]].
  - left;rewrite E. now split.
  - right;exists j. rewrite E. now split.
Qed.

Theorem LateAck w m n t : unmatched w m 0 -> response w m n t = (w,false).
Proof.
  intro Gone. destruct (response_search w m n t) as [[_ E]|[j [[Inside [Tag _]] _]]];auto.
  exfalso. now apply (Gone j Inside).
Qed.

Theorem ExactEndpoint w m n t : msg_type m = rpc_ack ->
  (forall j, j < inflight_count w (msg_from m) -> live_tag w m j ->
      msg_index m <> flight_through (packet_at w (msg_from m) j) \/ n < msg_index m) ->
  response w m n t = (w,false).
Proof.
  intros Ack Bad. destruct (response_search w m n t) as [[_ E]|[j [[Inside [Tag _]] E]]];auto.
  specialize (Bad _ (proj2 Inside) Tag). rewrite E. unfold response_at.
  rewrite Ack,Nat.eqb_refl. cbn beta zeta iota.
  match goal with |- (if ?b then _ else _) = _ => assert (Test : b = true) end.
  { now rewrite orb_true_iff,negb_true_iff,Nat.eqb_neq,Nat.ltb_lt. }
  now rewrite Test.
Qed.

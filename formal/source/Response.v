Require Export Pipeline.
Require Import Cpp.

Definition ignore_reply c m :=
  negb (truth (msg_seq m)) || negb (nonzero (N.land (targets c) (cpp_bit (msg_from m)))).
Definition response_step c m :=
  response (c_replication c) m (c_last c) (src_core_term_at c).
Definition after_reply c m :=
  if ignore_reply c m then (c_replication c,false) else response_step c m.
Definition requested m (more : bool) := if more then [msg_from m] else [].

Lemma response_action c m o :
  retained c -> rep_ok (c_replication c) -> pipeline c -> node (msg_from m) ->
  msg_term m = term c ->
  req_core_response c m o /\
  let '(w,more) := after_reply c m in
  let b := set_c_replication c w in
  window_transition (c_replication c) w (msg_from m) (c_last c) /\
  receipt_step (c_replication c) w m (term c) /\
  src_core_response c m o = if more then send_one b (msg_from m) o else (b,o).
Proof.
  intros R W Order A T.
  unfold req_core_response,src_core_response,after_reply. fold (targets c) (ignore_reply c m).
  destruct (ignore_reply c m).
  - split;[exact I|]. split;[exact (stay_valid _ _ _ W (Order _ A))|]. split;[now left|reflexivity].
  - destruct (RespondSource _ _ _ (src_core_term_at c) _ W A (Order _ A) (top_range _ R) T)
      as [Def Post].
    change (src_replication_window_respond _ _ _ _) with (response_step c m).
    change (response _ _ _ _) with (response_step c m) in Post.
    destruct (response_step c m) as [w more] eqn:Act.
    destruct Post as [Change Reply].
    set (b := set_c_replication c w).
    assert (Log : retained b) by (now apply (same_storage c)).
    destruct (ReplicateSource b (msg_from m) o Log (move_valid _ _ _ _ Change) A)
      as [Ready Issue].
    split.
    + split;[intros;apply term_defined;auto|]. split;[exact Def|]. destruct more;auto.
    + split;[exact Change|]. split;[exact Reply|]. destruct more;[|reflexivity].
      rewrite Issue. now destruct (send_one b (msg_from m) o).
Qed.

Lemma single_sent c i o (more : bool) :
  retained c -> rep_ok (c_replication c) -> node i ->
  let ns := if more then [i] else [] in
  let '(d,q) := if more then send_one c i o else (c,o) in
  transmitted c o (packets c (c_serial c) ns) d q.
Proof.
  intros R W A ns.
  assert (Unique : NoDup ns) by (unfold ns;destruct more;repeat constructor;auto).
  assert (Nodes : forall j, In j ns -> node j)
    by (unfold ns;destruct more;cbn;intros j J;intuition congruence).
  pose proof (proj2 (send_fold _ _ o Unique Nodes R W)) as Sent.
  unfold ns in *. destruct more;[|exact Sent].
  cbn [fold_left fan_step] in Sent. rewrite (proj2 (ReplicateSource c i o R W A)) in Sent.
  destruct (send_one c i o);exact Sent.
Qed.

Theorem ResponseSource c m o :
  retained c -> rep_ok (c_replication c) -> pipeline c -> node (msg_from m) ->
  msg_term m = term c ->
  req_core_response c m o /\
  let '(w,more) := after_reply c m in
  let b := set_c_replication c w in
  let ms := packets b (c_serial b) (requested m more) in
  let '(d,q) := src_core_response c m o in
  window_transition (c_replication c) w (msg_from m) (c_last c) /\
  receipt_step (c_replication c) w m (term c) /\
  transmitted b o ms d q /\ pipeline d.
Proof.
  intros R W Order A T.
  destruct (response_action _ _ o R W Order A T) as [Def Post].
  split;[exact Def|].
  destruct (after_reply c m) as [w more].
  destruct Post as [Change [Reply Action]].
  set (b := set_c_replication c w) in *.
  assert (Log : retained b) by (now apply (same_storage c)).
  pose proof (move_valid _ _ _ _ Change) as Window.
  pose proof (single_sent b (msg_from m) o more Log Window A) as Sent.
  unfold requested. rewrite Action.
  destruct (if more then send_one b (msg_from m) o else (b,o)) as [d q].
  split;[exact Change|]. split;[exact Reply|]. split;[exact Sent|].
  exact (IssueOrder _ _ _ _ _ Log Window (transition_order _ _ _ _ Change Order) Sent).
Qed.

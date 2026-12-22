Require Export Advance.
Require Import Cpp Spec Threshold Contracts.
Local Opaque ids cpp_bit cpp_quorum candidate.

(* A joint decision may issue its successor before the same step returns.
   The gate closes on the new entry, without committing it or applying a span. *)
Record final_ready choose c o : Prop := {
  final_leader : c_state c = phase_leader;
  final_open : open_gate c;
  final_safe : leader_state c;
  final_once : c_resend c = false;
  final_free : fresh_io o;
  final_goal : chg_target (c_change c) = 0%N;
  final_joint : cfg_next (c_config c) <> 0%N;
  final_member : member c = true;
  final_cross : c_commit c < c_config_index c <= candidate choose c;
  final_decide : decides choose c = true;
  final_space : change_blocked c = false
}.

Lemma after_joint c o :
  leader_state c -> fresh_io o -> chg_target (c_change c) = 0%N ->
  cfg_next (c_config c) <> 0%N -> c_config_index c <= c_commit c ->
  src_core_ready c = true -> change_blocked c = false ->
  after_change c o = (changing_to c false,set_out_io o (config_write c false)).
Proof.
  intros L Free Goal Joint K Ready Room.
  pose proof (proj2 (nonzero_spec _) Joint) as Live.
  assert (Stage : change_stage c = 4).
  { rewrite <- (proj1 (proj2 (MembershipSource _ (primary_quorum _ L) (primary_goal _ L)))).
    unfold src_core_membership. rewrite Goal,Live,(proj2 (Nat.ltb_ge _ _) K). reflexivity. }
  unfold after_change,maybe_publish,change_enabled,change_result,change_decision,try_publish.
  unfold fresh_io in Free. rewrite Free,Live,Ready,Stage. cbn [negb andb truth]. rewrite Room. reflexivity.
Qed.

Theorem JointDecisionSource choose c o :
  nth_element choose -> final_ready choose c o ->
  let k := candidate choose c in let a := set_c_commit c k in
  req_core_advance choose c o /\ direct c k /\
  src_core_advance choose c o =
    (changing_to a false,set_out_io o (config_write a false)).
Proof.
  intros Law [Leader Open L Once Free Goal Joint Member Cross Decide Space] k a.
  pose proof (proj1 (AdvanceSource choose _ o Law (is_leading _ Open Leader L))) as Def.
  destruct (AdvanceLeaderSource choose c o Law L) as [_ [Result _]].
  pose proof (DecisionSource choose c Law L) as Post.
  unfold leader_result,commit_motion,at_commit in Post,Result. rewrite Decide in Post,Result.
  fold k a in Post,Result. cbn beta iota zeta in Post,Result. destruct Post as [_ [_ [Primary [_ [Dec _]]]]].
  specialize (Dec eq_refl). change (direct c k) in Dec.
  assert (Ready : src_core_ready a = true).
  { apply (proj2 (ReadySource _ (primary_log _ Primary))). split.
    - change (0 < k). unfold k. lia.
    - exact (decision_current _ _ Dec). }
  assert (Keep : removed a true = false) by
    (unfold removed;change (member a) with (member c);rewrite Member;reflexivity).
  assert (No : c_resend a = false) by exact Once.
  unfold resend in Result. rewrite Keep,No,(no_resend a No) in Result.
  rewrite (after_joint _ _ Primary Free Goal Joint (proj2 Cross) Ready Space) in Result.
  split;[exact Def|]. split;[exact Dec|].
  unfold src_core_advance,src_write_barrier_state. unfold open_gate in Open.
  rewrite Open,Leader,Result. cbn beta iota zeta delta [phase_leader gate_phase_open].
  unfold src_core_schedule_application. change (src_write_barrier_blocked _) with true.
  rewrite orb_true_r. reflexivity.
Qed.
Lemma same_term_message c m : msg_term m = term c ->
  enter c m = c /\ route c m = Dispatch_Cell (c_state c) (msg_type m).
Proof.
  intro T. unfold enter,higher,effective_term,route,Dispatch_Route,Dispatch_Column,
    Dispatch_Effective. rewrite T. destruct (Dispatch_Advisory _);rewrite Nat.ltb_irrefl;auto.
Qed.

Theorem OneAckFinal choose c m o d q :
  nth_element choose -> leader_state c -> c_state c = phase_leader ->
  open_gate c -> envelope m (c_opt c) ->
  msg_term m = term c -> msg_type m = rpc_ack ->
  src_core_response c m empty_effects = (d,q) -> final_ready choose d q ->
  let k := candidate choose d in let a := set_c_commit d k in
  step_ok choose c (OnMessage m) o /\ direct d k /\
  step choose c (OnMessage m) o =
    (changing_to a false,set_out_io q (config_write a false),status_ok) /\
  c_commit (changing_to a false) = k /\ c_config_index (changing_to a false) = S (c_last d).
Proof.
  intros Law L Leader Open Env T Ack Resp Final k a.
  destruct (JointDecisionSource choose d q Law Final) as [Def [Cert Effect]].
  destruct (DispatchSource c m empty_effects ltac:(rewrite Leader;unfold phase_leader;lia) Open Env)
    as [Check Dispatch].
  destruct (same_term_message _ _ T) as [Same Action].
  rewrite Same,Action,Leader,Ack in Check,Dispatch.
  pose proof (proj1 (ResponseSource c m empty_effects (primary_log _ L) (primary_window _ L)
    (primary_order _ L) (rpc_sender _ _ Env) T)) as Safe.
  change (src_core_handle_message c m empty_effects = status_pair (src_core_response c m empty_effects))
    in Dispatch. rewrite Resp in Dispatch.
  assert (Live : stopped c = false) by (unfold stopped;rewrite Leader;reflexivity).
  assert (Pass : excluded c (OnMessage m) = false)
    by (unfold excluded,src_write_barrier_blocked;unfold open_gate in Open;rewrite Open;reflexivity).
  destruct (RunStep choose _ _ o d q status_ok Live Pass (proj2 Check Safe) Dispatch
    (fun _ => Def)) as [Ok Result].
  split;[exact Ok|]. split;[exact Cert|]. split;[|now split].
  rewrite Result. unfold finish,stopped. rewrite (final_leader _ _ _ Final),Effect. reflexivity.
Qed.

Definition supporter c trace replies k i :=
  (i = opt_self (c_opt c) /\ k <= c_durable c) \/
  (i <> opt_self (c_opt c) /\
    exists f r m, In r trace /\ request c i f r /\
      In m replies /\ msg_term m = term c /\ matching_reply i f m /\
      k <= msg_index m /\ 0 < msg_seq m).

Theorem DecisionReceipts c trace replies k :
  receipt_log c trace replies -> direct c k ->
  Quorum (family (c_config c)) (acknowledgers c k) = true /\
  forall i, In i (acknowledgers c k) -> supporter c trace replies k i.
Proof.
  intros Log Cert. split;[exact (decision_quorum _ _ Cert)|].
  intros i I. destruct (ack_node _ _ _ I) as [Node Bound].
  unfold frontier_at in Bound. destruct (Nat.eqb_spec i (opt_self (c_opt c))) as [E|E].
  - now left.
  - right. split;[exact E|]. pose proof (decision_advances _ _ Cert).
    destruct (Log _ Node) as [Zero|[f [r [m [Prior [Req [Mem [Term [Match [Index Seq]]]]]]]]]];
      [lia|]. exists f,r,m. rewrite Index in Bound. auto 7.
Qed.

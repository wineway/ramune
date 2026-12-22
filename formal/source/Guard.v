Require Export Contact.

Definition permitted_cell s k a :=
  match a with
  | L_offerVote => k = rpc_vote /\ (s = phase_follower \/ s = phase_pre_candidate)
  | L_recordVote => k = rpc_voted /\ s = phase_candidate
  | L_offerPreVote => k = rpc_pre_vote
  | L_recordPreVote => k = rpc_pre_voted /\ s = phase_pre_candidate
  | L_replicate => (k = rpc_ack \/ k = rpc_reject) /\ s = phase_leader
  | L_follow => (k = rpc_probe \/ k = rpc_append \/ k = rpc_install) /\ s <> phase_leader
  | L_confirm => k = rpc_confirmed /\ s = phase_leader
  | L_ignore | L_busy | L_invalid | L_reject => True
  | _ => False
  end.

Lemma cell_guard s k : s < 4 -> k < 10 -> permitted_cell s k (Dispatch_Cell s k).
Proof.
  destruct s as [|[|[|[|s]]]], k as [|[|[|[|[|[|[|[|[|[|k]]]]]]]]]];
    intros;try lia;vm_compute;intuition discriminate.
Qed.

Definition route_guard c m a :=
  let d := enter c m in
  permitted_cell (c_state d) (msg_type m) a /\
  match a with
  | L_recordVote | L_replicate | L_confirm => d = c /\ msg_term m = term c
  | L_offerVote | L_follow => msg_term m = term d
  | L_recordPreVote | L_offerPreVote => d = c
  | _ => True
  end.

Lemma non_advisory c m : Dispatch_Advisory (msg_type m) = false ->
  (effective_term c m <? term c) = false ->
  msg_term m = term (enter c m) /\ (c_state (enter c m) <> phase_follower -> enter c m = c).
Proof.
  intros Kind Current. assert (Eq : effective_term c m = msg_term m)
    by (unfold effective_term,Dispatch_Effective;now rewrite Kind).
  rewrite Eq,Nat.ltb_ge in Current. unfold enter,higher. rewrite Eq.
  destruct (Nat.ltb_spec (term c) (msg_term m));[split;[reflexivity|intro;contradiction]|split;[lia|auto]].
Qed.

Theorem RouteGuard c m : c_state c < 4 -> envelope m (c_opt c) -> route_guard c m (route c m).
Proof.
  intros Role Env.
  destruct (Nat.ltb (effective_term c m) (term c)) eqn:Current.
  - unfold route,Dispatch_Route. fold (effective_term c m). rewrite Current.
    destruct (Dispatch_Request _);split;exact I.
  - assert (State : c_state (enter c m) < 4).
    { unfold enter. destruct (higher c m);[change (0 < 4);lia|exact Role]. }
    rewrite (route_current _ _ Current).
    pose proof (cell_guard _ _ State (rpc_tag _ _ Env)) as Kind.
    unfold route_guard. cbn zeta. split;[exact Kind|].
    pose proof (fun H => non_advisory c m H Current) as Non.
    assert (Advisory : Dispatch_Advisory (msg_type m) = true -> enter c m = c).
    { intro A. unfold enter,higher,effective_term,Dispatch_Effective. now rewrite A,Nat.ltb_irrefl. }
    destruct (Dispatch_Cell _ _);try exact I;try contradiction.
    all: cbn [permitted_cell] in Kind.
    all: try solve [apply Advisory;rewrite Kind;reflexivity|
      apply Advisory;destruct Kind as [-> _];reflexivity].
    all: assert (E : Dispatch_Advisory (msg_type m) = false)
      by (first [destruct Kind as [-> _];reflexivity|destruct Kind as [[-> | ->] _];reflexivity|
          destruct Kind as [[-> | [-> | ->]] _];reflexivity]).
    all: destruct (Non E) as [T Same];try exact T.
    all: assert (Ident : enter c m = c)
      by (apply Same;rewrite (proj2 Kind);discriminate);now rewrite Ident in *.
Qed.

Definition routing_state c := operable c /\ stopped c = false /\ blank_reply c.

Lemma incoming_state c m :
  startable c (OnMessage m) -> envelope m (c_opt c) ->
  routing_state (enter c m) /\ envelope m (c_opt (enter c m)).
Proof.
  intros Start Env. pose proof (may_start _ _ Start eq_refl) as Gate.
  destruct Start as [S [Live _]]. pose proof (state_empty _ S Gate) as Blank.
  unfold enter. destruct (higher c m) eqn:High.
  2: { unfold routing_state,blank_reply;auto 7. }
  set (d := promoted_term c (effective_term c m)).
  assert (New : effective_term c m < log_limit).
  { unfold effective_term,Dispatch_Effective. destruct (Dispatch_Advisory _);
    [exact (state_term _ S)|exact (proj2 (rpc_term _ _ Env))]. }
  split;[|exact Env]. split.
  - pose proof (state_cursors _ S) as K.
    constructor;[exact (state_options _ S)|apply (same_storage c);try reflexivity;exact (state_log _ S)|
      keep_cursors K|exact (state_cache _ S)|exact (state_index _ S)|exact (state_durable _ S)|
      exact (state_quorum _ S)|exact (state_window _ S)|reflexivity|reflexivity|reflexivity|
      intro;contradiction|discriminate|discriminate|exact New|change (0 <= 4);lia|
      right;left;reflexivity|unfold open_gate;discriminate|unfold closed_gate;discriminate|].
    destruct (state_completion _ S) as [R D H Span].
    constructor;[now apply (same_storage c)|exact D|exact H|exact Span].
  - split;[reflexivity|]. split;[right;reflexivity|exact Blank].
Qed.

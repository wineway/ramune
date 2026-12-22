Require Export Mail.
Require Import Masks Cpp.
Local Opaque ids cpp_bit take_ids.

Definition confirmation_action c m d :=
  let r := c_read c in let z := c_read d in
  d = set_c_read c z /\ word (pending_replies z) /\
  pending_round z = pending_round r /\ pending_barrier z = pending_barrier r /\
  (counts c m = false -> z = r) /\
  forall i, In i (ids (pending_replies z)) <->
    In i (ids (pending_replies r)) \/ (counts c m = true /\ i = msg_from m).

Definition routed a c m d q s :=
  let o := empty_effects in
  match a with
  | L_ignore => (d,q,s) = (c,o,status_ok)
  | L_invalid => (d,q,s) = (c,o,status_invalid)
  | L_busy => (d,q,s) = (c,o,status_busy)
  | L_reject => (d,q,s) = (c,send o (src_core_packet c (msg_from m) rpc_reject),status_ok)
  | L_offerPreVote => pre_granted c m o d q s
  | L_recordPreVote => pre_counted c m d q s
  | L_offerVote => ballot_action c m o d q /\ s = status_ok
  | L_recordVote => counted c (msg_from m) o d q /\ s = status_ok
  | L_follow => followed c m o d q s
  | L_replicate => response_action_post c m o d q /\ s = status_ok
  | L_confirm => confirmation_action c m d /\ q = o /\ s = status_ok
  | _ => False
  end.

Lemma route_safe c m a :
  startable c (OnMessage m) -> envelope m (c_opt c) -> route c m = a ->
  execute_ok a (enter c m) m empty_effects /\
  let '(d,q,s) := execute a (enter c m) m empty_effects in
  routed a (enter c m) m d q s /\ proceed d.
Proof.
  intros Start Env Action. pose proof (may_start _ _ Start eq_refl) as Open.
  destruct (incoming_state _ _ Start Env) as [Ready Accepted].
  pose proof (rpc_sender _ _ Env) as I.
  destruct Start as [Orig [Live [_ Length]]].
  pose proof (RouteGuard c m (state_active _ Orig Live) Env) as Guard.
  rewrite Action in Guard. destruct Guard as [Kind Term].
  pose proof Ready as [S [OK [Gate Blank]]].
  pose proof (drive_unchanged _ S) as Stay.
  destruct a;try contradiction.
  1-4: split;[exact Logic.I|now split].
  - destruct (grant_ready _ _ empty_effects Ready I (proj2 Kind)) as [Def Post].
    split;[exact Def|]. cbn [execute status_pair routed].
    destruct (src_core_consider_vote _ _ _) as [d q]. split;[split;[exact (proj1 Post)|reflexivity]|exact (proj2 Post)].
  - destruct Term as [Same T]. rewrite Same in Kind |- *.
    pose proof (election_room c c Orig (proj2 Kind) (or_introl eq_refl) Open) as Room.
    destruct (CountAndRun _ (msg_from m) empty_effects Room eq_refl) as [Def Post].
    split;[exact Def|]. cbn [execute status_pair routed].
    destruct (src_core_count_vote _ _ _) as [d q]. split;[split;[exact (proj1 Post)|reflexivity]|exact (proj2 Post)].
  - assert (F : follow_bounds (enter c m) m empty_effects).
    { constructor;[exact (state_options _ S)|exact (state_log _ S)|exact (state_cursors _ S)|
        exact (state_cache _ S)|exact (proj2 (state_durable _ S))|
        exact Blank|reflexivity|exact Accepted|exact (proj1 Kind)|exact (Length Env)]. }
    exact (ContactSource _ _ _ F Gate Stay).
  - destruct Term as [Same T]. rewrite Same in Kind,Ready |- *.
    destruct (ReplyAndRun _ m empty_effects Ready Open (proj2 Kind) I T) as [Def Post].
    split;[exact Def|]. cbn [execute status_pair routed].
    destruct (src_core_response _ _ _) as [d q]. split;[split;[exact (proj1 Post)|reflexivity]|exact (proj2 Post)].
  - destruct Term as [Same T]. rewrite Same.
    destruct (ConfirmSource c m I T (state_pending _ Orig)) as [Def [Round [Cut [Width Facts]]]].
    split;[exact Def|]. split;[|exact (updated_read c _ Orig Live Width)].
    split;[unfold confirmation_action;split;[reflexivity|split;[exact Width|split;[exact Round|split;[exact Cut|exact Facts]]]]|
      now split].
  - exact (pre_grant_ready _ _ _ Ready).
  - rewrite Term in Kind,Ready |- *. exact (pre_count_ready _ _ Ready Open (proj2 Kind) Action).
Qed.

Definition message_action c m d q s :=
  (~ envelope m (c_opt c) /\ (d,q,s) = (c,empty_effects,status_invalid)) \/
  (envelope m (c_opt c) /\ route_guard c m (route c m) /\
    routed (route c m) (enter c m) m d q s).

Theorem HandleMessage c m :
  startable c (OnMessage m) -> handled c (OnMessage m) (message_action c m).
Proof.
  intro Start. pose proof (may_start _ _ Start eq_refl) as Open.
  destruct (src_valid_message m (c_opt c)) eqn:Valid.
  - pose proof (proj1 (proj2 (EnvelopeSource _ _)) Valid) as Env.
    pose proof (state_active _ (proj1 Start) (proj1 (proj2 Start))) as Bound.
    destruct (DispatchSource _ _ empty_effects Bound Open Env) as [Check E].
    destruct (route_safe _ _ _ Start Env eq_refl) as [Def Post].
    split;[exact (proj2 Check Def)|]. cbn [handle]. rewrite E.
    destruct (execute _ _ _ _) as [[d q] s]. destruct Post as [Moved Ready].
    split;[right;split;[exact Env|split;[now apply RouteGuard|exact Moved]]|exact Ready].
  - assert (Bad : ~ envelope m (c_opt c)).
    { rewrite <- (proj2 (EnvelopeSource _ _)),Valid. discriminate. }
    destruct (InvalidMessage _ _ empty_effects Bad) as [Def E].
    split;[exact Def|]. cbn [handle]. rewrite E. split;[left;auto|exact (stay _ _ Start)].
Qed.

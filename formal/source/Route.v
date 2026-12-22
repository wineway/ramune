Require Export Draining.
Require Import Cpp.

Record envelope m o : Prop := {
  rpc_group_ok : msg_group m = opt_group o;
  rpc_to : msg_to m = opt_self o;
  rpc_sender : node (msg_from m);
  rpc_remote : msg_from m <> opt_self o;
  rpc_term : 0 < msg_term m < log_limit;
  rpc_index : msg_index m < log_limit;
  rpc_log_term : msg_log_term m <= msg_term m;
  rpc_size : length (msg_batch m) <= opt_batch o;
  rpc_payload : msg_type m = rpc_append \/ msg_batch m = [];
  rpc_image : msg_type m = rpc_install <-> present (msg_checkpoint m) = true;
  rpc_tag : msg_type m < 10
}.

Lemma snapshot_iff k (b : bool) :
  ((if k =? rpc_install then 1 else 0) = (if b then 1 else 0)) <->
   (k = rpc_install <-> b = true).
Proof. destruct (Nat.eqb_spec k rpc_install),b;intuition congruence. Qed.

Theorem EnvelopeSource m o : req_valid_message m o /\
  (src_valid_message m o = true <-> envelope m o).
Proof.
  split;[exact I|]. unfold src_valid_message. change (length routes) with 10.
  rewrite !andb_true_iff,orb_true_iff, negb_true_iff,!Nat.eqb_eq,Nat.eqb_neq,
    bit_live,truth_spec,!Nat.ltb_lt,!Nat.leb_le,snapshot_iff,length_zero_iff_nil.
  split.
  - intros [[[[[[[[[[[G T] F] R] N] Term] I] P] Size] Batch] Image] Tag]. constructor;auto; lia.
  - intros [G T F R [N Term] I P Size Batch Image Tag]. repeat (first [assumption|split|lia]).
Qed.

Definition row k := nth k routes empty_route.
Definition route_code s k := nth s (route_actions (row k)) 0.
Definition decode x :=
  match x with
  | 0 => L_ignore | 1 => L_invalid | 2 => L_busy | 3 => L_offerPreVote
  | 4 => L_recordPreVote | 5 => L_offerVote | 6 => L_recordVote
  | 7 => L_follow | 8 => L_replicate | 9 => L_confirm | _ => NoUniqueCase
  end.

Theorem RowSource k : k < 10 ->
  route_event (row k) = k /\ length (route_actions (row k)) = 4 /\
  (route_terms (row k) =? term_policy_advisory) = Dispatch_Advisory k /\
  (route_terms (row k) =? term_policy_request) = Dispatch_Request k.
Proof.
  destruct k as [|[|[|[|[|[|[|[|[|[|x]]]]]]]]]]; intro; try lia; repeat split;reflexivity.
Qed.

Theorem CellSource s k : s < 4 -> k < 10 ->
  route_code s k < 10 /\ decode (route_code s k) = Dispatch_Cell s k /\
  Dispatch_Cell s k <> NoUniqueCase.
Proof.
  destruct s as [|[|[|[|x]]]], k as [|[|[|[|[|[|[|[|[|[|y]]]]]]]]]];
    intros; try lia; (split; [vm_compute;lia|split;[reflexivity|discriminate]]).
Qed.

Definition term c := hard_term (c_hard c).
Definition effective_term c m := Dispatch_Effective (msg_type m) (term c) (msg_term m).
Definition higher c m := term c <? effective_term c m.
Definition route c m := Dispatch_Route (c_state c) (msg_type m) (term c) (msg_term m).

Definition reset c s := src_core_reset_leadership c s.
Definition drain c h :=
  set_c_barrier (set_c_hard c h) (set_gate_state (c_barrier c) gate_phase_draining).
Definition promoted_term c t := drain (reset c phase_follower) (mk_hard_state t 0).
Definition enter c m :=
  if higher c m then promoted_term c (effective_term c m) else c.

Theorem EnterSource c m :
  term (enter c m) = Dispatch_Term (msg_type m) (term c) (msg_term m) /\
  c_state (enter c m) = Dispatch_Column (c_state c) (msg_type m) (term c) (msg_term m) /\
  term c <= term (enter c m) /\
  (higher c m = true -> draining (enter c m) /\ c_read (enter c m) = empty_pending_read /\
    c_state (enter c m) = phase_follower /\ hard_vote (c_hard (enter c m)) = 0 /\
    c_commit (enter c m) = c_commit c /\ c_durable (enter c m) = c_durable c).
Proof.
  unfold enter,higher,effective_term,Dispatch_Term,Dispatch_Column,Dispatch_Effective.
  destruct (Dispatch_Advisory (msg_type m)).
  - rewrite Nat.ltb_irrefl. split;[reflexivity|]. split;[reflexivity|]. split;[lia|discriminate].
  - destruct (Nat.ltb_spec0 (term c) (msg_term m)); do 2 (split;[reflexivity|]).
    + split; [apply Nat.lt_le_incl;assumption|]. intro. repeat split;reflexivity.
    + split;[lia|discriminate].
Qed.

Definition status_pair (x : core_t * effects_t) := (x,status_ok).
Definition execute (a : label) c m o :=
  match a with
  | L_ignore => (c,o,status_ok)
  | L_invalid => (c,o,status_invalid)
  | L_busy => (c,o,status_busy)
  | L_reject => (c,send o (src_core_packet c (msg_from m) rpc_reject),status_ok)
  | L_offerPreVote => src_core_consider_pre_vote c m o
  | L_recordPreVote => src_core_count_pre_vote c m o
  | L_offerVote => status_pair (src_core_consider_vote c m o)
  | L_recordVote => status_pair (src_core_count_vote c (msg_from m) o)
  | L_follow => src_core_accept_leader c m o
  | L_replicate => status_pair (src_core_response c m o)
  | L_confirm => (set_c_read c (src_pending_read_confirm (c_read c) m),o,status_ok)
  | _ => (c,o,status_failed)
  end.
Definition execute_ok (a : label) c m o :=
  match a with
  | L_ignore | L_invalid | L_busy => True
  | L_reject => req_core_packet c (msg_from m) rpc_reject
  | L_offerPreVote => req_core_consider_pre_vote c m o
  | L_recordPreVote => req_core_count_pre_vote c m o
  | L_offerVote => req_core_consider_vote c m o
  | L_recordVote => req_core_count_vote c (msg_from m) o
  | L_follow => req_core_accept_leader c m o
  | L_replicate => req_core_response c m o
  | L_confirm => req_pending_read_confirm (c_read c) m
  | _ => False
  end.

Theorem InvalidMessage c m o : ~ envelope m (c_opt c) ->
  req_core_handle_message c m o /\
  src_core_handle_message c m o = (c,o,status_invalid).
Proof.
  intro Invalid. unfold req_core_handle_message,src_core_handle_message.
  destruct (src_valid_message m (c_opt c)) eqn:V.
  - exfalso. apply Invalid. now apply (proj2 (EnvelopeSource _ _)).
  - split;[split;exact I|reflexivity].
Qed.
Lemma route_current c m : effective_term c m <? term c = false ->
  route c m = Dispatch_Cell (c_state (enter c m)) (msg_type m).
Proof.
  intro Live. unfold route. rewrite (proj1 (proj2 (EnterSource c m))).
  unfold Dispatch_Route. unfold effective_term in Live. now rewrite Live.
Qed.

Local Ltac table_case role tag :=
  let Limit := fresh "Limit" in
  let Label := fresh "Label" in
  let Unique := fresh "Unique" in
  destruct (CellSource role (msg_type tag) ltac:(auto;lia) ltac:(auto)) as [Limit [Label Unique]];
  rewrite <-Label;
  fold (route_code role (msg_type tag));
  clear Unique Label;
  destruct (route_code role (msg_type tag)) as [|[|[|[|[|[|[|[|[|[|x]]]]]]]]]];
    [ | | | | | | | | | |lia ];
    cbn beta iota zeta delta [execute execute_ok decode status_pair];
    (split; [reflexivity|first [reflexivity|
      match goal with
      | |- _ = status_pair ?p => destruct p;reflexivity
      | |- _ = ?p => destruct p as [[? ?] ?];reflexivity
      end]]).

Theorem DispatchSource c m o :
  c_state c < 4 -> open_gate c -> envelope m (c_opt c) ->
  (req_core_handle_message c m o <-> execute_ok (route c m) (enter c m) m o) /\
  src_core_handle_message c m o = execute (route c m) (enter c m) m o.
Proof.
  intros Role Open Env.
  pose proof (rpc_tag _ _ Env) as Tag.
  pose proof (proj2 (proj2 (EnvelopeSource m (c_opt c))) Env) as V.
  destruct (RowSource _ Tag) as [Event [Size [Advisory Request]]].
  unfold req_core_handle_message,src_core_handle_message. rewrite V.
  cbn beta iota zeta delta [negb]. fold (row (msg_type m)).
  rewrite Advisory,Request. fold (term c).
  change (if Dispatch_Advisory (msg_type m) then term c else msg_term m) with (effective_term c m).
  assert (Bound : msg_type m < length routes) by exact Tag.
  destruct (effective_term c m <? term c) eqn:Old.
  - assert (Low : higher c m = false) by (unfold higher;apply Nat.ltb_ge;apply Nat.ltb_lt in Old;lia).
    unfold enter,route,Dispatch_Route. rewrite Low. fold (effective_term c m). rewrite Old.
    destruct (Dispatch_Request (msg_type m)); (split;[split;intro;[exact I|split;[exact I|split;[exact Bound|exact I]]]|reflexivity]).
  - rewrite (route_current _ _ Old). fold (higher c m).
    unfold enter. destruct (higher c m) eqn:New.
    + set (d := promoted_term c (effective_term c m)).
      match goal with |- context [nth (c_state ?x) (route_actions _) _] => change x with d end.
      assert (D : c_state d < 4) by (change (0 < 4);lia).
      assert (Safe : req_write_barrier_hard_state_changed
        (c_barrier (set_c_hard (src_core_reset_leadership c phase_follower)
          (mk_hard_state (effective_term c m) 0)))).
      { exact (proj1 (DrainSource (c_barrier c) (or_introl Open))). }
      rewrite Size.
      match goal with |- (_ <-> ?g) /\ ?r =>
        match goal with |- ((_ /\ _ /\ _ /\ _ /\ _ /\ ?b) <-> _) /\ _ =>
          enough ((b <-> g) /\ r) by
            (assert (req_valid_message m (c_opt c)) by exact I;
             assert (req_core_reset_leadership c phase_follower) by reflexivity;tauto)
        end end.
      table_case (c_state d) m.
    + rewrite Size.
      match goal with |- ((_ /\ _ /\ _ /\ ?b) <-> ?g) /\ ?r =>
        enough ((b <-> g) /\ r) by (assert (req_valid_message m (c_opt c)) by exact I;tauto)
      end.
      table_case (c_state c) m.
Qed.

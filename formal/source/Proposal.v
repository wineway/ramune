Require Export Issue Broadcast.
Require Import Cpp Masks.

Definition member c :=
  nonzero (N.land (cpp_all (cfg_voters (c_config c)) (cfg_next (c_config c)))
                  (cpp_bit (opt_self (c_opt c)))).
Definition reserve c := if nonzero (chg_target (c_change c)) then 3 else 2.
Definition changing stage :=
  (stage =? change_phase_draining) || (stage =? change_phase_joint_committed).
Definition oversized (ps : list (list nat)) := existsb (fun p => 256 <? length p) ps.

Record admissible c (ps : list (list nat)) : Prop := {
  proposal_role : c_state c = phase_leader;
  proposal_size : 0 < length ps <= opt_batch (c_opt c);
  proposal_voter : member c = true;
  proposal_room : src_core_space c (length ps) (reserve c) = true;
  proposal_phase : changing (src_core_membership c) = false;
  proposal_data : oversized ps = false
}.

Record sendable (c : core_t) : Prop := {
  send_options : options_ok (c_opt c);
  send_log : retained c;
  send_window : rep_ok (c_replication c);
  send_voters : quorum_ok (c_config c);
  send_target : word (chg_target (c_change c));
  send_config : c_config_index c <= c_last c;
  send_durable : c_durable c <= c_last c
}.

Lemma size_safe c n : options_ok (c_opt c) -> retained c -> c_durable c <= c_last c ->
  req_core_space c n (reserve c).
Proof.
  intros. apply space_defined; auto. unfold reserve. destruct (nonzero _); lia.
Qed.

Lemma payload_safe c ps : oversized ps = false -> Forall bounded (data_batch c ps).
Proof.
  intro H. unfold oversized in H. unfold data_batch.
  apply Forall_map, Forall_forall. intros p P. change (length p <= 256).
  destruct (le_dec (length p) 256); auto. exfalso.
  assert (E : existsb (fun p : list nat => 256 <? length p) ps = true).
  { apply existsb_exists. exists p. split; auto. apply Nat.ltb_lt. lia. }
  congruence.
Qed.

Definition stage_data c ps := mark (add_values c ps) (c_last c + 1) (length ps).
Definition data_write c ps := new_write c operation_append (c_last c + 1) (data_batch c ps).
Definition data_packets c ps := packets (stage_data c ps) (S (c_serial c)) (recipients c).

Record staged (c : core_t) ps b : Prop := {
  stage_frame : b = with_log (set_c_serial c (S (c_serial c))) (c_last c + length ps) (c_log b);
  stage_valid : retained b;
  stage_before : forall i, src_core_start c < i <= c_last c ->
    contents b i = contents c i /\ metadata b i = metadata c i;
  stage_after : forall j p, nth_error ps j = Some p ->
    contents b (c_last c + 1 + j) = datum (hard_term (c_hard c)) p /\
    metadata b (c_last c + 1 + j) =
     if j =? 0 then mk_log_slot (S (c_serial c)) (length ps) false 0 0 0
               else empty_log_slot
}.

Lemma stage_fields c ps b : staged c ps b ->
  c_opt b = c_opt c /\ c_serial b = S (c_serial c) /\
  c_config b = c_config c /\ c_change b = c_change c /\
  c_replication b = c_replication c /\ recipients b = recipients c.
Proof. intros [Frame _ _ _]. rewrite Frame. repeat split; reflexivity. Qed.

Lemma stage_result c ps a : retained c -> 0 < length ps ->
  log_delta c (data_batch c ps) a -> a = with_log c (c_last a) (c_log a) ->
  staged c ps (mark a (c_last c + 1) (length ps)).
Proof.
  intros Rc N [R L O A H Before After] Frame.
  unfold data_batch in L, After. rewrite length_map in L.
  assert (Fresh : metadata a (c_last c + 1) = empty_log_slot).
  { destruct ps as [|p ps]; [inversion N|].
    pose proof (proj2 (After 0 (datum (hard_term (c_hard c)) p) eq_refl)) as E.
    now rewrite Nat.add_0_r in E. }
  pose proof (live_range _ Rc) as Start.
  destruct (OrdinaryTicket a (c_last c + 1) (length ps) R ltac:(lia) Fresh)
    as [Valid [_ [_ [_ [_ [Slot [Values Others]]]]]]].
  assert (Serial : c_serial a = c_serial c) by (rewrite Frame; reflexivity).
  constructor; auto.
  - rewrite Frame. rewrite L. reflexivity.
  - intros i I. rewrite Values, Others by lia. now apply Before.
  - intros j p P. rewrite Values.
    pose proof (After j (datum (hard_term (c_hard c)) p)
      ltac:(rewrite nth_error_map, P; reflexivity)) as [Value Empty].
    split; auto. destruct (Nat.eqb_spec j 0) as [->|J].
    + now rewrite Nat.add_0_r, Slot, Serial.
    + assert (Bound : j < length ps) by
        (apply nth_error_Some; congruence).
      now rewrite Others by lia.
Qed.
Lemma stage_source c ps o :
  sendable c -> open_gate c -> fresh_io o -> admissible c ps ->
  let a := add_values c ps in
  let i := c_last c + 1 in
  let n := length ps in
  fold_safe add_value add_safe ps c /\ req_core_issue a operation_append i n o /\
  src_core_issue a operation_append i n o = (stage_data c ps, set_out_io o (data_write c ps)) /\
  staged c ps (stage_data c ps).
Proof.
  intros [Opt Rc Window C G Index Durable] Open Free [Leader Size Voter Room Phase Data].
  cbn zeta. pose proof (space_fits _ _ _ Room) as Fits.
  assert (Len : length (data_batch c ps) = length ps) by apply length_map.
  destruct (AppendRange c (data_batch c ps) Rc ltac:(now rewrite Len) (payload_safe c ps Data))
    as [Safe Delta].
  destruct (data_fold c ps) as [Eq [Checks Frame]]. rewrite Eq in Delta.
  pose proof (stage_result _ _ _ Rc (proj1 Size) Delta Frame) as Staged.
  pose proof (delta_view _ _ _ Rc Delta ltac:(lia) ltac:(lia)) as Values.
  destruct Delta as [R L O A H Before After].
  assert (Serial : c_serial (add_values c ps) = c_serial c) by (rewrite Frame; reflexivity).
  assert (Gate : open_gate (add_values c ps)) by (rewrite Frame; exact Open).
  assert (Config : c_config_index (add_values c ps) = c_config_index c)
    by (rewrite Frame; reflexivity).
  pose proof (live_range _ Rc) as Start.
  destruct (IssueSource _ operation_append (c_last c + 1) (length ps) o R Gate Free
      (or_introl eq_refl) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite O;lia))
    as [Defined Issue].
  rewrite Len, ViewExact in Values by (auto;rewrite ?O;lia).
  cbn zeta in Issue. rewrite Values in Issue. unfold exclusive in Issue.
  rewrite Config, (proj2 (Nat.leb_gt (c_last c + 1) (c_config_index c)) ltac:(lia)) in Issue.
  split; [now apply Checks|]. split; auto. split; [|exact Staged].
  rewrite Issue. unfold data_write, new_write, fresh_ticket. now rewrite O, Serial, H.
Qed.
Definition fan_result c ps o :=
  src_core_broadcast (stage_data c ps) (set_out_io o (data_write c ps)).

Lemma stage_broadcast c ps o :
  sendable c -> staged c ps (stage_data c ps) ->
  let b := stage_data c ps in
  let u := set_out_io o (data_write c ps) in
  req_core_broadcast b u /\
  let '(d,q) := fan_result c ps o in transmitted b u (data_packets c ps) d q.
Proof.
  intros [Opt Rc Window C G Index Durable] Stage.
  destruct (stage_fields _ _ _ Stage) as [_ [Serial [Voters [Change [Rep Targets]]]]].
  intros b u. fold b in Serial, Voters, Change, Rep, Targets.
  destruct (BroadcastSource b u (stage_valid _ _ _ Stage) ltac:(now rewrite Rep)
     ltac:(now rewrite Voters) ltac:(now rewrite Change))
     as [Check Post].
  rewrite Serial, Targets in Post. split; auto.
Qed.

Definition rejection c (ps : list (list nat)) :=
  if negb (c_state c =? phase_leader) then status_not_leader
  else if (length ps =? 0) || (opt_batch (c_opt c) <? length ps) then status_invalid
  else if negb (member c) || negb (src_core_space c (length ps) (reserve c)) then status_busy
  else if changing (src_core_membership c) then status_busy
  else if oversized ps then status_invalid
  else status_ok.

Lemma proposal_criteria c ps : rejection c ps = status_ok <-> admissible c ps.
Proof.
  unfold rejection. split.
  - repeat match goal with
    | |- context [if ?b then _ else _] => destruct b eqn:?; [discriminate|]
    end.
    rewrite ?negb_false_iff, ?orb_false_iff, ?negb_false_iff, ?Nat.eqb_eq, ?Nat.eqb_neq,
      ?Nat.ltb_ge in *. constructor; intuition lia.
  - intros [Role Size Voter Room Phase Data].
    rewrite Role, Nat.eqb_refl, (proj2 (Nat.eqb_neq (length ps) 0) ltac:(lia)),
      (proj2 (Nat.ltb_ge _ _) (proj2 Size)), Voter, Room, Phase, Data. reflexivity.
Qed.

Theorem ProposalHandler c ps o :
  sendable c -> open_gate c -> fresh_io o ->
  req_core_handle_proposals c (mk_proposals ps) o /\
  let '(d,q,s) := src_core_handle_proposals c (mk_proposals ps) o in
  s = rejection c ps /\
  if s =? status_ok then
    staged c ps (stage_data c ps) /\
    transmitted (stage_data c ps) (set_out_io o (data_write c ps)) (data_packets c ps) d q
  else d = c /\ q = o.
Proof.
  intros Send Open Free.
  pose proof (size_safe c (length ps) (send_options c Send) (send_log c Send)
     (send_durable c Send)) as Space.
  pose proof (proposal_criteria c ps) as Pass.
  unfold src_core_handle_proposals, req_core_handle_proposals, rejection in *.
  cbn beta zeta delta [proposal_values] iota.
  fold (member c) (reserve c) (changing (src_core_membership c)) (oversized ps).
  fold add_value add_safe. fold (add_values c ps).
  destruct (negb (c_state c =? phase_leader)); [repeat split|].
  destruct ((length ps =? 0) || (opt_batch (c_opt c) <? length ps)); [repeat split|].
  destruct (negb (member c) || negb (src_core_space c (length ps) (reserve c)));
    [split; [now split|repeat split]|].
  destruct (changing (src_core_membership c)); [split; [split; [auto|split; exact I]|repeat split]|].
  destruct (oversized ps); [split; [split; [auto|split; exact I]|repeat split]|].
  pose proof (proj1 Pass eq_refl) as Admit.
  destruct (stage_source _ _ _ Send Open Free Admit) as [Add [Issue [Result Stage]]].
  destruct (stage_broadcast c ps o Send Stage) as [Broadcast Post].
  rewrite Result. fold (fan_result c ps o). destruct (fan_result c ps o) as [d q].
  split.
  - split; [auto|]. split; [exact I|].
    split; [pose proof (top_range _ (send_log _ Send)); pose proof (proj2 machine_bounds);lia|].
    split; [exact Add|]. now split.
  - split; [reflexivity|]. now split.
Qed.

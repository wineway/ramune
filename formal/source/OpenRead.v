Require Export HandlerStep.
Require Import Quorum Cpp.
Local Opaque ids Quorum cpp_bit.

Lemma leader_config (s : scene) c xs :
  local_log s c xs -> leader_history s (key_here c) xs ->
  projected c = at_position s (key_here c) (tip s (key_here c)).
Proof.
  intros [_ G D _ _ _] [_ Log]. unfold tip,at_position.
  rewrite latest_at_end,Log,(displayed _ _ D),G;reflexivity.
Qed.
Lemma current_confirmation s c xs v m :
  coherent s -> journal s c xs v -> open_gate c -> began s m ->
  period (caller_of m) = term c -> during s m (here c).
Proof.
  intros C J Open [Time _] T. exists (moment s). split;[now split|].
  change (hard_term (stable_hard s (here c)) = period (caller_of m)).
  rewrite (device_stable _ _ _ _ J Open),T;reflexivity.
Qed.

Lemma start_evidence s c xs v d :
  coherent s -> local_log s c xs -> journal s c xs v -> open_gate c ->
  leader_history s (key_here c) xs -> custodian d = key_here c -> position d = c_commit c ->
  let z := ask s d (S (c_serial c)) in
  coherent z -> used z (key_here c) (S (c_serial c)) (request_mark s d) ->
  read_backed z (begin_read c).
Proof.
  intros C L J O Lead Owner Cut z Valid Call _.
  exists (request_mark s d). split;[exact Call|]. split;[exact (eq_sym Cut)|].
  split;[apply le_n|]. split.
  - change (c_config c = fst (at_position s (key_here c) (tip s (custodian d)))).
    rewrite Owner. exact (f_equal fst (leader_config _ _ _ L Lead)).
  - intros n N. change (In n (ids (cpp_bit (here c)))) in N.
    apply (proj2 (proj2 (BitSource _))) in N as [_ ->].
    assert (P : onward s z) by exact (progress _ _ _ (proj1 (proj2 (InvocationTick s
       (here c) (archive_ok _ C))))).
    assert (Point : present_point z (here c) = present_point s (here c)) by apply pause_now.
    pose proof (JournalFrame _ _ _ _ _ (archive_ok _ C) P Point J) as Next.
    apply (current_confirmation _ _ _ _ _ Valid Next O (used_ready _ _ _ _ Valid Call)).
    rewrite (proj2 Call);reflexivity.
Qed.

Lemma begin_authority s pool goals c xs v d larger :
  coherent s -> replica s pool goals c xs v -> open_gate c -> c_state c = phase_leader ->
  custodian d = key_here c -> position d = c_commit c -> incl pool larger ->
  let z := ask s d (S (c_serial c)) in
  coherent z -> used z (key_here c) (S (c_serial c)) (request_mark s d) ->
  current_tags z (key_here c) (S (c_serial c)) ->
  authority z larger goals (begin_read c) xs.
Proof.
  intros C [L P J E H A] Open Role Owner Cut More z Valid Call Seq.
  pose proof (phase_serving _ _ _ _ _ A Role) as Lead.
  apply leader_authority;[exact Role|exact (phase_window _ _ _ _ _ A)|exact (phase_mask _ _ _ _ _ A)|].
  constructor.
  - exact (leads_log _ _ _ _ _ Lead).
  - exact (leads_cut _ _ _ _ _ Lead).
  - exact (leads_decision _ _ _ _ _ Lead).
  - exact (leads_order _ _ _ _ _ Lead).
  - apply (traffic_frame c _ _ _ (leads_packets _ _ _ _ _ Lead) More);try reflexivity.
    apply Nat.le_succ_diag_r.
  - exact (leads_policy _ _ _ _ _ Lead).
  - exact (leads_target _ _ _ _ _ Lead).
  - exact (leads_goal _ _ _ _ _ Lead).
  - exact Seq.
  - apply bit_word.
  - exact (start_evidence _ _ _ _ _ C L J Open (leads_log _ _ _ _ _ Lead) Owner Cut Valid Call).
Qed.

Theorem OpenReadReplica s pool goals c xs v d q status :
  coherent s -> replica s pool goals c xs v -> open_gate c -> opening c d q status ->
  success_event s pool goals c v OnReadRequest d q status.
Proof.
  intros C R O E. unfold opening,begin_result in E.
  destruct (Nat.eqb_spec (c_state c) phase_leader) as [Role|Other].
  2: { injection E as -> -> ->. exact (no_action _ _ _ _ _ _ C R). }
  cbn [negb] in E. destruct (blocked_read c) eqn:Blocked.
  { injection E as -> -> ->. exact (no_action _ _ _ _ _ _ C R). }
  injection E as -> -> ->. unfold blocked_read in Blocked.
  rewrite !orb_false_iff,!negb_false_iff in Blocked.
  pose proof (replica_log _ _ _ _ _ _ R) as L.
  pose proof (replica_positions _ _ _ _ _ _ R) as P.
  pose proof (phase_serving _ _ _ _ _ (replica_office _ _ _ _ _ _ R) Role) as Lead.
  destruct (ready_owner _ _ _ _ _ C L P Lead (proj1 (proj1 Blocked))) as [a [D [Owner Cut]]].
  pose proof (leads_cut _ _ _ _ _ Lead) as Limit.
  pose proof (leads_tags _ _ _ _ _ Lead) as Seq.
  rewrite <- Owner in Seq,Limit. rewrite <- Cut in Limit.
  destruct (RegisterRead _ _ _ C D Limit Seq) as [Valid [Change [Used Tags]]].
  rewrite Owner in Change,Used,Tags.
  set (z := ask s a (S (c_serial c))) in *.
  apply (handler_change _ z _ _ _ _ _ _ _ xs _);[constructor;try reflexivity;split;reflexivity|
    exact Valid|exact Change|reflexivity| |apply no_data_change| |].
  - exists (S (c_serial c)),(request_mark s a). split;[reflexivity|].
    split;[|reflexivity].
    change (read_at (custodian a) (S (c_serial c)) (position a) (tip s (custodian a)) =
      read_at (key_here c) (S (c_serial c)) (c_commit c) (c_last c)).
    unfold tip;rewrite Owner,Cut,(proj2 (leads_log _ _ _ _ _ Lead)),(local_length _ _ _ L).
    reflexivity.
  - set (pool' := stream pool _) in *.
    assert (Office : authority z pool' goals (begin_read c) xs) by
      (apply (begin_authority s pool goals c xs v a pool' C R O Role Owner Cut);auto;apply stream_contains).
    assert (F : local_frame c (begin_read c)) by
      (constructor;try reflexivity;auto;apply Nat.le_succ_diag_r).
    constructor;[apply (later_log s z _ _ (persists _ _ (changed _ _ _ Change)));
      apply (log_frame s c _ _ L);reflexivity|apply (later_positions s z _ _ (archive_ok _ C)
        (persists _ _ (changed _ _ _ Change)));apply (positions_frame s c _ _ P);try reflexivity;now left| | | |exact Office].
    + apply (JournalFrame s z);[exact (archive_ok _ C)|exact (future_stage _ _ (changed _ _ _ Change))|
        apply pause_now|].
      apply (JournalLocal _ c);[|exact (replica_journal _ _ _ _ _ _ R)].
      constructor;try reflexivity;[intros;apply tie_equal;reflexivity|apply Nat.le_succ_diag_r|auto].
    + apply (later_escrow s _ _ _ (changed _ _ _ Change)).
      exact (still_held _ _ _ _ F (replica_escrow _ _ _ _ _ _ R)).
    + intros b Won Self. unfold stable_hard. cbn [z ask stage]. rewrite pause_now.
      exact (replica_history _ _ _ _ _ _ R _ Won Self).
  - apply probe_messages. exists (request_mark s a);exact Used.
Qed.

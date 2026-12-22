Require Export OfficeFrame.
Local Opaque ids Quorum.

Record local_frame c d : Prop := {
  keeps_site : c_opt d = c_opt c;
  keeps_hard : c_hard d = c_hard c;
  keeps_config : projected d = projected c;
  keeps_base : c_base d = c_base c;
  keeps_last : c_last d = c_last c;
  keeps_durable : c_durable d = c_durable c;
  keeps_log : c_log d = c_log c;
  keeps_order : c_serial c <= c_serial d;
  keeps_gate : c_barrier d = c_barrier c;
  keeps_role : closed_gate c -> c_state d = c_state c /\ c_leader d = c_leader c;
  keeps_applied : c_applied c <= c_applied d;
  keeps_dispatch : closed_gate c -> c_dispatched c = 0 -> c_dispatched d = 0
}.

Lemma still_held s c d xs :
  local_frame c d -> escrow s c xs -> escrow s d xs.
Proof.
  intros [O H X B L D G S Gate Role K Disp] E.
  destruct (escrow_mode _ _ _ E) as [Open|[Drain|Closed]].
  - apply clear_gate;[unfold open_gate;now rewrite Gate|
      rewrite Gate;exact (escrow_blank _ _ _ E Open)].
  - apply draining_gate;[unfold draining;now rewrite Gate|].
    unfold reply_on_disk,here;rewrite Gate,O,H. exact (escrow_drain _ _ _ E Drain).
  - apply (held_frame s c d _ E);auto.
Qed.
Lemma frame_start c d : local_frame c d -> src_core_start d = src_core_start c.
Proof. intro F;rewrite !start_index,(keeps_base _ _ F);reflexivity. Qed.
Lemma frame_replica s pool larger goals next c d xs v :
  replica s pool goals c xs v -> local_frame c d ->
  positions s d xs -> authority s larger next d xs -> replica s larger next d xs v.
Proof.
  intros [L P J E H A] F Index Office.
  constructor;try assumption.
  - destruct F;apply (log_frame _ _ _ _ L);assumption.
  - apply (JournalLocal _ c);[|exact J].
    destruct F as [O B Q Y Last Dur Log S Gate G A1 A2].
    constructor;try assumption. intros;apply tie_equal;unfold metadata;now rewrite Log.
  - exact (still_held _ _ _ _ F E).
  - unfold here;rewrite (keeps_site _ _ F);exact H.
Qed.
Lemma same_replica s pool larger goals next c d xs v :
  replica s pool goals c xs v -> local_frame c d ->
  c_applied d = c_applied c -> c_dispatched d = c_dispatched c ->
  c_commit d = c_commit c -> c_learned d = c_learned c \/ c_learned d = c_commit c ->
  authority s larger next d xs -> replica s larger next d xs v.
Proof.
  intros R F Applied Busy Com Learn Role. apply (frame_replica _ _ _ _ _ _ _ _ _ R F);[|exact Role].
  apply (positions_frame _ _ d _ (replica_positions _ _ _ _ _ _ R) (frame_start _ _ F));
    destruct F;assumption.
Qed.

Lemma same_authority (s : world) pool larger goals c d xs :
  authority s pool goals c xs -> incl pool larger -> local_frame c d ->
  c_commit d = c_commit c -> c_change d = c_change c -> c_replication d = c_replication c ->
  c_read d = c_read c \/ c_read d = empty_pending_read ->
  c_state d = c_state c -> c_votes d = c_votes c -> c_resend d = c_resend c ->
  authority s larger goals d xs.
Proof.
  intros A More F Commit Change W Read R Votes Resend. pose proof (frame_start _ _ F) as B.
  destruct F as [O H Cfg Base L D G S Gate Role K Disp].
  apply (copy_authority _ _ _ _ _ _ _ A More O H Cfg L Commit Change S W Read R Votes Resend).
  intros _ Active. apply (standing_frame _ _ _ _ Active O H L D);try assumption.
  - rewrite B;auto.
  - now rewrite Gate.
  - unfold draining;now rewrite Gate.
  - unfold open_gate,closed_gate,active_write;now rewrite Gate.
Qed.

Lemma copy_replica s pool larger goals c d xs v :
  replica s pool goals c xs v -> incl pool larger -> local_frame c d ->
  c_commit d = c_commit c -> c_change d = c_change c -> c_replication d = c_replication c ->
  c_read d = c_read c \/ c_read d = empty_pending_read ->
  c_state d = c_state c -> c_votes d = c_votes c -> c_resend d = c_resend c ->
  positions s d xs -> replica s larger goals d xs v.
Proof.
  intros R More F K Ch W Read Role Votes Resend P.
  exact (frame_replica _ _ _ _ _ _ _ _ _ R F P (same_authority _ _ _ _ _ _ _
    (replica_office _ _ _ _ _ _ R) More F K Ch W Read Role Votes Resend)).
Qed.

Lemma extra_packets s pool larger goals c xs v :
  replica s pool goals c xs v -> incl pool larger -> replica s larger goals c xs v.
Proof.
  intros R More. apply (copy_replica _ _ _ _ _ _ _ _ R More);try reflexivity.
  - constructor;auto.
  - now left.
  - exact (replica_positions _ _ _ _ _ _ R).
Qed.
Lemma extra_owner s pool goals c xs v :
  replica s pool goals c xs v -> options_ok (c_opt c).
Proof. intro R;exact (site_options _ _ _ (replica_log _ _ _ _ _ _ R)). Qed.

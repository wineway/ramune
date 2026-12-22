Require Export PrimaryLog.
Local Opaque ids Quorum.

Lemma longer_positions s c d xs ys :
  positions s c xs -> prefix_of xs ys ->
  c_last c <= c_last d -> src_core_start d = src_core_start c -> c_durable d = c_durable c ->
  c_commit d = c_commit c -> c_learned d = c_learned c ->
  c_applied d = c_applied c -> c_dispatched d = c_dispatched c ->
  pending_acks s d ys -> positions s d ys.
Proof.
  intros [D A Com Learn Pending] P L B Stable K J App Busy Q.
  constructor.
  - rewrite B,Stable;lia.
  - apply (monotone_cursors _ _ A B App Busy);rewrite K;[auto|pose proof (cursor_tip _ A);lia].
  - rewrite K;exact (covered_extend _ _ _ _ Com P).
  - rewrite J;exact (covered_extend _ _ _ _ Learn P).
  - exact Q.
Qed.

Lemma ordinary_authority s z pool goals c d xs es :
  coherent s -> serving s pool goals c xs -> authority s pool goals c xs ->
  c_state c = phase_leader ->
  issued_history s z (key_here c) (author_entries (key_here c) es) ->
  primary_append c d es -> authority (carry s z) pool goals d (xs ++ author_entries (key_here c) es).
Proof.
  intros C Lead A Role W [Frame R Data Ticket].
  destruct Lead as [Log Cut Commit Order Traffic Policy Target Goal Seq Mask Read].
  pose proof (progress _ _ _ (issued_by _ _ _ _ W)) as P.
  pose proof (extended _ _ P) as G.
  assert (F : future s (carry s z)) by (constructor;[exact P|apply incl_refl]).
  assert (Len : c_last c <= c_last d) by (rewrite (append_end _ _ _ Ticket);apply Nat.le_add_r).
  assert (Key : key_here d = key_here c) by (rewrite Frame;reflexivity).
  apply leader_authority;[rewrite Frame;exact Role|rewrite Frame;exact (phase_window _ _ _ _ _ A)|
    rewrite Frame;exact (phase_mask _ _ _ _ _ A)|].
  constructor;rewrite ?Key.
  - exact (issued_owner _ _ _ _ _ Log W).
  - rewrite Frame;exact (issued_prior _ _ _ _ _ Cut W).
  - rewrite Frame;exact (earlier_commit _ _ _ _ G (proj1 Log) Commit).
  - apply (pipeline_next _ _ Order);[rewrite Frame;reflexivity|exact Len].
  - apply (traffic_frame _ _ _ _ Traffic (incl_refl _));try exact Len;rewrite Frame;try reflexivity.
    apply Nat.le_succ_diag_r.
  - rewrite Frame;exact Policy.
  - rewrite Frame;exact Target.
  - apply (goal_frame _ _ _ Goal);[rewrite Frame;reflexivity|exact Len|left;rewrite Frame;reflexivity].
  - apply (later_tags _ _ _ _ _ Seq);rewrite Frame;apply Nat.le_succ_diag_r.
  - rewrite Frame;exact Mask.
  - rewrite Frame;exact (earlier_read_backed _ _ _ C F Read).
Qed.

Theorem WriteOrdinary s pool goals c d xs v es :
  coherent s -> replica s pool goals c xs v -> c_state c = phase_leader -> open_gate c ->
  primary_append c d es -> Forall (ordinary_in (key_here c)) es ->
  let z := carry s (batch_writes s (key_here c) es) in
  coherent z /\ changes_at (here c) s z /\ decisions z = decisions s /\
    replica z pool goals d (xs ++ author_entries (key_here c) es) (enqueue v (owner_write c es)).
Proof.
  intros C [L P J E H A] Role O W Plain z.
  pose proof (archive_ok _ C) as R.
  pose proof (phase_serving _ _ _ _ _ A Role) as Lead.
  pose proof (leads_log _ _ _ _ _ Lead) as Owner.
  destruct (WriteBatch _ _ _ R (proj1 Owner) Plain) as [Z Issued].
  destruct (carried _ _ _ C Z (issued_by _ _ _ _ Issued)) as [Valid Change].
  pose proof (persists _ _ (changed _ _ _ Change)) as G.
  pose proof (primary_record _ _ _ W) as Frame.
  pose proof (primary_batch _ _ _ W) as Ticket.
  pose proof (local_length _ _ _ L) as Size.
  pose proof (site_durable _ _ _ P) as D.
  assert (Opt : c_opt d = c_opt c) by (rewrite Frame;reflexivity).
  assert (Hard : c_hard d = c_hard c) by (rewrite Frame;reflexivity).
  assert (Base : c_base d = c_base c) by (rewrite Frame;reflexivity).
  assert (Gate : open_gate d) by (rewrite Frame;exact O).
  pose proof (issued_owner _ _ _ _ _ Owner Issued) as Own.
  split;[exact Valid|]. split;[exact Change|]. split;[exact (issued_decisions _ _ _ _ Issued)|].
  constructor.
  - exact (written_log _ _ _ _ _ _ G L (primary_display _ _ _ _ (site_log _ _ _ L) W Plain)
      Opt Hard Base Own).
  - apply (longer_positions _ _ _ _ _ (later_positions _ _ _ _ R G P) (prefix_app _ _)).
    + rewrite (append_end _ _ _ Ticket);apply Nat.le_add_r.
    + rewrite Frame;reflexivity.
    + exact (append_durable _ _ _ Ticket).
    + rewrite Frame;reflexivity.
    + rewrite Frame;reflexivity.
    + rewrite Frame;reflexivity.
    + rewrite Frame;reflexivity.
    + exact (new_tail _ _ _ _ _ _ (site_acks _ _ _ (later_positions _ _ _ _ R G P))
        (proj1 D) (prefix_app _ _) Size Ticket).
  - pose proof (issued_journal _ _ _ _ _ _ R J Issued) as Prior.
    assert (Anchored : anchored z (key_here c) (xs ++ author_entries (key_here c) es)).
    { destruct Own as [Win Tape]. split;[exact Win|unfold z;cbn [carry stage];rewrite Tape;apply prefix_self]. }
    apply (JournalAppend _ _ _ _ _ _ _ _ Prior O Gate (proj1 D) Ticket Hard Base
      (prefix_app _ _) Anchored eq_refl).
    apply batch_block;[exact Size| |exact (eq_sym (proj2 (after_old_log _ _ _)))].
    rewrite length_app,issued_length. pose proof (append_positive _ _ _ Ticket) as Live.
    change (0 < length es) in Live;lia.
  - apply clear_gate;[exact Gate|rewrite Frame;exact (escrow_blank _ _ _ E O)].
  - exact (issued_past _ _ _ _ _ H Issued Opt).
  - exact (ordinary_authority _ _ _ _ _ _ _ _ C Lead A Role Issued W).
Qed.

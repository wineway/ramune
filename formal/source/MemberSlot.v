Require Export LeaderCommit.
Local Opaque ids Quorum.

(* The predecessor must be certified at the leader's commit point, including
   when a single ACK both changes that point and enables a final entry. *)
Lemma membership_source s pool goals c xs joint :
  coherent s -> local_log s c xs -> positions s c xs ->
  serving s pool goals c xs -> src_core_ready c = true -> can_publish c joint ->
  let e := config_entry c joint in
  entry_in_term s (key_here c) e /\ source_publish s (key_here c) e.
Proof.
  intros C L P Lead Ready Can e.
  pose proof (local_quorum_ok _ _ _ (archive_ok _ C) L) as Q.
  destruct (PublishSource _ _ Q (leads_target _ _ _ _ _ Lead) (leads_policy _ _ _ _ _ Lead)
    (cursor_tip _ (site_application _ _ _ P)) Can) as [Legal [Valid [Change _]]].
  pose proof (proj2 (leads_log _ _ _ _ _ Lead)) as Tape.
  pose proof (displayed _ _ (site_log _ _ _ L)) as Current.
  rewrite (site_origin _ _ _ L) in Current.
  assert (Latest : latest (genesis_mask s) (tapes s (key_here c)) = projected c)
    by now rewrite Tape.
  split.
  - unfold entry_in_term;rewrite Latest. split;[unfold e;destruct joint;reflexivity|].
    split;[unfold e,bounded;destruct joint;cbn;lia|].
    split;[right;unfold e;destruct joint;reflexivity|].
    split;[exact Legal|intro;exact Valid].
  - intro. destruct (ready_owner _ _ _ _ _ C L P Lead Ready) as [d [D [Owner End]]].
    exists d;split;[exact D|]. split;[exact Owner|].
    destruct (prior_configuration s (key_here c)) as [Index [After _]].
    rewrite Index,After,Latest,End.
    assert (Len : tip s (key_here c) = c_last c) by (unfold tip;rewrite Tape;exact (local_length _ _ _ L)).
    rewrite Len. exact Change.
Qed.

Lemma blank_membership c d e i :
  log_delta c [e] d -> c_durable d = c_last c ->
  c_durable d < i <= c_last d -> metadata d i = empty_log_slot.
Proof.
  intros Delta Full Range. pose proof (delta_last _ _ _ Delta) as Last.
  cbn [length] in Last. replace i with (c_last c + 1 + 0) by lia.
  exact (proj2 (delta_after _ _ _ Delta 0 e eq_refl)).
Qed.

Lemma membership_tail c joint xs :
  c_state c = phase_leader -> length xs = c_last c ->
  src_core_start c <= c_durable c -> c_last c = c_durable c ->
  src_core_writing c = false ->
  let e := config_entry c joint in let d := changing_to c joint in
  log_delta c [e] d ->
  switched_tail c d xs (xs ++ author_entries (key_here c) [e]) operation_append [e].
Proof.
  intros Role Size Bound Full Idle e d Delta.
  assert (Dur : c_durable d = c_last c) by (unfold d;destruct joint;symmetry;exact Full).
  pose proof (delta_last _ _ _ Delta) as Last.
  constructor;try exact Idle;try solve [unfold d,e;destruct joint;reflexivity].
  - now left.
  - assert (F : c_state d = c_state c) by (unfold d;destruct joint;reflexivity).
    rewrite F,Role;discriminate.
  - rewrite length_app,issued_length;cbn [length];lia.
  - rewrite <-start_index,Dur;lia.
  - apply share_prefix;[apply prefix_app|lia].
  - rewrite Dur,<-Size,skipn_app,skipn_all,Nat.sub_diag;reflexivity.
  - rewrite Dur. unfold d,e;destruct joint;reflexivity.
  - intros i I;rewrite (blank_membership _ d _ _ Delta Dur I);now split.
  - rewrite length_app;lia.
Qed.

Lemma membership_empty c joint :
  target_ok c -> can_publish c joint ->
  chg_target (c_change (changing_to c joint)) = 0%N.
Proof.
  intros Policy Can;destruct joint;[reflexivity|].
  change (chg_target (c_change c) = 0%N).
  destruct (N.eq_dec (chg_target (c_change c)) 0%N);[assumption|].
  exact (False_rect _ ((proj1 Can) (proj1 (Policy n)))).
Qed.

Lemma membership_authority s z pool goals c xs joint :
  authority s pool goals c xs -> c_state c = phase_leader -> can_publish c joint ->
  let e := config_entry c joint in let d := changing_to c joint in
  issued_history s z (key_here c) (author_entries (key_here c) [e]) ->
  authority (carry s z) pool goals d (xs ++ author_entries (key_here c) [e]).
Proof.
  intros A Role Can e d W. pose proof (phase_serving _ _ _ _ _ A Role) as Lead.
  destruct Lead as [Log Cut Commit Order Live Policy _ _ Seq _ _].
  pose proof (extended _ _ (progress _ _ _ (issued_by _ _ _ _ W))) as G.
  pose proof (membership_empty _ _ Policy Can) as NoneLeft. fold d in NoneLeft.
  assert (Key : key_here d = key_here c) by (unfold d;destruct joint;reflexivity).
  assert (Len : c_last c <= c_last d) by (unfold d;destruct joint;apply Nat.le_succ_diag_r).
  assert (End : c_commit d = c_commit c) by (unfold d;destruct joint;reflexivity).
  assert (Net : c_replication d = c_replication c) by (unfold d;destruct joint;reflexivity).
  assert (Next : c_serial c <= c_serial d) by (unfold d;destruct joint;apply Nat.le_succ_diag_r).
  apply leader_authority.
  - unfold d;destruct joint;exact Role.
  - rewrite Net;exact (phase_window _ _ _ _ _ A).
  - unfold d;destruct joint;exact (phase_mask _ _ _ _ _ A).
  - constructor;rewrite ?Key,?End.
    + exact (issued_owner _ _ _ _ _ Log W).
    + exact (issued_prior _ _ _ _ _ Cut W).
    + exact (earlier_commit _ _ _ _ G (proj1 Log) Commit).
    + exact (pipeline_next _ _ Order Net Len).
    + apply (traffic_frame _ _ _ _ Live (incl_refl _));try assumption;unfold d;destruct joint;reflexivity.
    + intro Contra;contradiction.
    + rewrite NoneLeft;reflexivity.
    + intro Contra;contradiction.
    + exact (later_tags _ _ _ _ _ Seq Next).
    + unfold d;destruct joint;reflexivity.
    + unfold d;destruct joint;intro Bad;contradiction.
Qed.
Theorem WriteMembership s pool goals c xs v joint :
  coherent s -> replica s pool goals c xs v -> c_state c = phase_leader ->
  src_core_ready c = true -> can_publish c joint -> change_blocked c = false ->
  let e := config_entry c joint in let d := changing_to c joint in
  let z := carry s (addition s (key_here c) e) in
  coherent z /\ changes_at (here c) s z /\ decisions z = decisions s /\
    replica z pool goals d (xs ++ author_entries (key_here c) [e]) (enqueue v (config_write c joint)).
Proof.
  intros C [L P J Esc H A] Role Ready Can Allowed e d z.
  pose proof (archive_ok _ C) as R.
  pose proof (local_length _ _ _ L) as Len.
  pose proof (site_durable _ _ _ P) as B.
  pose proof (phase_serving _ _ _ _ _ A Role) as Lead.
  pose proof (leads_log _ _ _ _ _ Lead) as Owner.
  destruct (membership_source _ _ _ _ _ _ C L P Lead Ready Can) as [Legal Source].
  pose proof (WriteSlot _ _ _ R (proj1 Owner) Legal Source) as Written.
  pose proof (slot_history s (key_here c) e) as Issued.
  destruct (carried _ _ _ C Written (issued_by _ _ _ _ Issued)) as [Valid Change].
  pose proof (persists _ _ (changed _ _ _ Change)) as G.
  pose proof (site_log _ _ _ L) as D.
  destruct (ConfigurationAppend _ _ (display_log _ _ D) (display_cache _ _ D)
    (local_quorum_ok _ _ _ R L) (leads_target _ _ _ _ _ Lead) (leads_policy _ _ _ _ _ Lead)
    (cursor_tip _ (site_application _ _ _ P)) Can Allowed)
    as [Delta [Cache [_ [_ [_ [_ [_ [Dur [End [_ [Gate Request]]]]]]]]]]].
  unfold change_blocked in Allowed;apply orb_false_iff in Allowed as [Idle _].
  pose proof (proj2 (proj1 (writing_idle _) Idle)) as Stable.
  assert (Full : c_last c = c_durable c) by lia.
  pose proof (membership_tail _ joint _ Role Len (proj1 B) Full Idle Delta) as Tail.
  pose proof (issued_owner _ _ _ _ _ Owner Issued) as Own.
  pose proof (delta_opt _ _ _ Delta) as Opt.
  pose proof (delta_hard _ _ _ Delta) as Hard.
  pose proof (suffix_base _ _ _ _ _ _ Tail) as Base.
  pose proof (delta_last _ _ _ Delta) as Last.
  pose proof (written_display _ _ _ _ (key_here c) D (delta_retained _ _ _ Delta)
    Opt Base Last Cache (suffix_delta _ _ _ (display_log _ _ D) Delta)) as Shown.
  pose proof (written_log _ _ _ _ _ _ G L Shown Opt Hard Base Own) as Log.
  pose proof (later_positions _ _ _ _ R G P) as Before.
  fold d in Last,Dur,End.
  split;[exact Valid|]. split;[exact Change|]. split;[reflexivity|].
  constructor;[exact Log| | | |exact (issued_past _ _ _ _ _ H Issued Opt)|
    exact (membership_authority _ _ _ _ _ _ _ A Role Can Issued)].
  - apply (longer_positions _ _ _ _ _ Before (prefix_app _ _));try exact Dur;try exact End.
    + rewrite Last;apply Nat.le_add_r.
    + exact (delta_start _ _ _ Delta).
    + unfold d;destruct joint;reflexivity.
    + unfold d;destruct joint;reflexivity.
    + unfold d;destruct joint;reflexivity.
    + intros i I Live. rewrite (blank_membership _ d _ _ Delta (eq_trans Dur (eq_sym Full)) I) in Live.
      contradiction.
  - assert (Anchored : anchored z (key_here c) (xs ++ author_entries (key_here c) [e])).
    { destruct Own as [Win Tape]. split;[exact Win|unfold z;cbn [carry stage];rewrite Tape;apply prefix_self]. }
    pose proof (issued_journal _ _ _ _ _ _ R J Issued) as Prior.
    pose proof (local_cut _ _ _ Before) as Cover. rewrite start_index in Cover.
    pose proof (JournalTail _ _ _ _ _ _ _ _ _ Written Prior Len Tail (local_shape _ _ _ Log)
      Cover Anchored eq_refl) as Device.
    unfold d in Dur;rewrite Dur,<-Full in Device;exact Device.
  - apply batch_gate;[exact Gate|now left|rewrite Dur,Last;cbn [length];lia|].
    unfold d;destruct joint;exact (escrow_blank _ _ _ Esc (idle_gate _ Idle)).
Qed.

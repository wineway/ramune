Require Export Beat.
Require Import Cpp.

Definition read_probe c i :=
  set_msg_seq (src_core_packet c i rpc_probe) (pending_round (c_read c)).
Definition need_probe c i :=
  truth (pending_round (c_read c)) &&
  negb (nonzero (N.land (pending_replies (c_read c)) (cpp_bit i))).
Definition retry_probe c i o := if need_probe c i then send o (read_probe c i) else o.
Definition beat_one := fun '(c,o) i =>
  let '(d,q) := src_core_replicate c i true o in
  if need_probe d i then (d,send q (read_probe d i)) else (d,q).
Definition check_beat := fun '(c,o) i =>
  req_core_replicate c i true o /\
    let '(d,q) := src_core_replicate c i true o in
    if need_probe d i then req_core_packet d i rpc_probe else True.

Inductive pulse_path : core_t -> effects_t -> list nat -> core_t -> effects_t -> Prop :=
| beat_none c o : pulse_path c o [] c o
| beat_more c o i ids d u z q :
    let b := restart_peer c i in
    let v := if idle_heartbeat b i then send u (empty_append c i) else u in
    window_transition (c_replication c) (c_replication b) i (c_last c) ->
    matched (c_replication b) i = matched (c_replication c) i ->
    transmitted b o (packets b (c_serial b) [i]) d u ->
    pulse_path d (retry_probe d i v) ids z q -> pulse_path c o (i::ids) z q.

Record pulse_post c o ns d q : Prop := {
  beat_path : pulse_path c o ns d q;
  beat_frame : d = with_flights c (c_serial d) (c_replication d);
  beat_serial : c_serial c <= c_serial d <= c_serial c + length ns;
  beat_window : rep_ok (c_replication d);
  beat_pipe : pipeline d;
  beat_match : forall i, node i -> matched (c_replication d) i = matched (c_replication c) i;
  beat_out : q = set_out_sends o (out_sends q);
  beat_requests : forall trace, live_requests c trace ->
    exists sent, out_sends q = out_sends o ++ sent /\ live_requests d (sent ++ trace)
}.

Lemma more_trace c l r : live_requests c l -> incl l r -> live_requests c r.
Proof.
  intros L Inc i j I J. specialize (L _ _ I J). cbn zeta in *.
  destruct L as [A [B [C [m [H Req]]]]]. split;[auto|]. split;[auto|]. split;[auto|].
  exists m. split;[now apply Inc|auto].
Qed.

Lemma up_to_date_match c i : node i ->
  forall j, node j -> matched (c_replication (restart_peer c i)) j = matched (c_replication c) j.
Proof.
  intros A j J. unfold restart_peer,matched. cbn [c_replication set_c_replication].
  destruct (heartbeat_edit (c_replication c) i A) as [_ _ _ P Q].
  destruct (Nat.eq_dec j i) as [->|Other].
  - rewrite P. unfold heartbeat_peer. destruct (stalled _ _);reflexivity.
  - now rewrite Q.
Qed.

Lemma pulse_one c o i :
  retained c -> rep_ok (c_replication c) -> pipeline c -> node i ->
  check_beat (c,o) i /\
  let '(d,q) := beat_one (c,o) i in pulse_post c o [i] d q.
Proof.
  intros R W P A. unfold check_beat,beat_one. cbn beta iota zeta.
  destruct (ReplicateHeartbeat _ _ o R W P A) as [Def Post].
  destruct (src_core_replicate c i true o) as [d q].
  destruct Post as [Move [Match [[u [Sent Extra]] Order]]].
  set (b := restart_peer c i) in *.
  set (ms := packets b (c_serial b) [i]) in *.
  pose proof Sent as Wire. destruct Sent as [Frame Valid Depth Serial Out Same Absent Old New].
  split;[split;[auto|destruct (need_probe _ _);exact I]|].
  replace (if need_probe d i then (d, send q (read_probe d i)) else (d, q))
    with (d,retry_probe d i q) by (unfold retry_probe;destruct (need_probe d i);reflexivity).
  constructor.
  - rewrite Extra. eapply (beat_more _ _ _ _ d u);[exact Move|exact Match|exact Wire|constructor].
  - rewrite Frame. reflexivity.
  - pose proof (packet_count b (c_serial b) [i]) as Limit. fold ms in Limit.
    change (c_serial b) with (c_serial c) in Serial. lia.
  - exact Valid.
  - exact Order.
  - intros j J. rewrite Same by auto. exact (up_to_date_match c i A j J).
  - unfold retry_probe,send. rewrite Extra. unfold send. rewrite Out.
    destruct (need_probe d i),(idle_heartbeat b i);reflexivity.
  - intros trace H.
    assert (B : retained b) by (now apply (same_storage c)).
    pose proof (PacketsSource b _ _ _ trace [i] B (move_valid _ _ _ _ Move)
      (transition_history _ _ _ _ H Move) Wire) as Updated. fold ms in Updated.
    unfold retry_probe. rewrite Extra,Out.
    destruct (need_probe d i),(idle_heartbeat b i);unfold send;
      cbn [out_sends set_out_sends];rewrite <-?app_assoc.
    all: eexists;split;[reflexivity|];eapply more_trace;[exact Updated|].
    all: unfold incl;intros m M;repeat rewrite in_app_iff in *;tauto.
Qed.
Lemma pulse_cons c o i d q ns z r :
  pulse_post c o [i] d q -> pulse_post d q ns z r -> pulse_post c o (i::ns) z r.
Proof.
  intros [Path Frame Serial Valid Order Same Out Trace] [Tail E Limit W P Match End H].
  constructor.
  - inversion Path as [|? ? ? ? ? u ? ? b v Move M Sent Next];subst.
    inversion Next;subst. eapply beat_more;eauto.
  - rewrite E,Frame. reflexivity.
  - cbn [length] in *. lia.
  - exact W.
  - exact P.
  - intros. rewrite Match,Same by auto. reflexivity.
  - rewrite End,Out. reflexivity.
  - intros l L. destruct (Trace _ L) as [ms [S Old]].
    destruct (H _ Old) as [more [F New]].
    exists (ms ++ more). split;[now rewrite F,S,app_assoc|].
    eapply more_trace;[exact New|].
    unfold incl;intros m Mem;repeat rewrite in_app_iff in *;tauto.
Qed.

Lemma pulse_all c o ns :
  retained c -> rep_ok (c_replication c) -> pipeline c -> Forall node ns ->
  fold_safe beat_one check_beat ns (c,o) /\
  let '(d,q) := fold_left beat_one ns (c,o) in pulse_post c o ns d q.
Proof.
  revert c o. induction ns as [|i ns IH]; intros c o R W P A.
  - split;[exact I|]. constructor;auto;try reflexivity.
    + constructor.
    + split;lia.
    + intros. exists []. now rewrite app_nil_r.
  - inversion A;subst.
    destruct (pulse_one c o i R W P H1) as [Def Post].
    cbn [fold_safe fold_left].
    destruct (beat_one (c,o) i) as [d q].
    assert (Log : retained d) by (rewrite (beat_frame _ _ _ _ _ Post);now apply retained_flights).
    destruct (IH d q Log (beat_window _ _ _ _ _ Post) (beat_pipe _ _ _ _ _ Post)
      H2) as [Checks Last].
    split;[now split|]. destruct (fold_left beat_one ns (d,q)) as [z r].
    exact (pulse_cons _ _ _ _ _ _ _ _ Post Last).
Qed.

Theorem PulseSource c o :
  c_state c <= phase_failed -> retained c -> quorum_ok (c_config c) ->
  open_gate c -> term c < log_limit ->
  (c_state c = phase_leader -> rep_ok (c_replication c) /\ pipeline c /\
    word (chg_target (c_change c))) ->
  req_core_handle_pulse c tt o /\
  let '(d,q,s) := src_core_handle_pulse c tt o in
  match c_state c with
  | 0 => (d,q,s) = (c,o,status_not_leader)
  | 1 | 2 => (d,q,s) = (c,election_mail c o,status_ok)
  | 3 => pulse_post c o (recipients c) d q /\ s = status_ok
  | _ => (d,q,s) = (c,o,status_failed)
  end.
Proof.
  intros Role R Q G Top Leader.
  destruct (SolicitationSource c o R Q G Top) as [Def [Send _]].
  unfold req_core_handle_pulse,src_core_handle_pulse.
  destruct (c_state c) as [|[|[|[|[|x]]]]];try (unfold phase_failed in Role;lia);
    try (split;[exact I|reflexivity]);try (rewrite Send;split;[exact Def|reflexivity]).
  destruct (Leader eq_refl) as [W [P Target]].
  pose proof (target_width c Q Target) as Mask.
  destruct (RecipientsSource _ Mask) as [_ [_ [Valid _]]].
  destruct (pulse_all c o (recipients c) R W P (proj2 (Forall_forall _ _) Valid)) as [Safe Post].
  split;[split;[exact Mask|exact Safe]|].
  change (fold_left _ _ _) with (fold_left beat_one (recipients c) (c,o)).
  destruct (fold_left beat_one (recipients c) (c,o)) as [d q]. now split.
Qed.

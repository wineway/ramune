Require Export Peer Release.
Require Import Cpp Masks Quorum Spec.
Local Opaque ids take_ids cpp_bit cpp_quorum.

Lemma one_issue c d e o :
  options_ok (c_opt c) -> retained c -> log_delta c [e] d ->
  open_gate d -> fresh_io o ->
  let k := c_last d in let w := new_write d operation_append k [e] in
  req_core_issue d operation_append k 1 o /\
  src_core_issue d operation_append k 1 o =
    ((if c_config_index d =? k then submit_write d w else mark d k 1), set_out_io o w) /\
  contents d k = e /\ metadata d k = empty_log_slot.
Proof.
  intros Opt R [D L O A H Old New] Open Fresh k w. cbn [length] in L.
  pose proof (batch_ok _ Opt). pose proof (live_range _ R).
  specialize (New 0 e eq_refl). rewrite Nat.add_0_r,<-L in New.
  destruct (IssueSource d operation_append (c_last d) 1 o D Open Fresh
    (or_introl eq_refl) ltac:(lia) ltac:(lia) eq_refl ltac:(rewrite O;lia)) as [Safe Write].
  cbn beta zeta delta [seq map] iota in Write. rewrite (proj1 New) in Write.
  split;[exact Safe|]. split;[|exact New]. fold k in Write. rewrite Write. unfold exclusive.
  destruct (Nat.eqb_spec (c_config_index d) k) as [Eq|Ne].
  - rewrite Eq, Nat.leb_refl, (proj2 (Nat.ltb_lt k (k+1)) ltac:(lia)). reflexivity.
  - assert (E : (k <=? c_config_index d) && (c_config_index d <? k+1) = false).
    { apply andb_false_iff. rewrite Nat.leb_gt,Nat.ltb_ge. lia. }
    rewrite E. reflexivity.
Qed.

Definition elect_mask c := minus_mask (voters (c_config c)) (cpp_bit (opt_self (c_opt c))).
Definition election_window c :=
  src_replication_window_begin_term (c_replication c) (elect_mask c) (mk_log_index (c_last c)).
Definition lead c :=
  set_c_replication (set_c_leader (set_c_state c phase_leader) (opt_self (c_opt c))) (election_window c).
Definition noop c := mk_entry (term c) kind_noop empty_configuration [].
Definition inaugural c := append_one (lead c) (noop c).
Definition elected c := mark (inaugural c) (c_last (inaugural c)) 1.
Definition election_io c o :=
  set_out_io o (new_write c operation_append (S (c_last c)) [noop c]).
Definition election_packets c := packets (elected c) (S (c_serial c)) (recipients c).

Record candidate_ready c : Prop := {
  candidate_send : sendable c;
  candidate_space : fits c 1;
  candidate_phase : c_state c = phase_candidate;
  candidate_idle : src_core_writing c = false
}.

Lemma idle_gate c : src_core_writing c = false -> open_gate c.
Proof.
  unfold src_core_writing,src_write_barrier_blocked,open_gate.
  rewrite orb_false_iff,negb_false_iff,Nat.eqb_eq. tauto.
Qed.

Lemma inaugural_write c o :
  candidate_ready c -> fresh_io o ->
  let a := inaugural c in
  req_core_append_entry (lead c) (noop c) /\ log_delta (lead c) [noop c] a /\
  req_core_issue a operation_append (c_last a) 1 o /\
  src_core_issue a operation_append (c_last a) 1 o = (elected c,election_io c o) /\
  retained (elected c) /\
  metadata (elected c) (S (c_last c)) = mk_log_slot (S (c_serial c)) 1 false 0 0 0 /\
  contents (elected c) (S (c_last c)) = noop c.
Proof.
  intros [[Opt R W C G Cache D] Fit Phase Idle] F a.
  assert (L : retained (lead c)) by (destruct R as [A B E H I J];constructor;[exact A|exact B|exact E|exact H|exact I|exact J]).
  destruct (append_result (lead c) (noop c) L Fit ltac:(unfold bounded;cbn;lia)) as [App Delta].
  change (log_delta (lead c) [noop c] a) in Delta.
  destruct (one_issue (lead c) a (noop c) o Opt L Delta (idle_gate c Idle) F)
    as [Def [Effect [V M]]].
  assert (Ne : (c_config_index a =? c_last a) = false).
  { apply Nat.eqb_neq. change (c_config_index c <> S (c_last c)). lia. }
  rewrite Ne in Effect.
  pose proof (live_range _ R).
  destruct (OrdinaryTicket a (c_last a) 1 (delta_retained _ _ _ Delta)
     ltac:(change (src_core_start c < S (c_last c) <= S (c_last c));lia) M)
    as [Ret [_ [_ [_ [_ [Slot [Same _]]]]]]].
  split;[exact App|]. split;[exact Delta|]. split;[exact Def|]. split;[exact Effect|].
  split;[exact Ret|]. split;[exact Slot|]. exact (eq_trans (Same _) V).
Qed.
Theorem WinSource c o :
  candidate_ready c -> fresh_io o ->
  req_core_win c o /\
  let '(d,q) := src_core_win c o in
  transmitted (elected c) (election_io c o) (election_packets c) d q /\
  c_state d = phase_leader /\ c_leader d = opt_self (c_opt c) /\
  c_last d = S (c_last c) /\ c_durable d = c_durable c /\
  contents d (S (c_last c)) = noop c /\
  (forall i, node i -> matched (c_replication d) i = 0) /\
  out_io q = new_write c operation_append (S (c_last c)) [noop c].
Proof.
  intros Ready Fresh.
  destruct (inaugural_write _ _ Ready Fresh) as [App [Delta [Def [Issue [Log [Slot Value]]]]]].
  destruct Ready as [[Opt R W C G Cache D] Fit Phase Idle].
  destruct (BeginTermSource (c_replication c) (elect_mask c) (c_last c) W
    (minus_word _ _ (voters_word _ C)) (Nat.lt_le_incl _ _ (top_range _ R)))
    as [Init [Window Empty]].
  destruct (BroadcastSource (elected c) (election_io c o) Log Window C G) as [Fan Post].
  change (transmitted (elected c) (election_io c o) (election_packets c)) with
    (transmitted (elected c) (election_io c o) (packets (elected c)
      (c_serial (elected c)) (recipients (elected c)))).
  unfold req_core_win,src_core_win. cbn beta zeta.
  change (set_c_replication _ _) with (lead c).
  fold (noop c).
  change (src_core_append_entry (lead c) _) with (inaugural c).
  rewrite Issue. destruct (src_core_broadcast (elected c) (election_io c o)) as [d q].
  split.
  - split;[intro;exact I|]. split;[rewrite Phase,Idle;reflexivity|].
    split;[exact Init|]. split;[exact App|]. now split.
  - split;[exact Post|]. destruct Post as [Frame _ _ _ Out Match _ _ _].
    split;[rewrite Frame;reflexivity|]. split;[rewrite Frame;reflexivity|].
    split;[rewrite Frame;reflexivity|]. split;[rewrite Frame;reflexivity|].
    split;[rewrite Frame;exact Value|]. split;[|rewrite Out;reflexivity].
    intros i I. rewrite Match by auto.
    change (peer_match (peer (election_window c) i) = 0).
    specialize (Empty i I). unfold election_window. rewrite Empty.
    destruct (in_dec _ _ _);reflexivity.
Qed.
Lemma votes_ready c i : candidate_ready c -> candidate_ready (add_vote c i).
Proof.
  intros [[Opt R W C G Cache D] Fit Phase Idle].
  constructor;[|exact Fit|exact Phase|exact Idle].
  constructor;[exact Opt| |exact W|exact C|exact G|exact Cache|exact D].
  destruct R as [A B E H I J]. constructor; [exact A|exact B|exact E|exact H|exact I|exact J].
Qed.

Definition decided c :=
  Quorum (family (c_config c)) (ids (c_votes c)).
Definition count_result c i o :=
  let d := add_vote c i in
  if decided d then src_core_win d o
  else (d, if i =? opt_self (c_opt c) then election_mail d o else o).

Theorem CountVoteSource c i o : candidate_ready c -> word (c_votes c) ->
  term c < log_limit -> fresh_io o ->
  req_core_count_vote c i o /\ src_core_count_vote c i o = count_result c i o.
Proof.
  intros Ready Width Top Fresh.
  pose proof (votes_ready c i Ready) as F.
  pose proof (candidate_send _ F) as S.
  destruct Ready as [T _ Role Idle].
  pose proof (idle_gate _ Idle) as Open.
  assert (Eq : won (add_vote c i) = decided (add_vote c i)).
  { apply eq_true_iff_eq. exact (count_quorum _ i (send_voters _ T) Width). }
  unfold req_core_count_vote,src_core_count_vote,count_result. cbn beta zeta.
  fold (add_vote c i) (won (add_vote c i)).
  rewrite Role. unfold src_write_barrier_blocked, open_gate in *.
  rewrite Open, Eq. cbn [phase_candidate gate_phase_open Nat.eqb negb andb].
  destruct (decided (add_vote c i)).
  - split;[split;[intro;exact I|split;[reflexivity|apply WinSource;auto]]|].
    now destruct (src_core_win (add_vote c i) o).
  - change (c_opt (add_vote c i)) with (c_opt c). destruct (i =? opt_self (c_opt c)).
    + destruct (SolicitationSource _ o (send_log _ S) (send_voters _ S) Open Top)
        as [Def [Send _]]. rewrite Send. split;[split;[intro;exact I|now split]|reflexivity].
    + split;[split;[intro;exact I|now split]|reflexivity].
Qed.

Theorem SelfBallotReleased c o :
  closed_gate c -> pending_or_empty (c_barrier c) -> io_type (active_write c) = operation_hard ->
  candidate_ready (reopen c) -> c_votes c = 0%N -> term c < log_limit -> fresh_io o ->
  req_core_release_barrier c o /\
  src_core_release_barrier c o =
    count_result (reopen c) (opt_self (c_opt c)) (unblocked c o).
Proof.
  intros Closed Pending TypeOf Ready Votes Top F.
  assert (W : word (c_votes (reopen c))).
  { change (word (c_votes c)). rewrite Votes. reflexivity. }
  assert (Free : fresh_io (unblocked c o)).
  { unfold unblocked,release_out. destruct (truth _);exact F. }
  destruct (CountVoteSource _ (opt_self (c_opt c)) _ Ready W Top Free) as [Def Result].
  destruct (HardRelease c o Closed Pending TypeOf (fun _ => Def)) as [R E].
  split;[exact R|]. rewrite E. unfold ballot_release.
  change (c_state c) with (c_state (reopen c)).
  rewrite (candidate_phase _ Ready),Nat.eqb_refl. exact Result.
Qed.

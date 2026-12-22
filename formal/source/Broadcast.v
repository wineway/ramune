Require Export Replicate.
Require Import Quorum Cpp Masks.

Definition targets c :=
  N.lor (cpp_all (cfg_voters (c_config c)) (cfg_next (c_config c))) (chg_target (c_change c)).
Definition recipient_mask c := N.land (targets c) (N.lnot (cpp_bit (opt_self (c_opt c))) 64).
Definition recipients c := take_ids (recipient_mask c).

Lemma mask_width m : word m <-> (N.log2 m < 64)%N.
Proof.
  destruct (N.eq_dec m 0) as [->|H].
  - split; intros; reflexivity.
  - apply N.log2_lt_pow2. lia.
Qed.

Lemma union_word a b : word a -> word b -> word (N.lor a b).
Proof. rewrite !mask_width, N.log2_lor. lia. Qed.

Lemma target_width c : quorum_ok (c_config c) -> word (chg_target (c_change c)) ->
  word (recipient_mask c).
Proof.
  intros [V [_ Next]] Learners. unfold recipient_mask.
  eapply N.le_lt_trans; [apply N.land_le_l|].
  apply union_word; [apply union_word|]; auto.
Qed.

Lemma take_spec m : word m ->
  NoDup (take_ids m) /\ length (take_ids m) <= 64 /\
  (forall i, In i (take_ids m) <-> In i (ids m)).
Proof.
  intro W. destruct (EachSource _ W) as [vs [E [Unique [Size [Members P]]]]].
  unfold take_ids. rewrite E. cbn [or_default]. split; auto. split; auto.
  intro i. now rewrite Members, ids_spec.
Qed.

Local Opaque ids take_ids.

Theorem RecipientsSource c : word (recipient_mask c) ->
  NoDup (recipients c) /\ length (recipients c) <= 64 /\
  (forall i, In i (recipients c) -> node i) /\
  (forall i, In i (recipients c) <->
    (In i (ids (cfg_voters (c_config c))) \/ In i (ids (cfg_next (c_config c))) \/
     In i (ids (chg_target (c_change c)))) /\ i <> opt_self (c_opt c)).
Proof.
  intro W. unfold recipients. destruct (take_spec _ W) as [ND [Size InMask]].
  split; [auto|]. split; [auto|]. split.
  - intros i H. rewrite InMask, ids_spec in H. tauto.
  - intro i. rewrite InMask. fold (cpp_all (cfg_voters (c_config c)) (cfg_next (c_config c))).
    assert (T : In i (ids (targets c)) <->
        In i (ids (cfg_voters (c_config c))) \/ In i (ids (cfg_next (c_config c))) \/
        In i (ids (chg_target (c_change c)))).
    { unfold targets, cpp_all. rewrite !union_ids, or_assoc. reflexivity. }
    rewrite <- T, !ids_spec. unfold recipient_mask, selected. rewrite N.land_spec.
    destruct (le_dec 1 i), (le_dec i 64); try (unfold node; intuition lia).
    rewrite N.lnot_spec_low by lia. rewrite andb_true_iff, negb_true_iff.
    pose proof (proj2 (proj2 (BitSource (opt_self (c_opt c)))) i) as B.
    rewrite ids_spec in B. unfold selected in B.
    destruct (N.testbit (cpp_bit (opt_self (c_opt c))) (N.of_nat (i-1)));
      unfold node in *; intuition (try discriminate;lia).
Qed.

Fixpoint packets (c : core_t) (seq : nat) (ids : list nat) :=
  match ids with
  | [] => []
  | i::tail =>
    if ready_to_send c i then outgoing c i (S seq) :: packets c (S seq) tail
    else packets c seq tail
  end.

Lemma packet_targets c s ns :
  map msg_to (packets c s ns) = filter (ready_to_send c) ns.
Proof.
  revert s. induction ns as [|i ns IH]; [reflexivity|].
  intro s. cbn [filter packets]. destruct (ready_to_send c i); auto.
  cbn [map]. f_equal; [exact (proj1 (outgoing_fields c i (S s)))|apply IH].
Qed.

Lemma packet_target c s ids m :
  In m (packets c s ids) -> In (msg_to m) ids /\ ready_to_send c (msg_to m) = true.
Proof.
  intro H. apply (in_map msg_to) in H. rewrite packet_targets, filter_In in H. exact H.
Qed.

Lemma packet_order c s ns j m : nth_error (packets c s ns) j = Some m ->
  msg_seq m = s + 1 + j /\ m = outgoing c (msg_to m) (msg_seq m).
Proof.
  revert s j. induction ns as [|i ns IH]; intros s j E.
  - destruct j; discriminate.
  - cbn [packets] in E. destruct (ready_to_send c i).
    + destruct j.
      * injection E as <-. destruct (outgoing_fields c i (S s)) as [To [Seq _]].
        rewrite To, Seq. split; [lia|reflexivity].
      * destruct (IH (S s) j E). split; [lia|auto].
    + exact (IH s j E).
Qed.

Lemma packet_count c s ns : length (packets c s ns) <= length ns.
Proof. rewrite <- (length_map msg_to), packet_targets. apply filter_length_le. Qed.

Lemma same_packets c serial w ns n :
  rep_depth w = rep_depth (c_replication c) ->
  (forall j, In j ns -> peer w j = peer (c_replication c) j) ->
  packets (with_flights c serial w) n ns = packets c n ns.
Proof.
  intro D. revert n. induction ns as [|i ns IH]; intros n P; auto.
  assert (Ready : ready_to_send (with_flights c serial w) i = ready_to_send c i).
  { unfold ready_to_send, src_replication_window_can_send. cbn [with_flights set_c_replication
      set_c_serial c_replication c_last]. fold (peer w i) (peer (c_replication c) i).
    now rewrite D, (P i (or_introl eq_refl)). }
  assert (Out : outgoing (with_flights c serial w) i (S n) = outgoing c i (S n)).
  { unfold outgoing, send_next, cursor. cbn [with_flights set_c_replication c_replication].
    rewrite (P i (or_introl eq_refl)). reflexivity. }
  cbn [packets]. rewrite Ready, Out. destruct (ready_to_send c i);
    rewrite IH by (intros; apply P; now right); reflexivity.
Qed.

Definition fan_step := fun '(c, o) i => let '(d, q) := src_core_replicate c i false o in (d, q).
Definition fan_safe := fun '(c, o) i => req_core_replicate c i false o.

(* The old window still justifies all pre-existing requests. Each newly
   recorded sequence is tied to one emitted packet and its exact endpoint. *)
Record transmitted c o (ms : list message_t) d q : Prop := {
  wire_frame : d = with_flights c (c_serial d) (c_replication d);
  wire_ready : rep_ok (c_replication d);
  wire_depth : rep_depth (c_replication d) = rep_depth (c_replication c);
  wire_serial : c_serial d = c_serial c + length ms;
  wire_out : q = set_out_sends o (out_sends o ++ ms);
  wire_matches : forall j, node j -> matched (c_replication d) j = matched (c_replication c) j;
  wire_absent : forall j, node j -> ~ In j (map msg_to ms) ->
     peer (c_replication d) j = peer (c_replication c) j;
  wire_old : forall j a, node j -> a < inflight_count (c_replication c) j ->
     packet_at (c_replication d) j a = packet_at (c_replication c) j a;
  wire_new : forall m, In m ms ->
     let j := msg_to m in
     let w := c_replication c in
     peer (c_replication d) j = advanced_peer (peer w j) (endpoint m) /\
     packet_at (c_replication d) j (inflight_count w j) =
       mk_flight (msg_seq m) (cursor w j) (endpoint m)
}.

Lemma send_prepend c o i ns d q :
  retained c -> rep_ok (c_replication c) -> node i -> ~In i ns ->
  (forall j, In j ns -> node j) -> ready_to_send c i = true ->
  let m := outgoing c i (S (c_serial c)) in
  let b := emitted c i in
  let tail := packets c (S (c_serial c)) ns in
  transmitted b (set_out_sends o (out_sends o ++ [m])) tail d q ->
  transmitted c o (m::tail) d q.
Proof.
  intros R W I Absent Valid Ready m b tail
    [Frame ValidD Depth Serial Out Match AbsentD Old New].
  pose proof (proj1 (ready_bounds _ _ W I Ready)) as Room.
  assert (K : endpoint m < log_limit).
  { pose proof (endpoint_bound _ _ (S (c_serial c)) R W I Ready).
    pose proof (top_range _ R). unfold m. lia. }
  pose proof (WindowSent _ _ (S (c_serial c)) _ W I Room K)
    as [_ [ValidB [Next [Count [Packet [Matches [Other Kept]]]]]]].
  destruct (outgoing_fields c i (S (c_serial c))) as [To [Seq _]].
  fold m in To, Seq. change (inflight_count (c_replication b) i = S (inflight_count (c_replication c) i)) in Count.
  assert (No : ~ In i (map msg_to tail)).
  { unfold tail. rewrite packet_targets, filter_In. tauto. }
  assert (Different : forall j, node j -> j <> i ->
            peer (c_replication b) j = peer (c_replication c) j) by exact Other.
  constructor.
  - exact Frame.
  - exact ValidD.
  - exact Depth.
  - cbn [length]. change (c_serial d = S (c_serial c) + length tail) in Serial. lia.
  - rewrite Out. cbn [out_sends set_out_sends]. rewrite <- app_assoc. reflexivity.
  - intros j J. rewrite Match by auto. exact (Matches j J).
  - intros j J Missing. cbn [map] in Missing.
    apply Decidable.not_or in Missing as [Diff H].
    rewrite AbsentD by auto. apply Different; auto. congruence.
  - intros j a J A. rewrite Old.
    + exact (Kept j a J A).
    + exact J.
    + destruct (Nat.eq_dec j i) as [->|D]; [lia|].
      unfold inflight_count. now rewrite Different.
  - intros x [<-|Present]; cbn zeta.
    + rewrite To, Seq. rewrite AbsentD by auto.
      split; [apply sent_peer|]. rewrite Old by (auto;lia). exact Packet.
    + pose proof (proj1 (packet_target c (S (c_serial c)) ns x Present)) as InNs.
      pose proof (Different (msg_to x) (Valid _ InNs) ltac:(congruence)) as Same.
      specialize (New _ Present). cbn zeta in New. unfold cursor, inflight_count in *.
      now rewrite Same in New.
Qed.

Lemma send_fold ns c o : NoDup ns -> (forall i, In i ns -> node i) ->
  retained c -> rep_ok (c_replication c) ->
  fold_safe fan_step fan_safe ns (c,o) /\
  let '(d,q) := fold_left fan_step ns (c,o) in transmitted c o (packets c (c_serial c) ns) d q.
Proof.
  revert c o. induction ns as [|i ns IH]; intros c o ND Valid R W.
  - split; [exact I|]. cbn [fold_left packets]. constructor; [reflexivity|exact W|reflexivity| | | | | |].
    + now rewrite Nat.add_0_r.
    + rewrite app_nil_r. destruct o. reflexivity.
    + intros; reflexivity.
    + intros; reflexivity.
    + intros; reflexivity.
    + intros m NoneIn. contradiction.
  - inversion ND as [|? ? Absent Unique]; subst.
    assert (Id : node i) by (apply Valid; now left).
    assert (Peers : forall j, In j ns -> node j) by (intros; apply Valid; now right).
    destruct (ReplicateSource c i o R W Id) as [Def Step].
    assert (Head : fan_step (c,o) i = send_one c i o).
    { unfold fan_step. rewrite Step. destruct (send_one c i o); reflexivity. }
    cbn [fold_safe fold_left]. rewrite Head.
    unfold send_one. cbn [packets]. destruct (ready_to_send c i) eqn:Send.
    + pose proof (proj1 (ready_bounds _ _ W Id Send)) as Room.
      set (m := outgoing c i (S (c_serial c))).
      set (b := emitted c i). set (u := set_out_sends o (out_sends o ++ [m])).
      assert (R' : retained b) by (apply retained_flights; auto).
      assert (W' : rep_ok (c_replication b)) by (apply send_valid; auto).
      destruct (IH b u Unique Peers R' W') as [Safe History].
      split; [now split|]. destruct (fold_left fan_step ns (b,u)) as [d q].
      apply (send_prepend c o i ns d q R W Id Absent Peers Send).
      assert (Same : packets b (c_serial b) ns = packets c (S (c_serial c)) ns).
      { unfold b, emitted. apply same_packets; [reflexivity|].
        intros j J. apply sent_other; [auto|auto|congruence]. }
      now rewrite Same in History.
    + destruct (IH c o Unique Peers R W) as [Safe Post].
      split; [now split|exact Post].
Qed.

Theorem BroadcastSource c o : retained c -> rep_ok (c_replication c) ->
  quorum_ok (c_config c) -> word (chg_target (c_change c)) ->
  req_core_broadcast c o /\
  let '(d,q) := src_core_broadcast c o in
  transmitted c o (packets c (c_serial c) (recipients c)) d q.
Proof.
  intros R W C G. pose proof (target_width c C G) as B.
  destruct (RecipientsSource _ B) as [ND [_ [Valid _]]].
  destruct (send_fold _ c o ND Valid R W) as [Def Post].
  split; [split; [exact B|exact Def]|].
  unfold src_core_broadcast. fold fan_step. fold (targets c). fold (recipient_mask c). fold (recipients c).
  destruct (fold_left fan_step (recipients c) (c,o)). exact Post.
Qed.

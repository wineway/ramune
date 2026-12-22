Require Export NoHole.

(* The abstract serial numbers exclusive submissions across boots. It is
   intentionally independent of the implementation's packet sequence. *)
Fixpoint serial_of (xs : list ticket_t) t :=
  match xs with
  | [] => 0
  | x::rest => if ticket_eq x t then S (length rest) else serial_of rest t
  end.

Lemma serial_bound xs t : serial_of xs t <= length xs.
Proof.
  induction xs; [apply le_n|]. cbn [serial_of length]. destruct (ticket_eq a t);lia.
Qed.

Lemma serial_live xs t : 0 < serial_of xs t <-> In t xs.
Proof.
  induction xs; [cbn;intuition lia|]. cbn [serial_of In].
  destruct (ticket_eq a t) eqn:E.
  - apply ticket_equal in E. intuition lia.
  - rewrite IHxs. assert (a <> t) by (rewrite <- ticket_equal,E;discriminate). tauto.
Qed.

Theorem AbstractIdentity xs x y : In x xs ->
  (serial_of xs x = serial_of xs y <-> x = y).
Proof.
  intro Live. split;[|congruence].
  induction xs as [|t xs IH];[contradiction|].
  cbn [serial_of]. destruct (ticket_eq t x) eqn:X, (ticket_eq t y) eqn:Y.
  - apply ticket_equal in X,Y. congruence.
  - pose proof (serial_bound xs y);lia.
  - pose proof (serial_bound xs x);lia.
  - apply IH. destruct Live as [->|Old];auto. rewrite (proj2 (ticket_equal _ _) eq_refl) in X.
    discriminate.
Qed.

Theorem AbstractSubmit t xs : ~In t xs ->
  serial_of (t::xs) t = S (length xs) /\
  forall k, In k xs -> serial_of (t::xs) k = serial_of xs k.
Proof.
  intro Fresh. cbn [serial_of]. rewrite (proj2 (ticket_equal _ _) eq_refl).
  split;auto. intros k K. destruct (ticket_eq t k) eqn:E;auto.
  apply ticket_equal in E. congruence.
Qed.

Theorem AbstractMatch b xs t :
  In (io_id (gate_request b)) xs ->
  src_write_barrier_matches b t =
    WriteGate_Matches (gate_state b) (serial_of xs (io_id (gate_request b))) (serial_of xs t).
Proof.
  intro Live. apply eq_true_iff_eq.
  unfold src_write_barrier_matches, WriteGate_Matches.
  rewrite (Nat.eqb_sym (serial_of xs t)), !andb_true_iff,!Nat.eqb_eq,ticket_equal.
  rewrite (AbstractIdentity _ _ _ Live). reflexivity.
Qed.

Definition hard_write c := new_write c operation_hard 0 [].
Definition submit_hard c o := (submit_write c (hard_write c),set_out_io o (hard_write c)).
Definition closed_gate c := gate_state (c_barrier c) = WriteGate_Submitted.
Definition draining c := gate_state (c_barrier c) = WriteGate_Draining.

Theorem AdvanceSubmitted choose c o : closed_gate c ->
  req_core_advance choose c o /\ src_core_advance choose c o = (c,o).
Proof.
  intro H. unfold closed_gate in H.
  unfold req_core_advance,src_core_advance,src_write_barrier_state. rewrite H.
  split;[split;exact I|reflexivity].
Qed.

Theorem AdvanceDraining choose c o :
  draining c ->
  req_core_advance choose c o /\
  src_core_advance choose c o =
    if c_last c =? c_durable c then submit_hard c o else (c,o).
Proof.
  intro H. unfold draining in H.
  unfold req_core_advance,src_core_advance,src_write_barrier_state. rewrite H.
  cbn [WriteGate_Draining]. destruct (Nat.eqb_spec (c_last c) (c_durable c)).
  - split; [|reflexivity]. split; [exact I|].
    pose proof (SubmitSource (c_barrier c) (hard_write c) 0 ltac:(rewrite H;reflexivity)
      ltac:(discriminate) ltac:(rewrite H;split;intro;reflexivity)) as S. exact (proj1 S).
  - split;[split;exact I|reflexivity].
Qed.

Theorem PendingGrant choose c o :
  draining c -> c_last c = c_durable c ->
  let '(d,q) := src_core_advance choose c o in
  closed_gate d /\ gate_reply (c_barrier d) = gate_reply (c_barrier c) /\
  out_sends q = out_sends o /\ out_io q = hard_write c /\
  io_state (gate_request (c_barrier d)) = c_hard c /\
  io_id (gate_request (c_barrier d)) = fresh_ticket c 0.
Proof.
  intros Mode Drained. rewrite (proj2 (AdvanceDraining choose _ o Mode)).
  rewrite Drained,Nat.eqb_refl. repeat split;reflexivity.
Qed.

Theorem StaleWhileSubmitted choose c t ok o :
  closed_gate c -> stopped c = false ->
  tkt_incarnation t <> opt_incarnation (c_opt c) ->
  let e := OnPersisted (mk_persisted t ok) in
  step_ok choose c e o /\ step choose c e o = (c,empty_effects,status_invalid).
Proof.
  intros Mode Live Other e. destruct (StaleGeneration _ _ ok empty_effects Other) as [Def Result].
  destruct (AdvanceSubmitted choose _ empty_effects Mode) as [Safe Advance].
  destruct (RunStep choose c e o c empty_effects status_invalid Live eq_refl
     Def Result (fun _ => Safe)) as [Check E]. rewrite E. unfold finish. now rewrite Live,Advance.
Qed.

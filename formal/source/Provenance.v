Require Export LocalFrame.
Local Opaque ids Quorum.

(* Concrete records have no logical time or historical witnesses. The
   placement of the cut is significant. A single continuation can commit
   a joint entry and append the final entry before returning to its caller. *)
Record read_id := read_at {
  reading_as : key;
  requested_round : nat;
  requested_index : nat;
  requested_tip : nat
}.
Record commit_id := committed_at {
  deciding_as : key;
  decided_index : nat;
  decided_tip : nat;
  decided_by : list nat
}.

Definition source_offer c e status :=
  match e with
  | OnProposals p =>
      if status =? status_ok then
        Some (offer_at (key_here c) (c_last c) (proposal_values p))
      else None
  | _ => None
  end.

Lemma no_offer c e status : status <> status_ok -> source_offer c e status = None.
Proof. intro H. destruct e;try reflexivity. unfold source_offer. now rewrite (proj2 (Nat.eqb_neq _ _) H). Qed.

Definition source_query c e status :=
  match e with
  | OnReadRequest =>
      if status =? status_ok then
        Some (read_at (key_here c) (S (c_serial c)) (c_commit c) (c_last c))
      else None
  | _ => None
  end.
Definition source_decision choose c :=
  if (gate_state (c_barrier c) =? gate_phase_open) && (c_state c =? phase_leader) then
    let '(a, advanced) := src_core_advance_commit choose c in
    if advanced then
      Some (committed_at (key_here c) (c_commit a) (c_last c) (acknowledgers c (c_commit a)))
    else None
  else None.
Definition source_commit choose c e :=
  if stopped c || excluded c e then None
  else let '(b,r,status) := handle c e empty_effects in
       if stopped b then None else source_decision choose b.

Definition mark_id (p : nat * read_mark) :=
  read_at (caller_of (snd p)) (fst p) (position (proof_decision (snd p))) (shape_at (snd p)).
Definition verdict_id d := committed_at (custodian d) (position d) (ceiling_at d) (signers d).

Definition mark_change (s z : world) query :=
  match query with
  | None => invocations z = invocations s
  | Some id => exists tag m,
      invocations z = (tag,m)::invocations s /\ mark_id (tag,m) = id /\
      marked m = S (moment s)
  end.
Definition decision_change (s z : world) vote :=
  match vote with
  | None => decisions z = decisions s
  | Some id => exists d, decisions z = d::decisions s /\ verdict_id d = id /\
      moment s < decision_time d
  end.
Definition movement_record (s z : world) vote :=
  decision_change s z vote /\ invocations z = invocations s /\ no_new_data s z.

Lemma stationary_records s : movement_record s s None.
Proof. split;[reflexivity|split;[reflexivity|apply no_data_change]]. Qed.

Lemma no_query c e status : status <> status_ok -> source_query c e status = None.
Proof. intro H. destruct e;try reflexivity. unfold source_query. now rewrite (proj2 (Nat.eqb_neq _ _) H). Qed.

Lemma not_deciding choose c :
  (~open_gate c \/ c_state c <> phase_leader) -> source_decision choose c = None.
Proof.
  intros [Gate|Role];unfold source_decision.
  - now rewrite (proj2 (Nat.eqb_neq _ _) Gate).
  - now rewrite (proj2 (Nat.eqb_neq _ _) Role),andb_false_r.
Qed.

Lemma leader_deciding choose c :
  open_gate c -> c_state c = phase_leader ->
  source_decision choose c =
    if decides choose c then
      Some (committed_at (key_here c) (candidate choose c) (c_last c)
        (acknowledgers c (candidate choose c)))
    else None.
Proof.
  intros Open Leader. unfold source_decision. unfold open_gate in Open.
  rewrite Open,Leader,!Nat.eqb_refl. cbn [andb].
  unfold src_core_advance_commit,decides. cbn [idx_value].
  fold (candidate choose c).
  destruct (c_commit c =? c_last c);[reflexivity|].
  rewrite Nat.ltb_antisym. destruct (Nat.leb _ _);[reflexivity|].
  destruct (Nat.eqb _ _);reflexivity.
Qed.

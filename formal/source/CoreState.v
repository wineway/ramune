Require Export FinalAck.
Require Import Masks Cpp.
Local Opaque ids cpp_bit take_ids.

Definition known_gate c := open_gate c \/ draining c \/ closed_gate c.

Inductive submitted_kind c : Prop :=
| hard_kind : io_type (active_write c) = operation_hard -> submitted_kind c
| tail_kind : (io_type (active_write c) = operation_append \/
               io_type (active_write c) = operation_replace) ->
    0 < c_last c -> submitted_kind c
| install_kind s : io_type (active_write c) = operation_install ->
    io_checkpoint (active_write c) = Some s ->
    restorable c s (io_retain_suffix (active_write c)) ->
    c_state c = phase_follower -> submitted_kind c
| publish_kind s : io_type (active_write c) = operation_publish ->
    io_checkpoint (active_write c) = Some s -> checked_image c s = false ->
    submitted_kind c.

Record operable c : Prop := {
  state_options : options_ok (c_opt c);
  state_log : retained c;
  state_cursors : cursors c;
  state_cache : cache_ok c;
  state_index : c_config_index c <= c_last c;
  state_durable : src_core_start c <= c_durable c <= c_last c;
  state_quorum : quorum_ok (c_config c);
  state_window : rep_ok (c_replication c);
  state_votes : word (c_votes c);
  state_target : word (chg_target (c_change c));
  state_pending : word (pending_replies (c_read c));
  state_policy : target_ok c;
  state_pipeline : c_state c = phase_leader -> pipeline c;
  state_candidate : c_state c = phase_candidate ->
    c_durable c = c_last c /\ fits c 1;
  state_term : term c < log_limit;
  state_role : c_state c <= phase_failed;
  state_gate : known_gate c;
  state_empty : open_gate c -> msg_to (gate_reply (c_barrier c)) = 0;
  state_submitted : closed_gate c ->
    pending_or_empty (c_barrier c) /\ submitted_kind c;
  state_completion : completion_bounds c
}.

(* The extra bound on the end of an AppendEntries batch is supplied by
   an authentic sender. An invalid envelope does not have to satisfy it. *)
Definition input_range c e :=
  match e with
  | OnReconfigure change => word (change_voters change)
  | OnMessage m => envelope m (c_opt c) -> msg_type m = rpc_append ->
                      batch_end m < log_limit
  | _ => True
  end.

Lemma state_election c : operable c -> election_bounds c.
Proof. intro S. constructor;[exact (state_log _ S)|exact (state_cache _ S)|
  exact (state_cursors _ S)|exact (state_index _ S)|exact (proj2 (state_durable _ S))]. Qed.

Lemma state_delivery c : operable c -> deliverable c.
Proof. intro S. constructor;[exact (state_log _ S)|exact (state_cursors _ S)|
  exact (budget_ok _ (state_options _ S))]. Qed.

Lemma state_primary c : operable c -> c_state c = phase_leader -> leader_state c.
Proof.
  intros S L. constructor;[exact (state_options _ S)|exact (state_log _ S)|exact (state_cursors _ S)|
    exact (proj2 (state_durable _ S))|exact (state_window _ S)|exact (state_pipeline _ S L)|
    exact (state_quorum _ S)|exact (state_target _ S)|exact (state_policy _ S)|exact (state_pending _ S)].
Qed.

Lemma recipient_bound c : quorum_ok (c_config c) -> word (chg_target (c_change c)) ->
  length (recipients c) <= 64.
Proof. intros Q W. exact (proj1 (proj2 (take_spec _ (target_width _ Q W)))). Qed.
Lemma learner_bound c goal : word goal -> length (learners c goal) <= 64.
Proof. intro W. exact (proj1 (proj2 (take_spec _ (minus_word _ (cfg_voters (c_config c)) W)))). Qed.

Lemma state_send c : operable c -> sendable c.
Proof.
  intro S. constructor;[exact (state_options _ S)|exact (state_log _ S)|exact (state_window _ S)|
    exact (state_quorum _ S)|exact (state_target _ S)|exact (state_index _ S)|
    exact (proj2 (state_durable _ S))].
Qed.

Lemma state_active c : operable c -> stopped c = false -> c_state c < 4.
Proof.
  intros S Live. unfold stopped in Live. apply Nat.eqb_neq in Live.
  pose proof (state_role _ S). unfold phase_failed in *. lia.
Qed.

Lemma drive_leader c : open_gate c -> c_state c = phase_leader ->
  leader_state c -> driveable c.
Proof.
  apply is_leading.
Qed.

Lemma drive_state c : known_gate c -> c_state c < 4 -> deliverable c ->
  c_durable c <= c_last c ->
  (c_state c = phase_leader -> leader_state c) -> driveable c.
Proof.
  intros [Open|[Drain|Closed]] Role Ready D Lead.
  - destruct (Nat.eq_dec (c_state c) phase_leader) as [Leader|Other].
    + apply drive_leader;auto.
    + destruct (Nat.eq_dec (c_state c) phase_candidate) as [Candidate|Other'].
      * apply is_running;auto.
      * apply is_following;auto. unfold phase_leader,phase_candidate,phase_pre_candidate,phase_follower in *. lia.
  - apply is_draining;auto.
  - now apply is_waiting.
Qed.

Lemma drive_unchanged c : operable c -> stopped c = false -> driveable c.
Proof.
  intros S Live. apply drive_state;[exact (state_gate _ S)|now apply state_active|now apply state_delivery|
    exact (proj2 (state_durable _ S))|now apply state_primary].
Qed.

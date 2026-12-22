Require Export FlightHistory.

(* An author's election key is (entry.term, author). Compaction hides the
   original record bytes from C++, never from the history. *)
Record item := authored { author : nat; bytes : entry_t }.
Definition erase := map bytes.

Record disk := volume {
  fixed : hard_state_t;
  checkpoint : option snapshot_t;
  archived : list item;
  records : list item
}.
Definition on_disk v := archived v ++ records v.
Definition erase_disk v := mk_recovery (fixed v) (checkpoint v) (erase (records v)).
Definition disk_ok o v :=
  valid_image o (erase_disk v) /\
  root_matches o (checkpoint v) (erase (archived v)) /\
  Forall (fun x => node (author x)) (on_disk v) /\
  quorum_ok (fst (image_config o (erase_disk v))).

(* A batch can be issued, durable on media, and reported at three different
   events. The connected part of the volume may trail out-of-order writes. *)
Record wal := queue {
  media : disk;
  submitted : list write_t;
  stable_tickets : list ticket_t;
  completed : list ticket_t
}.
Definition clean v := queue v [] [] [].
Definition wal_submit w v := queue (media v) (w :: submitted v) (stable_tickets v) (completed v).
Definition issued v := map io_id (submitted v).

Definition active_id c i :=
  mk_ticket (opt_incarnation (c_opt c)) (slot_serial (metadata c i)) i.
Definition live_slot c i :=
  c_durable c < i <= c_last c /\ 0 < slot_length (metadata c i).
Definition live_write c id :=
  (gate_state (c_barrier c) = gate_phase_submitted /\ id = io_id (gate_request (c_barrier c))) \/
  (exists i, live_slot c i /\ id = active_id c i /\ slot_complete (metadata c i) = false).

Record wal_ok c v log : Prop := {
  wal_identity : NoDup (issued v);
  wal_bounded : forall id, In id (issued v) ->
    tkt_incarnation id = opt_incarnation (c_opt c) /\ 0 < tkt_serial id <= c_serial c;
  wal_submitted : incl (stable_tickets v) (issued v);
  wal_completed : incl (completed v) (stable_tickets v);
  wal_prefix : c_durable c <= length (on_disk (media v)) /\
    firstn (c_durable c) log = firstn (c_durable c) (on_disk (media v));
  wal_hard : open_gate c -> fixed (media v) = c_hard c;
  wal_exclusive : gate_state (c_barrier c) = gate_phase_submitted ->
    exists w, In w (submitted v) /\ set_io_batch w [] = gate_request (c_barrier c);
  wal_batches : forall i, live_slot c i ->
    let s := metadata c i in
    (i - 1) + slot_length s <= c_last c /\
    In (active_id c i) (issued v) /\
    (slot_complete s = true <-> In (active_id c i) (completed v))
}.

Record receipt := acknowledged {
  receipt_term : nat; receipt_from : nat; receipt_sequence : nat;
  receipt_position : nat; receipt_durable : nat
}.
Definition supports t i k a :=
  receipt_term a = t /\ receipt_from a = i /\ receipt_position a = k /\
  0 < receipt_sequence a /\ k <= receipt_durable a.

Record changes := catching {
  initiating_term : nat; initiating_target : N; original_goal : nat
}.
Record round := probing {
  round_term : nat; round_tag : nat; round_config : configuration_t; round_cut : nat
}.

Record history := evidence {
  hidden : list item;
  tail : list item;
  storage_state : wal;
  sent_requests : list message_t;
  acknowledgments : list receipt;
  changes_started : list changes;
  reads_started : list round
}.
Definition book h := hidden h ++ tail h.
Definition restart_history v := evidence (archived v) (records v) (clean v) [] [] [] [].
Definition read_key c :=
  probing (hard_term (c_hard c)) (pending_round (c_read c)) (c_config c)
    (pending_barrier (c_read c)).
Definition learning c goal :=
  catching (hard_term (c_hard c)) (chg_target (c_change c)) goal.
Definition read_history c h :=
  pending_round (c_read c) <> 0 -> In (read_key c) (reads_started h) /\
    pending_barrier (c_read c) <= c_commit c /\ pending_round (c_read c) <= c_serial c.
Definition change_history c h :=
  chg_target (c_change c) <> 0%N -> exists goal,
    In (learning c goal) (changes_started h) /\ 0 < goal <= c_last c /\
    (chg_through (c_change c) = 0 \/ chg_through (c_change c) = goal).
Definition match_history c h :=
  forall i, node i ->
    let k := matched (c_replication c) i in
    k = 0 \/ (k <= c_last c /\ exists a, In a (acknowledgments h) /\
     supports (hard_term (c_hard c)) i k a).

Record representation c h : Prop := {
  local_options : options_ok (c_opt c);
  local_ring : retained c;
  local_cursors : cursors c;
  local_durable : src_core_start c <= c_durable c <= c_last c;
  local_cache : cache_ok c;
  local_quorum : quorum_ok (c_config c);
  local_target : word (chg_target (c_change c));
  local_window : rep_ok (c_replication c);
  local_root : root_matches (c_opt c) (c_base c) (erase (hidden h));
  local_entries : erase (tail h) = suffix c;
  local_authors : Forall (fun x => node (author x)) (book h);
  local_wal : wal_ok c (storage_state h) (book h);
  local_sends : c_state c = phase_leader -> live_requests c (sent_requests h);
  local_matches : c_state c = phase_leader -> match_history c h;
  local_learners : change_history c h;
  local_read : read_history c h;
  local_idle : open_gate c -> c_resend c = false
}.

(* Logical safety projection. Timeouts do not occur in any of its fields.
   Each in-flight RPC has a sender, term and endpoint in the sent ledger.
   The cursor is exposed separately from the countable frontier. *)
Record abstract_core := projected_core {
  logical : list item;
  pending_vote : hard_state_t;
  stable_vote : hard_state_t;
  writes : ticket_t -> Prop;
  disk_arrivals : list ticket_t;
  notifications : list ticket_t;
  gate : nat;
  pending_reply : message_t;
  window : nat -> nat -> option flight_t;
  optimistic : nat -> nat;
  matched_prefix : nat -> nat;
  current : configuration_t * nat;
  previous : configuration_t * nat;
  learner_goals : list changes;
  read_round : option round;
  committed : nat;
  applying : option (nat * nat);
  applied : nat
}.

Definition abstract_of c h :=
  let w := c_replication c in let v := storage_state h in
  projected_core (book h) (c_hard c) (fixed (media v)) (live_write c)
    (stable_tickets v) (completed v) (gate_state (c_barrier c)) (gate_reply (c_barrier c))
    (fun i a => if a <? inflight_count w i then Some (packet_at w i a) else None)
    (cursor w) (frontier_at c) (projected c) (predecessor (c_opt c) (erase (book h)))
    (changes_started h) (if truth (pending_round (c_read c)) then Some (read_key c) else None)
    (c_commit c) (if truth (c_dispatched c) then Some (c_applied c + 1,c_dispatched c) else None)
    (c_applied c).

Definition R c h a := representation c h /\ a = abstract_of c h.

Theorem LogicalLog c h a : R c h a ->
  length (logical a) = c_last c /\
  current a = origin_at (c_opt c) (erase (logical a)) /\
  forall i, src_core_start c < i <= c_last c ->
    nth_error (erase (logical a)) (i - 1) = Some (contents c i).
Proof.
  intros [Rel ->].
  pose proof (local_root _ _ Rel) as Root.
  pose proof (local_entries _ _ Rel) as Entries.
  assert (Full : erase (book h) = erase (hidden h) ++ suffix c).
  { unfold erase,book in *. now rewrite map_app, Entries. }
  split.
  - change (length (book h) = c_last c). rewrite <- (length_map bytes).
    fold (erase (book h)). rewrite Full. apply full_length; [apply (local_ring _ _ Rel)|auto].
  - change (projected c = origin_at (c_opt c) (erase (book h)) /\
      forall i, src_core_start c < i <= c_last c ->
          nth_error (erase (book h)) (i-1) = Some (contents c i)).
    rewrite Full. split;[apply full_projection; [apply (local_cache _ _ Rel)|auto]|].
    pose proof (proj1 Root) as Len. rewrite <-start_index in Len.
    intros i I. rewrite nth_error_app2, Len,suffix_index by lia.
    replace (src_core_start c + 1 + (i - 1 - src_core_start c)) with i by lia. reflexivity.
Qed.

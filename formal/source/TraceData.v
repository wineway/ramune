Require Export Local Spec Masks.
Local Opaque ids.

(* Keep the candidate in the election key. Assuming one author per term
   at this boundary would assume one of the conclusions of the proof. *)
Record key := campaign_id { period : nat; nominee : nat }.
Definition key_eq_dec (x y : key) : {x=y}+{x<>y}.
Proof. decide equality;apply Nat.eq_dec. Defined.

Record version := log_version { v_term : nat; v_length : nat }.
Record outcome := victory {
  win_order : nat;
  win_tail : nat;
  win_votes : list nat;
  win_versions : nat -> version
}.
Record certificate := decision {
  custodian : key;
  position : nat;
  ceiling_at : nat;
  decision_time : nat;
  signers : list nat
}.

Record ledger := archive {
  genesis_mask : N;
  elections : list key;
  decisions : list certificate;
  winners : key -> outcome;
  tapes : key -> list item;
  grants : nat -> nat -> key
}.

Definition key_of x := campaign_id (entry_term (bytes x)) (author x).
Definition missing := authored 0 empty_entry.
Definition occupied xs i := nth (i-1) xs missing.
Definition written_by xs i := key_of (occupied xs i).
Definition log_keys h a := map key_of (tapes h a).
Definition who h a i := written_by (tapes h a) i.
Definition tip h a := length (tapes h a).
Definition inherited h a := win_tail (winners h a).
Definition elected_at h a := win_order (winners h a).
Definition supporters h a := win_votes (winners h a).
Definition sampled_term h a n := v_term (win_versions (winners h a) n).
Definition sampled_size h a n := v_length (win_versions (winners h a) n).
Definition founding mask := mk_configuration mask 0%N.
Definition config_prefix mask xs i :=
  project_suffix (founding mask,0) 0 (erase (firstn i xs)).
Definition at_position h a i := config_prefix (genesis_mask h) (tapes h a) i.
Definition cfg_position h a i := snd (at_position h a i).
Definition antecedent h a i := cfg_position h a (cfg_position h a i - 1).
Definition electorate h a i := family (fst (at_position h a i)).
Definition successor_at h a i := destination (fst (at_position h a i)).
Definition founding_set h := ids (genesis_mask h).

Record read_sample := observation {
  barrier_decision : certificate;
  invoked : nat;
  highest : nat;
  confirmations : list nat;
  observed_index : nat
}.

(* All 64 names have projections. An unused member has the empty prefix.
   A view is a finite function on the one-based positions of its tape. *)
Definition names := seq 1 64.
Definition domain {A : Type} (_ : nat -> A) := names.
Definition update {A : Type} (f : nat -> A) n x := fun i => if i =? n then x else f i.
Record application_view := visible {
  exposed : certificate;
  committed_size : nat;
  exposed_log : list key;
  locations : nat -> nat;
  views : nat -> list key
}.
Record power_view := durable_view {
  media_period : nat -> nat;
  media_origin : nat -> key;
  media_length : nat -> nat;
  receipts : list nat;
  responded : bool
}.

(* The TLA+ type tests at this boundary have finite or natural carriers. *)
Definition natural (n : nat) := 0 <= n.
Definition finite {A : Type} (xs : list A) := exists n : nat, length xs <= n.
Definition in_family s f := exists t, In t f /\ set_eq s t = true.
Lemma list_finite {A : Type} (xs : list A) : finite xs.
Proof. exists (length xs);auto. Qed.
Lemma who_keys h a i : nth (i-1) (log_keys h a) (key_of missing) = who h a i.
Proof. unfold log_keys,who,written_by,occupied. apply map_nth. Qed.
Record disk_view := stream_state {
  disk_epoch : nat;
  disk_tail : nat;
  disk_stable : list nat;
  disk_done : list nat;
  disk_durable : nat;
  disk_applied : nat;
  disk_image : nat;
  disk_committed : nat
}.
Record watch := observing {
  seen_grants : list nat;
  seen_phase : nat;
  seen_opposed : bool;
  seen_sent : bool;
  seen_counted : bool
}.
Record ticket_view := barrier_state {
  ticket_mode : nat;
  ticket_busy : nat;
  ticket_active : nat;
  ticket_saved : nat;
  ticket_owed : nat;
  ticket_failed : bool;
  ticket_stable : nat;
  ticket_choice : nat;
  ticket_pending : nat;
  ticket_proposed : nat;
  ticket_watch : watch
}.
Definition watch_grants v := seen_grants (ticket_watch v).
Definition watch_phase v := seen_phase (ticket_watch v).
Definition watch_opposed v := seen_opposed (ticket_watch v).
Definition watch_sent v := seen_sent (ticket_watch v).
Definition watch_counted v := seen_counted (ticket_watch v).

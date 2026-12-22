Require Export Tape.
Local Opaque ids tip inherited who electorate antecedent.

Record scene := at_time {
  catalog : ledger;
  path_of : timeline;
  moment : nat
}.
Coercion catalog : scene >-> ledger.

(* Local facts stored for an election. The tape only extends at its end.
   No field assumes leader completeness, agreement, or log matching. *)
Record candidate_facts (h : ledger) c : Prop := {
  candidate_node : node (nominee c);
  elected_period : 0 < period c;
  inherited_bound : inherited h c <= tip h c;
  current_slots : forall k, inherited h c + 1 <= k <= tip h c -> who h c k = c;
  at_election : inherited h c > 0 ->
    exists a, In a (elections h) /\ period a < period c /\ TSame h c a (inherited h c);
  slot_bytes : forall i, 1 <= i <= tip h c -> command_at h c i = command_at h (who h c i) i;
  tape_format : sound_tape (genesis_mask h) (period c) (tapes h c);
  family_initial : TInitialFamily h c;
  family_records : forall k, 1 <= k <= tip h c -> TRecord h c k;
  previous_quorum : 0 < antecedent h c (inherited h c) ->
    exists d, In d (decisions h) /\ TInVote h c d /\ TDT h d < period c /\
      antecedent h c (inherited h c) <= position d /\ decision_time d < elected_at h c;
  ballots_counted : Quorum (TEF h c) (supporters h c) = true;
  ballots_fresh : forall n, In n (supporters h c) ->
    Certificates_Fresh (TLast h c) (inherited h c) (sampled_term h c n) (sampled_size h c n) = true
}.

Record direct_facts (h : ledger) d : Prop := {
  decision_owner : In (custodian d) (elections h);
  decision_bounds : inherited h (custodian d) < position d /\
      position d <= ceiling_at d /\ ceiling_at d <= tip h (custodian d);
  decision_after : elected_at h (custodian d) < decision_time d;
  signed_quorum : Quorum (TCF h d) (signers d) = true
}.

Record registry (s : scene) : Prop := {
  initial_quorum : quorum_ok (founding (genesis_mask s));
  all_candidates : forall c, In c (elections s) -> candidate_facts s c;
  all_direct : forall d, In d (decisions s) -> direct_facts s d;
  append_only : TIncreasing s;
  arrivals : chronology s (path_of s) (moment s);
  backed_by_media : witnesses s (path_of s) (moment s)
}.

Lemma registered_shape s : registry s -> TShape s.
Proof.
  intros R c C. pose proof (all_candidates _ R c C) as V.
  unfold natural. split;[lia|]. split;[exact (elected_period _ _ V)|].
  do 3 (split;[lia|]). exact (inherited_bound _ _ V).
Qed.
Lemma registered_endpoints s : registry s -> TEndpoints s.
Proof.
  intros R d D. pose proof (all_direct _ R d D) as F. unfold natural.
  split;[exact (decision_owner _ _ F)|]. split;[lia|]. split;[lia|exact (decision_bounds _ _ F)].
Qed.
Lemma registered_origins s : registry s -> origins s /\ TReceived s.
Proof.
  intro R. pose proof (registered_shape _ R) as S.
  assert (B : TBorn s) by (intros c C;exact (current_slots _ _ (all_candidates _ R _ C))).
  assert (T : TReceived s) by (intros c C;exact (at_election _ _ (all_candidates _ R _ C))).
  split;[constructor;[exact S|exact B|now apply ReceivedOrigins|now apply registered_endpoints]|exact T].
Qed.

Theorem RegistryProjection s : registry s ->
  THistoryInputs s /\ exact_history s /\ forall r, TTiming s r.
Proof.
  intro R. destruct (registered_origins _ R) as [O H].
  pose proof (arrivals _ R) as Time. pose proof (backed_by_media _ R) as W.
  split.
  - split;[exact (shape _ O)|]. split;[exact (born _ O)|]. split;[exact H|].
    split;[exact (endpoints _ O)|]. split.
    + intros d D. exact (signed_quorum _ _ (all_direct _ R d D)).
    + split.
      * split;[apply list_finite|]. split;[exact (append_only _ R)|].
        intros c C. pose proof (all_candidates _ R c C) as Facts.
        exact (conj (family_initial _ _ Facts) (family_records _ _ Facts)).
      * split;[|exact (DurableMedia _ _ _ O Time W)].
        intros c C. pose proof (all_candidates _ R _ C) as Facts.
        split;[exact (ballots_counted _ _ Facts)|]. intros n N.
        split;[exact (BallotLedger _ _ _ Time W _ C _ N)|].
        split;[apply Nat.le_0_l|]. split;[apply Nat.le_0_l|exact (ballots_fresh _ _ Facts _ N)].
  - split.
    + intros c C. exact (slot_bytes _ _ (all_candidates _ R _ C)).
    + intro. split;[apply Nat.le_0_l|]. split.
      * intros d D. split;[apply Nat.le_0_l|exact (decision_after _ _ (all_direct _ R _ D))].
      * intros c C. exact (previous_quorum _ _ (all_candidates _ R _ C)).
Qed.

Lemma registered s : registry s -> laws s.
Proof. intro R. exact (input_laws _ (proj1 (RegistryProjection _ R))). Qed.
Lemma contents_exact s : registry s -> exact_history s.
Proof. intro R. exact (proj1 (proj2 (RegistryProjection _ R))). Qed.
Lemma provenance s : registry s -> origins s.
Proof. intro R. exact (proj1 (registered_origins _ R)). Qed.

Definition vacant_key := campaign_id 0 0.
Definition vacant_win := victory 0 0 [] (fun _ => log_version 0 0).
Definition vacant_point := medium_at empty_hard_state vacant_key 0.
Definition start_scene g :=
  at_time (archive g [] [] (fun _ => vacant_win) (fun _ => []) (fun _ _ => vacant_key))
    (fun _ _ => vacant_point) 0.

Theorem GenesisRegistry g : quorum_ok (founding g) -> registry (start_scene g).
Proof.
  intro G. constructor;[exact G|intros;contradiction|intros;contradiction|intros d D;contradiction| |].
  - constructor.
    + intros i n I. unfold in_time. intro L. change (0 < 0) in L. lia.
    + intros i n I. change (i < 0) in I. lia.
    + intros i n I N. exfalso;apply N;reflexivity.
    + intros i n I _ _;reflexivity.
  - constructor;intros;contradiction.
Qed.

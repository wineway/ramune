Require Export MovementStep.
Local Opaque ids Quorum.

(* When a device reports failure the caller may still drive the failed
   core or let earlier I/O reach the device before a fenced restart. *)
Inductive resident s pool goals : core_t -> list item -> channel -> Prop :=
| online c xs v : replica s pool goals c xs v -> quiescent c ->
    resident s pool goals c xs v
| offline c xs v : replica s pool goals c xs v -> quiescent c ->
    resident s pool goals (set_c_state c phase_failed) xs v.

Lemma failed_relation c h :
  representation c h -> representation (set_c_state c phase_failed) h.
Proof.
  intros [O Log [B A K U] Dur Config Voters Target Net Root View Authors
    [IDs Bound Sent Done Prefix Hard Gate Slots] _ _ Goals Read Idle].
  constructor.
  - exact O.
  - now apply (same_storage c).
  - constructor;[exact B|exact A|exact K|exact U].
  - exact Dur.
  - exact Config.
  - exact Voters.
  - exact Target.
  - exact Net.
  - exact Root.
  - exact View.
  - exact Authors.
  - constructor;[exact IDs|exact Bound|exact Sent|exact Done|exact Prefix|exact Hard|exact Gate|exact Slots].
  - discriminate.
  - discriminate.
  - exact Goals.
  - exact Read.
  - exact Idle.
Qed.

Theorem ResidentRelation s pool goals c xs v :
  coherent s -> resident s pool goals c xs v ->
  let h := project_history s pool goals c xs v in
  R c h (abstract_of c h) /\ book h = xs.
Proof.
  intros C State. destruct State as [c xs v R Clear|c xs v R Clear].
  - exact (ProjectReplica _ _ _ _ _ _ C R Clear).
  - destruct (ProjectReplica _ _ _ _ _ _ C R Clear) as [[Rep _] Book].
    split;[split;[exact (failed_relation _ _ Rep)|reflexivity]|exact Book].
Qed.

Lemma resident_log s pool goals c xs v :
  resident s pool goals c xs v -> local_log s c xs.
Proof.
  intro State. destruct State as [c xs v R Idle|c xs v R Idle].
  - exact (replica_log _ _ _ _ _ _ R).
  - apply (log_frame s c);try reflexivity. exact (replica_log _ _ _ _ _ _ R).
Qed.

Lemma resident_media s pool goals c xs v :
  resident s pool goals c xs v ->
  installed s (c_opt c) (current_image v) /\ earlier_wins s (here c) /\
    opt_initial (c_opt c) = genesis_mask s /\ positions s c xs.
Proof.
  intro H. destruct H as [c xs v R Clear|c xs v R Clear].
  all: split;[exact (device_image _ _ _ _ (replica_journal _ _ _ _ _ _ R))|].
  all: split;[exact (replica_history _ _ _ _ _ _ R)|];
    split;[exact (site_origin _ _ _ (replica_log _ _ _ _ _ _ R))|].
  - exact (replica_positions _ _ _ _ _ _ R).
  - apply (positions_frame _ _ _ _ (replica_positions _ _ _ _ _ _ R));try reflexivity;now left.
Qed.
Lemma resident_other n s z pool larger goals c xs v :
  coherent s -> changes_at n s z -> here c <> n -> incl pool larger ->
  resident s pool goals c xs v -> resident z larger goals c xs v.
Proof.
  intros C By Ne More R. destruct R as [c xs v R Clear|c xs v R Clear].
  - exact (online _ _ _ _ _ _ (OtherReplica _ _ _ _ _ _ c _ _ C By Ne More R) Clear).
  - exact (offline _ _ _ _ _ _ (OtherReplica _ _ _ _ _ _ c _ _ C By Ne More R) Clear).
Qed.
Theorem DeviceReplica s pool goals c xs v u :
  coherent s -> resident s pool goals c xs v -> storage_event v u ->
  exists z, coherent z /\ changes_at (here c) s z /\ movement_record s z None /\
    resident z pool goals c xs u.
Proof.
  intros C R Step. destruct R as [c xs v R Clear|c xs v R Clear].
  all: destruct (MediaReplica _ _ _ _ _ _ _ C R Step) as [z [Z [By [Dec Next]]]];
    exists z;split;[exact Z|].
  all: split;[exact By|];split;[exact Dec|].
  - now apply online.
  - now apply offline.
Qed.

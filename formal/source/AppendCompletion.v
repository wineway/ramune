Require Export Messaging.
Local Opaque ids Quorum.

Definition acknowledged_slots h c xs prior :=
  forall i, prior < i <= c_last c -> slot_ack (metadata c i) <> 0 ->
    anchored_at h (ack_owner (metadata c i)) xs i.

Lemma acknowledged_send s c xs v prior i :
  coherent s -> journal s c xs v -> open_gate c -> acknowledged_slots s c xs prior ->
  prior < i <= c_durable c -> c_durable c <= c_last c -> eligible_ack c i = true ->
  certified s (ack_at c i).
Proof.
  intros C J O A Bound Last E. unfold eligible_ack in E. cbn zeta in E.
  rewrite !andb_true_iff,truth_spec,!Nat.eqb_eq in E. destruct E as [[Tag T] From].
  specialize (A i ltac:(lia) Tag). unfold ack_owner in A. rewrite T,From in A.
  exact (SendSignature _ _ _ _ (leader_at c) _ _ C J O eq_refl A (proj2 Bound)).
Qed.

Lemma noted_slots s c xs t d :
  local_log s c xs -> positions s c xs -> classify c t = Ordinary ->
  d = set_c_durable (notified c (tkt_first t)) (c_durable d) ->
  acknowledged_slots s d xs (c_durable c).
Proof.
  intros L [Dur _ _ _ A] Kind Frame i I. rewrite Frame in I|- *.
  change (c_durable c < i <= c_last c) in I.
  change (metadata (set_c_durable _ _) i) with (metadata (notified c (tkt_first t)) i).
  destruct (Nat.eq_dec i (tkt_first t)) as [->|Other].
  - rewrite notify_at;exact (A _ I).
  - pose proof (proj1 (proj1 (ordinary_guard _ _ Kind))) as Bound.
    rewrite (notify_other c (tkt_first t) i (local_retained _ _ _ L) ltac:(lia) ltac:(lia) Other).
    exact (A _ I).
Qed.

Lemma noted_log s c xs t k :
  local_log s c xs -> local_log s (set_c_durable (notified c t) k) xs.
Proof.
  intros [O G [R Cache L Root Items] H B S]. constructor;try assumption.
  constructor.
  - apply (same_storage (notified c t));try reflexivity;now apply meta_retained.
  - apply (same_configuration c);try reflexivity;exact Cache.
  - exact L.
  - exact Root.
  - exact Items.
Qed.

Lemma noted_replica s pool goals c xs v t d q :
  coherent s -> replica s pool goals c xs v -> settled v ->
  classify c t = Ordinary -> In t (reached v) -> ordinary_action c t empty_effects d q ->
  replica s pool goals d xs (notify v t).
Proof.
  intros C [L P J E H A] Settled Kind Stored Step.
  pose proof (proj1 (proj1 (ordinary_guard _ _ Kind))) as Bound.
  pose proof (site_durable _ _ _ P) as Dur.
  pose proof (JournalCallback _ _ _ _ _ _ _ _ (archive_ok _ C) J (escrow_mode _ _ _ E)
    (local_retained _ _ _ L) (proj1 Dur) Settled Kind Stored Step) as New.
  destruct Step as [Frame [After _]].
  pose proof (noted_slots _ _ _ _ _ L P Kind Frame) as Ack.
  constructor.
  - rewrite Frame;now apply noted_log.
  - destruct P as [_ Apply K Learn _].
    constructor.
    + rewrite Frame. change (src_core_start c <= c_durable d <= c_last c). lia.
    + rewrite Frame;apply (monotone_cursors _ _ Apply);try reflexivity;exact (cursor_tip _ Apply).
    + rewrite Frame;exact K.
    + rewrite Frame;exact Learn.
    + intros i I;apply Ack;lia.
  - exact New.
  - destruct (escrow_mode _ _ _ E) as [Open|[Drain|Closed]].
    + rewrite Frame;apply clear_gate;[exact Open|exact (escrow_blank _ _ _ E Open)].
    + rewrite Frame;apply draining_gate;[exact Drain|exact (escrow_drain _ _ _ E Drain)].
    + exfalso;exact (closed_ordinary _ _ _ _ _ J Kind Closed).
  - rewrite Frame;exact H.
  - apply (copy_authority _ _ _ _ _ _ _ A (incl_refl _));try (rewrite Frame;reflexivity).
    + left;rewrite Frame;reflexivity.
    + intros _ Active. pose proof (wants_full _ _ _ Active);lia.
Qed.

Theorem AppendNotification s pool goals c xs v t d q :
  coherent s -> replica s pool goals c xs v -> settled v ->
  classify c t = Ordinary -> In t (reached v) -> ordinary_action c t empty_effects d q ->
  handler_post s pool goals c (notify v t) 0 d q.
Proof.
  intros C R Ready Kind Stored Step.
  pose proof (noted_replica _ _ _ _ _ _ _ _ _ C R Ready Kind Stored Step) as Next.
  destruct Step as [Frame [After [_ Out]]].
  assert (Same : same_application c d) by (rewrite Frame;repeat split).
  destruct Out as [Quiet|Talk No|Talk i Bound Eligible Newest].
  1,2: apply (plain_handler _ _ _ _ _ _ _ xs);try reflexivity;try assumption;constructor.
  apply (plain_handler _ _ _ _ _ _ _ xs);try reflexivity;try assumption.
  - exact (extra_packets _ _ _ _ _ _ _ Next (stream_contains _ _)).
  - unfold muted in Talk;apply orb_false_iff in Talk as [_ Gate].
    constructor;[|constructor].
    exact (acknowledged_send _ _ _ _ _ _ C (replica_journal _ _ _ _ _ _ Next) (block_open _ Gate)
      (noted_slots _ _ _ _ _ (replica_log _ _ _ _ _ _ R) (replica_positions _ _ _ _ _ _ R) Kind Frame)
      Bound (proj2 (site_durable _ _ _ (replica_positions _ _ _ _ _ _ Next))) Eligible).
Qed.

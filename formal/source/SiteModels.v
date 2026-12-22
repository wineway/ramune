Require Export GroupRelation DiskProjection TransferProjection TicketProjection.
Local Opaque ids Quorum.

Definition site_models (s : world) c v pool :=
  (exists h, R c h (abstract_of c h) /\ sent_requests h = pool /\
    storage_state h = mount s (c_opt c) v /\
    sourced_prefix s (book h) /\
    TDiskInv s (disk_projection c h) /\ TDiskNoHole s (disk_projection c h) /\
    firstn (c_durable c) (book h) = firstn (c_durable c) (local_disk s (here c))) /\
  (forall t ok (observe : list message_t -> watch),
    stopped c = false -> settled v -> callback_allowed c v (OnPersisted (mk_persisted t ok)) ->
    classify c t <> Ordinary ->
    TBarrierTicketOutcome s (gate_view s c v (observe [])) (after_callback s c v t ok observe)
      (identity t) ok).

Theorem SiteModels gid s g n :
  related_group gid s g -> node n -> let b := machines g n in
  site_models s (engine b) (backend b) (network g).
Proof.
  intros [C Msg Sites] N b.
  destruct (present_core _ _ _ _ _ (Sites _ N)) as [goals [xs State]].
  fold b in State.
  destruct (ResidentRelation _ _ _ _ _ _ C State) as [Rel Book].
  pose proof (resident_log _ _ _ _ _ _ State) as Log.
  destruct (DiskProjection s _ _ (proj1 Rel)) as [Inv [Holes [_ _]]].
  split.
  - exists (project_history s (network g) goals (engine b) xs (backend b)).
    split;[exact Rel|]. split;[reflexivity|]. split;[reflexivity|].
    split;[rewrite Book;exact (stored_source _ _ _ (site_source _ _ _ Log))|].
    split;[exact Inv|]. split;[exact Holes|]. rewrite Book.
    generalize State;clear;intros H.
    destruct H as [c xs v R _|c xs v R _];
      exact (proj2 (proj2 (device_prefix _ _ _ _ (replica_journal _ _ _ _ _ _ R)))).
  - generalize State;clear -C;intros H.
    destruct H as [c xs v R _|c xs v R _];[|intros t ok o Stop;discriminate].
    intros t ok o _ Ready Allowed Exclusive.
    exact (TicketDiscipline _ _ _ _ _ _ _ _ _ C R Ready Allowed Exclusive).
Qed.

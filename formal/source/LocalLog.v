Require Export FlightEvidence.
Local Opaque ids Quorum.

(* The logical log includes the compacted part. Its origin, entries and
   configuration must be justified even while a write is in progress. *)
Record local_log (s : scene) c xs : Prop := {
  site_options : options_ok (c_opt c);
  site_origin : opt_initial (c_opt c) = genesis_mask s;
  site_log : displays c xs;
  site_hard : hard_ok (c_hard c);
  site_base : base_ok (c_base c) (c_opt c) (term c);
  site_source : sourced s (term c) xs
}.

Definition ack_owner x := campaign_id (slot_ack_term x) (slot_sender x).
Definition pending_acks h c xs :=
  forall i, c_durable c < i <= c_last c -> slot_ack (metadata c i) <> 0 ->
    anchored_at h (ack_owner (metadata c i)) xs i.

Record positions (s : scene) c xs : Prop := {
  site_durable : src_core_start c <= c_durable c <= c_last c;
  site_application : cursors c;
  site_committed : covered s xs (c_commit c);
  site_learned : covered s xs (c_learned c);
  site_acks : pending_acks s c xs
}.

Lemma cursors_limit c : cursors c -> src_core_start c <= c_commit c <= c_last c.
Proof. intros [A B C D];lia. Qed.
Lemma local_shape s c xs : local_log s c xs ->
  storage_shape (c_opt c) (c_hard c) (c_base c) xs.
Proof. intros [_ _ D H B _];now apply shape_display. Qed.
Lemma local_retained s c xs : local_log s c xs -> retained c.
Proof. intros [_ _ D _ _ _];exact (display_log _ _ D). Qed.
Lemma local_index s c xs : local_log s c xs -> c_config_index c <= c_last c.
Proof.
  intros [_ _ D _ _ _]. change (snd (projected c) <= c_last c).
  rewrite (displayed _ _ D),<-(display_length _ _ D).
  pose proof (origin_bound (c_opt c) (erase xs)) as Top. unfold erase in Top. rewrite length_map in Top.
  exact Top.
Qed.
Lemma local_quorum_ok s c xs : registry s -> local_log s c xs -> quorum_ok (c_config c).
Proof.
  intros R [_ G D _ _ Source]. change (quorum_ok (fst (projected c))).
  rewrite (displayed _ _ D),G.
  exact (tape_quorum _ _ _ (initial_quorum _ R) (readable _ _ _ R Source)).
Qed.
Lemma local_cut s c xs : positions s c xs -> covered s xs (src_core_start c).
Proof. intros [_ A H _ _]. exact (covered_down _ _ _ _ H (proj1 (cursors_limit _ A))). Qed.
Lemma local_member s c xs : local_log s c xs -> node (here c).
Proof. intro L;exact (identity_ok _ (site_options _ _ _ L)). Qed.
Lemma local_upper s c xs : local_log s c xs -> term c < log_limit.
Proof. intro L;exact (proj1 (site_hard _ _ _ L)). Qed.
Lemma local_length s c xs : local_log s c xs -> length xs = c_last c.
Proof. intro L;exact (display_length _ _ (site_log _ _ _ L)). Qed.

Lemma acked_here s c xs i :
  pending_acks s c xs -> c_durable c < i <= c_last c -> eligible_ack c i = true ->
  anchored_at s (leader_at c) xs i.
Proof.
  intros H Limit E. unfold eligible_ack in E. cbn zeta in E.
  rewrite !andb_true_iff,truth_spec,!Nat.eqb_eq in E. destruct E as [[A T] N].
  specialize (H _ Limit A). unfold ack_owner in H. rewrite T,N in H;exact H.
Qed.
Lemma ack_idle s c xs : c_durable c = c_last c -> pending_acks s c xs.
Proof. intros E i I;lia. Qed.
Lemma moved_acks h c d xs :
  pending_acks h c xs -> c_durable c <= c_durable d -> c_last d <= c_last c ->
  (forall i, c_durable d < i <= c_last d ->
     slot_ack (metadata d i) = slot_ack (metadata c i) /\
     ack_owner (metadata d i) = ack_owner (metadata c i)) ->
  pending_acks h d xs.
Proof.
  intros A D L P i I. destruct (P _ I) as [Eq Owner]. rewrite Eq,Owner. apply A;lia.
Qed.

Lemma later_log (s z : scene) c xs :
  growth s z -> local_log s c xs -> local_log z c xs.
Proof.
  intros G [O V D H B A]. constructor;try assumption.
  - now rewrite (growth_genesis _ _ G).
  - exact (preserved_source _ _ _ _ G A).
Qed.
Lemma later_positions (s z : scene) c xs :
  registry s -> growth s z -> positions s c xs -> positions z c xs.
Proof.
  intros R G [D A K L P]. constructor;try assumption.
  - exact (old_cover _ _ _ _ R G K).
  - exact (old_cover _ _ _ _ R G L).
  - intros i I Z. exact (earlier_anchor _ _ _ _ _ G (P _ I Z)).
Qed.

Lemma raised_log s c d xs :
  local_log s c xs ->
  c_opt d = c_opt c -> c_base d = c_base c -> c_last d = c_last c ->
  c_log d = c_log c -> projected d = projected c -> hard_ok (c_hard d) ->
  term c <= term d -> local_log s d xs.
Proof.
  intros [O V D H B A] Opt Base Last Log Cfg Hard T. constructor.
  - now rewrite Opt.
  - now rewrite Opt.
  - apply (display_same c);auto.
  - exact Hard.
  - rewrite Base,Opt. exact (base_older _ _ _ _ B T).
  - destruct A as [->|[a [X Bound]]];[now left|]. right;exists a;split;[exact X|lia].
Qed.
Lemma log_frame s c d xs :
  local_log s c xs ->
  c_opt d = c_opt c -> c_base d = c_base c -> c_last d = c_last c ->
  c_log d = c_log c -> projected d = projected c -> c_hard d = c_hard c ->
  local_log s d xs.
Proof.
  intros H O B L X C Hard. apply (raised_log _ _ _ _ H O B L X C).
  - rewrite Hard;exact (site_hard _ _ _ H).
  - unfold term;rewrite Hard;auto.
Qed.
Lemma monotone_cursors c d : cursors c -> src_core_start d = src_core_start c ->
  c_applied d = c_applied c -> c_dispatched d = c_dispatched c ->
  c_commit c <= c_commit d -> c_commit d <= c_last d -> cursors d.
Proof.
  intros [A B E D] S P Q K L. constructor;rewrite ?S,?P,?Q;lia.
Qed.
Lemma positions_frame s c d xs :
  positions s c xs -> src_core_start d = src_core_start c ->
  c_last d = c_last c -> c_durable d = c_durable c -> c_log d = c_log c ->
  c_applied d = c_applied c -> c_dispatched d = c_dispatched c ->
  c_commit d = c_commit c -> c_learned d = c_learned c \/ c_learned d = c_commit c ->
  positions s d xs.
Proof.
  intros [D A C L M] B Last Dur Log Applied Busy Com Learn.
  constructor.
  - now rewrite B,Dur,Last.
  - apply (monotone_cursors _ _ A B Applied Busy);rewrite Com;[auto|].
    rewrite Last. exact (cursor_tip _ A).
  - now rewrite Com.
  - destruct Learn as [->| ->];assumption.
  - apply (moved_acks _ _ _ _ M);[rewrite Dur;auto|rewrite Last;auto|].
    intros i _. unfold metadata;rewrite Log;auto.
Qed.

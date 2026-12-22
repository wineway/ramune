Require Export Pending.

Lemma backed_frontier c h : representation c h -> c_state c = phase_leader ->
  frontier_bound c (c_last c).
Proof.
  intros H L i I. unfold frontier_at.
  destruct (Nat.eqb i (opt_self (c_opt c))); [exact (proj2 (local_durable _ _ H))|].
  pose proof (local_matches _ _ H L _ I) as M. cbn zeta in M. lia.
Qed.

Lemma representation_index c h : representation c h -> c_config_index c <= c_last c.
Proof.
  intro Rel.
  destruct (LogicalLog c h _ (conj Rel eq_refl)) as [Length [Cfg _]].
  change (projected c = origin_at (c_opt c) (erase (book h))) in Cfg.
  apply (f_equal snd) in Cfg. change (snd (projected c)) with (c_config_index c) in Cfg.
  rewrite Cfg. eapply Nat.le_trans; [apply origin_bound|].
  unfold erase. rewrite length_map. apply Nat.eq_le_incl. exact Length.
Qed.

Lemma offer_ready c h : representation c h -> c_state c = phase_leader ->
  open_gate c -> offering c.
Proof.
  intros H Leader Gate. constructor;auto.
  - constructor.
    + exact (local_options _ _ H).
    + exact (local_ring _ _ H).
    + exact (local_window _ _ H).
    + exact (local_quorum _ _ H).
    + exact (local_target _ _ H).
    + exact (representation_index _ _ H).
    + exact (proj2 (local_durable _ _ H)).
  - exact (local_idle _ _ H Gate).
  - exact (local_cursors _ _ H).
  - eapply backed_frontier; eauto.
Qed.

Lemma carry_requests c d trace :
  live_requests c trace -> c_serial c <= c_serial d -> c_last c <= c_last d ->
  c_replication d = c_replication c -> c_hard d = c_hard c -> c_opt d = c_opt c ->
  live_requests d trace.
Proof.
  intros Recorded Serial Last Rep Hard Opt i j I J.
  rewrite Rep in *. destruct (Recorded i j I J) as [Seq [First [Bound [m [Sent Req]]]]].
  cbn zeta. split; [lia|]. split;auto. split; [lia|].
  exists m. split;auto. unfold request. now rewrite Hard,Opt.
Qed.

Lemma proposed_sends choose c ps d q trace :
  live_requests c trace -> rep_ok (c_replication c) -> proposal_post choose c ps d q ->
  live_requests d (data_packets c ps ++ trace).
Proof.
  intros Old Window Post.
  destruct (propagation _ _ _ _ _ Post) as [Serial [_ [a [o [[Stage Sent] Rep]]]]].
  pose proof (offer_frame c ps a o (conj Stage Sent)) as FrameA.
  pose proof (proposal_frame _ _ _ _ _ Post) as FrameD.
  destruct (stage_fields _ _ _ Stage) as [Opts [Tag [_ [_ [Peers Targets]]]]].
  pose proof (stage_frame _ _ _ Stage) as StageFrame.
  assert (Prior : live_requests (stage_data c ps) trace).
  { apply (carry_requests c); auto.
    - lia.
    - rewrite StageFrame. apply Nat.le_add_r.
    - rewrite StageFrame. reflexivity. }
  assert (Valid : rep_ok (c_replication (stage_data c ps))) by (now rewrite Peers).
  pose proof (RequestsSource _ (set_out_io empty_effects (data_write c ps)) a o trace (stage_valid _ _ _ Stage) Valid Prior) as Next.
  cbn zeta in Next. rewrite Tag, Targets in Next. specialize (Next Sent).
  apply (carry_requests a);auto.
  - rewrite (wire_serial _ _ _ _ _ Sent),Tag,Serial. apply le_n.
  - rewrite FrameA,FrameD. apply le_n.
  - rewrite FrameA,FrameD. reflexivity.
  - rewrite FrameA,FrameD. reflexivity.
Qed.

Lemma proposed_authors c ps : node (opt_self (c_opt c)) ->
  Forall (fun x => node (author x)) (author_batch c ps).
Proof. intro H. apply Forall_map, Forall_forall. intros; exact H. Qed.

Lemma erase_add c ps : erase (author_batch c ps) = data_batch c ps.
Proof. unfold erase,author_batch. rewrite map_map. apply map_id. Qed.
Lemma erase_append xs ys : erase (xs ++ ys) = erase xs ++ erase ys. Proof. apply map_app. Qed.

Theorem ProposalPreserves choose c h ps d q :
  representation c h -> open_gate c -> c_state c = phase_leader ->
  proposal_post choose c ps d q -> representation d (submit_data c ps h).
Proof.
  intros Rel Gate Leader Post.
  pose proof (proposal_frame _ _ _ _ _ Post) as Frame.
  pose proof (proposal_durable _ _ _ _ _ Post) as Durable.
  pose proof (proj1 (proposal_log _ _ _ _ _ Post)) as Last.
  pose proof (data_serial _ _ _ _ _ Post) as Serial.
  pose proof (proposal_commit _ _ _ _ _ Post) as Commit.
  pose proof (local_durable _ _ Rel) as Limit.
  pose proof (local_ring _ _ Rel) as Log.
  pose proof (local_options _ _ Rel) as Opt.
  constructor.
  - rewrite Frame. exact Opt.
  - exact (proposal_retained _ _ _ _ _ Post).
  - exact (proposal_cursors _ _ _ _ _ Post).
  - assert (A : src_core_start d = src_core_start c) by (rewrite Frame;reflexivity).
    lia.
  - exact (proposed_cache _ _ _ _ _ Log (local_cache _ _ Rel) Post).
  - rewrite Frame. exact (local_quorum _ _ Rel).
  - rewrite Frame. exact (local_target _ _ Rel).
  - exact (proposal_window _ _ _ _ _ Post).
  - rewrite Frame. exact (local_root _ _ Rel).
  - rewrite (suffix_proposed _ _ _ _ _ Log Post).
    change (erase (tail h ++ author_batch c ps) = suffix c ++ data_batch c ps).
    now rewrite erase_append, (local_entries _ _ Rel),erase_add.
  - rewrite new_book,Forall_app. split;[exact (local_authors _ _ Rel)|].
    apply proposed_authors,identity_ok;auto.
  - exact (PendingWriteSource _ _ _ _ _ _ Rel Gate Post).
  - intro. apply (proposed_sends choose c ps d q (sent_requests h));
      [exact (local_sends _ _ Rel Leader)|exact (local_window _ _ Rel)|auto].
  - intros _ i I. cbn zeta. rewrite (proposal_matches _ _ _ _ _ Post _ I), Last.
    destruct (local_matches _ _ Rel Leader i I) as [Zero|[K [a [A Proof]]]]; [auto|].
    right. split; [lia|]. exists a. split; [exact A|]. rewrite Frame. exact Proof.
  - intro Target. assert (Change : c_change d = c_change c) by (rewrite Frame;reflexivity).
    rewrite Change in Target. destruct (local_learners _ _ Rel Target) as [g [G [End Status]]].
    exists g. split; [rewrite Frame; exact G|]. rewrite Change. split; [lia|exact Status].
  - intro Live. destruct (proj1 (proj2 (propagation _ _ _ _ _ Post))) as [Cleared|Same];
      [rewrite Cleared in Live;contradiction|].
    rewrite Same in Live. destruct (local_read _ _ Rel Live) as [Key [Barrier Bounded]].
    split.
    + unfold read_key. rewrite Same,Frame. exact Key.
    + rewrite Same. lia.
  - intro. rewrite Frame. exact (local_idle _ _ Rel Gate).
Qed.

Theorem ProposalRefinement choose c h a ps old :
  nth_element choose -> R c h a -> open_gate c -> admissible c ps ->
  let ev := OnProposals (mk_proposals ps) in
  let k := submit_data c ps h in
  step_ok choose c ev old /\
  let '(d,q,s) := step choose c ev old in
  s = status_ok /\ proposal_post choose c ps d q /\ R d k (abstract_of d k) /\
  logical (abstract_of d k) = logical a ++ author_batch c ps /\
  current (abstract_of d k) = current a /\ previous (abstract_of d k) = previous a /\
  stable_vote (abstract_of d k) = stable_vote a /\
  disk_arrivals (abstract_of d k) = disk_arrivals a /\
  notifications (abstract_of d k) = notifications a /\
  ~In (io_id (out_io q)) (disk_arrivals (abstract_of d k)).
Proof.
  intros Law [Rel ->] Gate Pass ev k.
  pose proof (proposal_role _ _ Pass) as Leader.
  destruct (ProposalStep _ _ _ old Law (offer_ready _ _ Rel Leader Gate) Pass)
    as [Checked Result].
  fold ev in Result. destruct (step choose c ev old) as [[d q] s].
  destruct Result as [Ok Post]. split; [exact Checked|]. split;auto. split;auto.
  split; [split;[exact (ProposalPreserves _ _ _ _ _ _ Rel Gate Leader Post)|reflexivity]|].
  split; [apply new_book|].
  pose proof (proposal_frame _ _ _ _ _ Post) as Frame.
  split; [rewrite Frame;reflexivity|].
  split.
  - change (predecessor (c_opt d) (erase (book k)) =
      predecessor (c_opt c) (erase (book h))).
    unfold k. rewrite Frame, new_book. rewrite erase_append,erase_add.
    apply predecessor_data.
  - do 3 (split; [reflexivity|]).
    rewrite (proposal_io _ _ _ _ _ Post).
    exact (proj1 (fresh_batch _ _ (c_last c + 1) Rel)).
Qed.

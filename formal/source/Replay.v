Require Export Extension Window Delivery.

Definition cut (b : option snapshot_t) :=
  match b with None => 0 | Some s => snap_index s end.
Definition cut_term (b : option snapshot_t) :=
  match b with None => 0 | Some s => snap_term s end.
Definition at_cut o (b : option snapshot_t) :=
  match b with None => (initial_config o,0) | Some s => (snap_config s,snap_config_index s) end.
Definition projected c := (c_config c,c_config_index c).

Fixpoint project_suffix cfg base xs : configuration_t * nat :=
  match xs with
  | [] => cfg
  | e::tail =>
    let next := if src_entry_membership e then (entry_config e,S base) else cfg in
    project_suffix next (S base) tail
  end.

Lemma project_bound cfg base xs : snd cfg <= base ->
  snd (project_suffix cfg base xs) <= base + length xs.
Proof.
  revert cfg base. induction xs; intros; cbn [project_suffix length].
  - lia.
  - rewrite Nat.add_succ_r. apply (IHxs _ (S base)).
    destruct (src_entry_membership a);cbn;lia.
Qed.

Lemma project_join cfg base l r :
  project_suffix cfg base (l ++ r) =
    project_suffix (project_suffix cfg base l) (base + length l) r.
Proof.
  revert cfg base. induction l; intros; cbn [project_suffix length app].
  - now rewrite Nat.add_0_r.
  - now rewrite IHl,Nat.add_succ_r.
Qed.

Lemma project_quorum cfg base low high xs : quorum_ok (fst cfg) ->
  Forall (fun e => word (cfg_voters (entry_config e)) /\ word (cfg_next (entry_config e))) xs ->
  extension (fst cfg) low high xs ->
  quorum_ok (fst (project_suffix cfg base xs)).
Proof.
  revert cfg base low. induction xs as [|e tail IH]; intros cfg base low Live Width Valid.
  - exact Live.
  - destruct Valid as [[_ [_ [_ [_ [_ Legal]]]]] More].
    inversion Width as [|? ? [V N] Rest]; subst.
    unfold legal_config in Legal. cbn [project_suffix].
    apply (IH _ _ (entry_term e)); auto.
    + destruct Live as [WidthV [Old WidthN]]. unfold quorum_ok,src_entry_membership.
      destruct (entry_type e) as [|[|[|[|k]]]]; cbn [kind_joint kind_final Nat.eqb orb] in *;
        try contradiction; cbn; intuition congruence.
    + unfold effective in More. destruct (src_entry_membership e);exact More.
Qed.

Definition append_frame c last r cfg rd :=
  set_c_read (set_c_config_index (set_c_config (with_log c last r) (fst cfg)) (snd cfg)) rd.
Definition read_after r xs := if existsb src_entry_membership xs then empty_pending_read else r.

Theorem AppendFrame c xs :
  let d := append_many c xs in
  d = append_frame c (c_last d) (c_log d)
        (project_suffix (projected c) (c_last c) xs) (read_after (c_read c) xs).
Proof.
  revert c. induction xs as [|e tail IH]; intro c.
  - reflexivity.
  - change (let d := append_many (append_one c e) tail in
      d = append_frame c (c_last d) (c_log d) (project_suffix (projected c) (c_last c) (e::tail))
          (read_after (c_read c) (e::tail))).
    cbn zeta. cbn zeta in IH.
    transitivity (append_frame (append_one c e)
      (c_last (append_many (append_one c e) tail)) (c_log (append_many (append_one c e) tail))
      (project_suffix (projected (append_one c e)) (c_last (append_one c e)) tail)
      (read_after (c_read (append_one c e)) tail)); [apply IH|].
    rewrite append_shape. unfold read_after. cbn [project_suffix existsb].
    destruct (src_entry_membership e), (existsb src_entry_membership tail); reflexivity.
Qed.

Definition fresh_window o := src_replication_window_replication_window (opt_pipeline o).
Definition fresh_ring o := src_log_ring_log_ring (opt_capacity o) (opt_batch o).
Definition seed o r :=
  let b := recov_base r in
  let k := cut b in let cfg := at_cut o b in
  mk_core o (recov_state r) phase_follower 0 0%N 0 empty_membership_change (fst cfg)
    (snd cfg) (fresh_ring o) k 0 k k 0 0 b (fresh_window o) 0 empty_pending_read
    empty_write_barrier false.

Lemma new_window o : options_ok o ->
  req_replication_window_replication_window (opt_pipeline o) /\
  rep_ok (fresh_window o) /\
  (forall i, peer (fresh_window o) i = empty_peer_state).
Proof.
  intro H. pose proof (pipeline_ok _ H) as D.
  split; [unfold req_replication_window_replication_window;pose proof machine_bounds;lia|].
  split; [|intro;reflexivity]. constructor;auto.
  intros i I. change (0 < opt_pipeline o /\ 0 <= opt_pipeline o /\ 0 < 1). lia.
Qed.

Definition end_of r := cut (recov_base r) + length (recov_suffix r).
Definition valid_image o r :=
  image_metadata o r /\ end_of r < log_limit /\
  extension (fst (at_cut o (recov_base r))) (cut_term (recov_base r))
      (hard_term (recov_state r)) (recov_suffix r).

Lemma seed_valid o r : options_ok o -> valid_image o r ->
  req_log_ring_log_ring (opt_capacity o) (opt_batch o) /\
  retained (seed o r) /\ src_core_start (seed o r) = cut (recov_base r) /\
  src_core_term_at (seed o r) (c_last (seed o r)) = cut_term (recov_base r).
Proof.
  intros Opt [_ [End _]].
  pose proof (batch_ok _ Opt) as B. pose proof (capacity_ok _ Opt) as C.
  pose proof (window_ok _ Opt) as W. pose proof (proj2 machine_bounds).
  destruct (RingInit (opt_capacity o) (opt_batch o) ltac:(lia) ltac:(lia)) as [Def [Ring Empty]].
  assert (Start : src_core_start (seed o r) = cut (recov_base r)).
  { unfold seed,src_core_start. cbn beta iota zeta delta [c_base]. destruct (recov_base r);reflexivity. }
  split; [auto|]. split.
  - constructor;try reflexivity.
    + exact Ring.
    + rewrite Start. apply le_n.
    + change (cut (recov_base r) < log_limit). unfold end_of in End. lia.
    + rewrite Start. change (cut (recov_base r) - cut (recov_base r) <= opt_capacity o). lia.
  - split;auto. unfold src_core_term_at. rewrite Start.
    change (c_last (seed o r)) with (cut (recov_base r)).
    rewrite Nat.ltb_irrefl,Nat.eqb_refl.
    change (c_base (seed o r)) with (recov_base r). destruct (recov_base r); reflexivity.
Qed.
Definition replay o r := append_many (seed o r) (recov_suffix r).
Definition recovered o r := set_c_durable (replay o r) (end_of r).

Lemma replay_valid o r : options_ok o -> valid_image o r ->
  let c := seed o r in let xs := recov_suffix r in
  req_core_term_at c (c_last c) /\
  req_core_valid_extension c (c_config c) xs (src_core_term_at c (c_last c))
     (hard_term (c_hard c)) /\
  src_core_valid_extension c (c_config c) xs (src_core_term_at c (c_last c))
     (hard_term (c_hard c)) = true /\
  fold_safe src_core_append_entry req_core_append_entry xs c /\ log_delta c xs (replay o r).
Proof.
  intros Opt Valid. destruct (seed_valid _ _ Opt Valid) as [_ [R [Start Term]]].
  destruct Valid as [[_ [_ Limit]] [Top Valid]].
  intros c xs. fold c in R, Start, Term. rewrite Term.
  split; [now apply term_defined|]. split; [apply extension_defined|].
  split; [rewrite (proj2 (ExtensionSource _ _ _ _ _));exact Valid|].
  apply AppendRange; auto.
  - unfold fits. rewrite Start. split; [exact Top|].
    change (cut (recov_base r) - cut (recov_base r) + length xs <= opt_capacity o).
    rewrite Nat.sub_diag. exact Limit.
  - eapply extension_data; eauto.
Qed.

Theorem ConstructorSource o r : options_ok o -> valid_image o r ->
  req_core_core o r /\ src_core_core o r = recovered o r.
Proof.
  intros Opt Valid. destruct (ValidateOptions o r Opt (proj1 Valid)) as [Def Eq].
  destruct (seed_valid _ _ Opt Valid) as [Ring _].
  destruct (new_window _ Opt) as [Rep _].
  destruct (replay_valid _ _ Opt Valid) as [Term [Ext [Check [Fold D]]]].
  assert (Last : c_last (replay o r) = end_of r) by exact (delta_last _ _ _ D).
  unfold req_core_core, src_core_core. rewrite Eq.
  split.
  - split; [exact Def|]. split; [exact Ring|]. split; [exact Rep|].
    split; [apply start_defined|].
    destruct r as [h [s|] xs]; cbn beta iota zeta delta [recov_base c_base present] in *.
    + split; [reflexivity|]. split; [reflexivity|]. split; [exact Term|]. split; [exact Ext|].
      match goal with |- if negb ?b then _ else _ => change (b = true) in Check end.
      rewrite Check;exact Fold.
    + split; [exact Term|]. split; [exact Ext|].
      match goal with |- if negb ?b then _ else _ => change (b = true) in Check end.
      rewrite Check;exact Fold.
  - assert (Finish : (if negb (src_core_valid_extension (seed o r) (c_config (seed o r))
        (recov_suffix r) (src_core_term_at (seed o r) (c_last (seed o r)))
        (hard_term (c_hard (seed o r))))
      then seed o r else set_c_durable (replay o r) (c_last (replay o r))) = recovered o r).
    { rewrite Check, Last. reflexivity. }
    destruct r as [h [s|] xs]; exact Finish.
Qed.

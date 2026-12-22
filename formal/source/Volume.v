Require Export Encoding.
Local Opaque ids Quorum.

Definition fixed_extends (h f : hard_state_t) :=
  hard_term h <= hard_term f /\
  (hard_term h = hard_term f -> hard_vote h <> 0 -> hard_vote f = hard_vote h).
Lemma fixed_self h : fixed_extends h h.
Proof. split;auto. Qed.
Lemma fixed_after h f d : fixed_extends h f -> fixed_extends f d -> fixed_extends h d.
Proof.
  intros [A X] [B Y]. split;[lia|]. intros T Nonzero.
  rewrite Y;[apply X| |];lia.
Qed.
Lemma base_older b o t u : base_ok b o t -> t <= u -> base_ok b o u.
Proof.
  destruct b as [s|];[|auto]. intros [I T V P G D] Bound. constructor;auto;lia.
Qed.

(* Complete metadata for a recoverable root, including a logical prefix
   that is never available to the restarting C++ process. *)
Record storage_shape o h b xs : Prop := {
  stored_hard : hard_ok h;
  stored_base : base_ok b o (hard_term h);
  stored_root : rooted o b xs;
  stored_size : length xs - cut b <= opt_capacity o;
  stored_end : length xs < log_limit
}.

Lemma drop_extension cfg idx low high xs ys e :
  extension (fst cfg) low high (xs ++ ys) -> entry_term e = low ->
  extension (fst (project_suffix cfg idx xs)) (entry_term (last xs e)) high ys.
Proof.
  revert cfg idx low e. induction xs as [|x xs IH];intros cfg idx low e Valid E.
  - rewrite <-E in Valid. exact Valid.
  - destruct Valid as [_ Tail]. cbn [project_suffix].
    set (g := if src_entry_membership x then (entry_config x,S idx) else cfg).
    assert (Same : fst g = effective (fst cfg) x) by
      (unfold g,effective;destruct (src_entry_membership x);reflexivity).
    rewrite <-Same in Tail.
    pose proof (IH g (S idx) _ x Tail eq_refl) as D.
    destruct xs as [|z zs];[exact D|].
    change (last (x::z::zs) e) with (last (z::zs) e).
    now rewrite (last_default _ _ x) by discriminate.
Qed.

Lemma usable_image o h b xs :
  storage_shape o h b xs ->
  sound_tape (opt_initial o) (hard_term h) xs ->
  valid_image o (cut_view h b xs).
Proof.
  intros S [Ext _]. destruct S as [H B Root Cap Top].
  pose proof (root_bounds _ _ _ Root) as Bound.
  unfold valid_image,image_metadata,end_of,cut_view. cbn [recov_state recov_base recov_suffix].
  rewrite erase_length,length_skipn.
  split;[auto|]. split;[lia|].
  rewrite <-(firstn_skipn (cut b) xs),erase_join in Ext.
  pose proof (drop_extension (initial_config o,0) 0 _ _ _ _ empty_entry Ext eq_refl) as E.
  destruct Root as [_ [Pos T]]. unfold origin_at in Pos.
  now rewrite Pos,T in E.
Qed.

Theorem ReachableVolume o h b xs :
  options_ok o -> storage_shape o h b xs -> sound_tape (opt_initial o) (hard_term h) xs ->
  disk_ok o (as_disk h b xs).
Proof.
  intros Opt Shape Valid. pose proof (stored_root _ _ _ _ Shape) as Root.
  split;[exact (usable_image _ _ _ _ Shape Valid)|]. split;[exact Root|].
  rewrite whole_disk. split;[exact (proj2 (proj2 Valid))|].
  change (quorum_ok (fst (project_suffix (at_cut o b) (cut b) (erase (skipn (cut b) xs))))).
  rewrite <- (root_project _ _ _ _ Root),<-erase_join,firstn_skipn.
  refine (tape_quorum _ _ _ _ Valid).
  destruct (genesis_ok _ Opt) as [W Live]. split;[exact W|split;[exact Live|reflexivity]].
Qed.

Lemma shape_prefix o h b xs ys :
  storage_shape o h b ys -> prefix_of xs ys -> cut b <= length xs -> storage_shape o h b xs.
Proof.
  intros [Hard Base Root Size Top] P Start. pose proof (proj1 P).
  constructor;[exact Hard|exact Base| |lia|lia].
  exact (root_copy _ _ _ _ Root (share_sym _ _ _ (share_prefix _ _ _ P Start))).
Qed.
Lemma shape_hard o h f b xs :
  storage_shape o h b xs -> fixed_extends h f -> hard_ok f -> storage_shape o f b xs.
Proof.
  intros [Hard Base Root Size Top] [Epoch Vote] Good.
  constructor;[exact Good|exact (base_older _ _ _ _ Base Epoch)|exact Root|exact Size|exact Top].
Qed.
Lemma shape_display c xs :
  displays c xs -> hard_ok (c_hard c) -> base_ok (c_base c) (c_opt c) (term c) ->
  storage_shape (c_opt c) (c_hard c) (c_base c) xs.
Proof.
  intros [R Cache L Root _] H B. constructor;[exact H|exact B|exact Root| |].
  - rewrite L,<-start_index,<-(capacity_agrees _ R);exact (retained_size _ R).
  - rewrite L;exact (top_range _ R).
Qed.
Lemma view_is_log c xs :
  retained c -> cache_ok c -> length xs = c_last c ->
  rooted (c_opt c) (c_base c) xs ->
  suffix c = erase (skipn (cut (c_base c)) xs) -> displays c xs.
Proof.
  intros R Cache L Root E. constructor;[exact R|exact Cache|exact L|exact Root|].
  intros i I.
  pose proof (suffix_index c (i-1-src_core_start c) ltac:(lia)) as P.
  replace (src_core_start c + 1 + (i-1-src_core_start c)) with i in P by lia.
  rewrite E,<-start_index in P. unfold erase in P. rewrite nth_error_map,nth_error_skipn in P.
  replace (src_core_start c+(i-1-src_core_start c)) with (i-1) in P by lia.
  rewrite slot_error in P by lia. now injection P.
Qed.

Theorem ReopenVolume o h b xs :
  options_ok o -> storage_shape o h b xs -> sound_tape (opt_initial o) (hard_term h) xs ->
  let r := cut_view h b xs in let c := src_core_core o r in
  req_core_core o r /\ restored o r c /\ displays c xs /\
  operable c /\ stopped c = false /\ open_gate c.
Proof.
  intros O S Tape r c. pose proof (ReachableVolume _ _ _ _ O S Tape) as V.
  destruct (RestartSource o r O (proj1 V)) as [Check Rest]. fold c in Rest.
  split;[exact Check|]. split;[exact Rest|]. split;[|exact (RecoveredState _ _ O V)].
  pose proof (restart_frame _ _ _ Rest) as F. pose proof (restart_image _ _ _ Rest) as I.
  apply view_is_log;[exact (restart_log _ _ _ Rest)|exact (restart_config _ _ _ Rest)| | |].
  - rewrite F. change (length xs = end_of (erase_disk (as_disk h b xs))).
    rewrite <-(image_length _ _ V),whole_disk. reflexivity.
  - rewrite F. exact (stored_root _ _ _ _ S).
  - assert (B : c_base c = b) by exact (f_equal recov_base I). rewrite B. exact (f_equal recov_suffix I).
Qed.

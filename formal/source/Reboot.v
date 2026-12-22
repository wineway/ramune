Require Export Replay Leader.

Definition suffix c := map (contents c)
  (seq (src_core_start c + 1) (c_last c - src_core_start c)).
Definition image c := mk_recovery (c_hard c) (c_base c) (suffix c).
Definition image_config o r :=
  project_suffix (at_cut o (recov_base r)) (cut (recov_base r)) (recov_suffix r).
Definition cache_ok c := projected c = image_config (c_opt c) (image c).

Lemma start_index c : src_core_start c = cut (c_base c).
Proof. unfold src_core_start;destruct (c_base c);reflexivity. Qed.

Lemma suffix_index c j : j < c_last c - src_core_start c ->
  nth_error (suffix c) j = Some (contents c (src_core_start c + 1 + j)).
Proof.
  intro J. unfold suffix. rewrite nth_error_map, nth_error_nth' with (d:=0)
    by (rewrite length_seq;auto). rewrite seq_nth by auto. reflexivity.
Qed.

Lemma suffix_length c : length (suffix c) = c_last c - src_core_start c.
Proof. unfold suffix. now rewrite length_map,length_seq. Qed.

Lemma end_index c : retained c -> end_of (image c) = c_last c.
Proof.
  intro R. unfold end_of,image. cbn [recov_base recov_suffix].
  rewrite suffix_length, <-start_index. pose proof (live_range _ R). lia.
Qed.

Lemma config_origin o r : image_metadata o r -> snd (image_config o r) <= end_of r.
Proof.
  intros [_ [Base _]]. unfold image_config. apply project_bound.
  destruct (recov_base r) as [s|]; [exact (snapshot_origin _ _ _ Base)|apply le_n].
Qed.

Definition rebooted o r ring :=
  let n := cut (recov_base r) in
  let cfg := image_config o r in
  mk_core o (recov_state r) phase_follower 0 0%N 0 empty_membership_change (fst cfg)
    (snd cfg) ring (end_of r) (end_of r) n n 0 0 (recov_base r)
    (fresh_window o) 0 empty_pending_read empty_write_barrier false.

Lemma recovered_frame o r : recovered o r = rebooted o r (c_log (replay o r)) ->
  c_last (replay o r) = end_of r.
Proof.
  intro H. apply (f_equal c_last) in H. exact H.
Qed.

Lemma replay_shape o r : c_last (replay o r) = end_of r ->
  recovered o r = rebooted o r (c_log (replay o r)).
Proof.
  intro Last.
  pose proof (AppendFrame (seed o r) (recov_suffix r)) as F.
  cbn zeta in F. fold (replay o r) in F. rewrite Last in F.
  unfold recovered. assert (Cfg : projected (seed o r) = at_cut o (recov_base r)) by (unfold projected,seed;cbn zeta;destruct (at_cut o (recov_base r)); reflexivity). rewrite Cfg in F. rewrite F. unfold read_after.
  destruct (existsb src_entry_membership (recov_suffix r));reflexivity.
Qed.

Record restored o r c : Prop := {
  restart_frame : c = rebooted o r (c_log c);
  restart_log : retained c;
  restart_image : image c = r;
  restart_config : cache_ok c;
  restart_index : c_config_index c <= c_last c;
  restart_cursors : cursors c;
  restart_gate : open_gate c;
  restart_window : rep_ok (c_replication c);
  restart_clean : forall i, src_core_start c < i <= c_last c -> metadata c i = empty_log_slot
}.

Lemma reconstructed o r : options_ok o -> valid_image o r ->
  restored o r (recovered o r).
Proof.
  intros Opt Valid. destruct (replay_valid o r Opt Valid) as [_ [_ [_ [_ Delta]]]].
  destruct Delta as [R L O A H Before After].
  change (c_last (replay o r) = end_of r) in L.
  pose proof (replay_shape _ _ L) as Frame.
  set (c := recovered o r) in *.
  assert (Last : c_last c = end_of r) by exact L.
  assert (Start : src_core_start c = cut (recov_base r)) by (rewrite start_index,Frame;reflexivity).
  assert (Range : c_last c - src_core_start c = length (recov_suffix r)).
  { rewrite Last,Start. unfold end_of. lia. }
  assert (Indexed : forall j, j < length (recov_suffix r) ->
      nth_error (recov_suffix r) j = Some (contents c (src_core_start c + 1 + j)) /\
      metadata c (src_core_start c + 1 + j) = empty_log_slot).
  { intros j J. pose proof (nth_error_nth' _ empty_entry J) as Found.
    destruct (After _ _ Found) as [Value Fresh].
    rewrite Start, Found. split; [f_equal; exact (eq_sym Value)|exact Fresh]. }
  assert (Bytes : suffix c = recov_suffix r).
  { apply nth_error_ext. intro j. destruct (lt_dec j (length (recov_suffix r))) as [J|J].
    - rewrite suffix_index by lia. symmetry. exact (proj1 (Indexed _ J)).
    - rewrite (proj2 (nth_error_None (suffix c) j) ltac:(rewrite suffix_length;lia)).
      symmetry. apply nth_error_None. lia. }
  assert (Image : image c = r).
  { unfold image. rewrite Bytes,Frame. destruct r. reflexivity. }
  constructor.
  - exact Frame.
  - destruct R. constructor;auto.
  - exact Image.
  - unfold cache_ok. rewrite Image,Frame. symmetry. apply surjective_pairing.
  - rewrite Frame. exact (config_origin _ _ (proj1 Valid)).
  - rewrite Frame. constructor; [rewrite start_index;apply le_n|apply le_n| |now left].
    change (cut (recov_base r) <= cut (recov_base r) + length (recov_suffix r)). lia.
  - rewrite Frame. reflexivity.
  - rewrite Frame. exact (proj1 (proj2 (new_window _ Opt))).
  - intros i I. replace i with (src_core_start c + 1 + (i - (src_core_start c + 1))) by lia.
    exact (proj2 (Indexed (i - (src_core_start c + 1)) ltac:(lia))).
Qed.

Theorem RestartSource o r : options_ok o -> valid_image o r ->
  req_core_core o r /\ restored o r (src_core_core o r).
Proof.
  intros Opt Image. destruct (ConstructorSource _ _ Opt Image) as [Def Eq].
  rewrite Eq. split;[exact Def|now apply reconstructed].
Qed.

Lemma blank_valid o : options_ok o -> valid_image o empty_recovery.
Proof.
  intro Opt. pose proof (proj2 machine_bounds).
  unfold valid_image,image_metadata,hard_ok,end_of,empty_recovery.
  cbn [empty_hard_state hard_term hard_vote recov_state recov_base recov_suffix
       cut cut_term base_ok extension length].
  repeat split; auto;lia.
Qed.

Theorem InitialSource o : options_ok o ->
  req_core_core o empty_recovery /\ restored o empty_recovery (src_core_core o empty_recovery) /\
  src_core_core o empty_recovery = rebooted o empty_recovery (fresh_ring o).
Proof.
  intro Opt. pose proof (blank_valid _ Opt) as Valid.
  destruct (RestartSource _ _ Opt Valid) as [Check R].
  split; auto. split; auto. rewrite (proj2 (ConstructorSource _ _ Opt Valid)). reflexivity.
Qed.

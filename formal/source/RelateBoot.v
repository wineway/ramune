Require Export Relation.

Definition blank := volume empty_hard_state None [] [].

Lemma blank_disk o : options_ok o -> disk_ok o blank.
Proof.
  intro Opt. split; [apply blank_valid; auto|].
  split; [repeat split;reflexivity|]. split;[constructor|].
  destruct (genesis_ok o Opt). split;auto. split;[assumption|reflexivity].
Qed.

Lemma image_length o v : disk_ok o v -> length (on_disk v) = end_of (erase_disk v).
Proof.
  intros [_ [[B _] _]]. unfold on_disk,end_of,erase_disk. cbn [recov_base recov_suffix].
  rewrite length_app, <- B. unfold erase. now rewrite !length_map.
Qed.

Lemma initial_queue o v ring : disk_ok o v ->
  wal_ok (rebooted o (erase_disk v) ring) (clean v) (on_disk v).
Proof.
  intro D. pose proof (image_length _ _ D) as L.
  constructor.
  - constructor.
  - intros id H. contradiction.
  - intros id H. contradiction.
  - intros id H. contradiction.
  - split; [apply Nat.eq_le_incl;exact (eq_sym L)|reflexivity].
  - reflexivity.
  - discriminate.
  - intros i [[A B] _]. change (end_of (erase_disk v) < i) in A.
    change (i <= end_of (erase_disk v)) in B. lia.
Qed.

(* Reboot erases volatile facts. The constructor receives no author IDs.
   History carries both the archived and unarchived origins separately. *)
Theorem RestartRelation o v : options_ok o -> disk_ok o v ->
  let c := src_core_core o (erase_disk v) in
  let h := restart_history v in
  req_core_core o (erase_disk v) /\ R c h (abstract_of c h) /\
  book h = on_disk v /\ c_hard c = fixed v /\ c_commit c = cut (checkpoint v) /\
  c_durable c = length (on_disk v) /\ completed (storage_state h) = [].
Proof.
  intros Opt D c h.
  pose proof (image_length _ _ D) as Length.
  destruct (RestartSource o _ Opt (proj1 D)) as [Check Restored].
  fold c in Restored.
  destruct Restored as [Frame Log Image Cache Origin Cursors Open Window Clean].
  assert (Queue := initial_queue o v (c_log c) D).
  destruct D as [Valid [Root [Authors Live]]].
  split; auto. split.
  - split; [|reflexivity].
    constructor; auto.
    + rewrite Frame. exact Opt.
    + rewrite Frame, start_index.
      change (cut (checkpoint v) <= end_of (erase_disk v) <= end_of (erase_disk v)).
      unfold end_of. change (recov_base (erase_disk v)) with (checkpoint v). lia.
    + rewrite Frame. exact Live.
    + rewrite Frame. reflexivity.
    + rewrite Frame. exact Root.
    + exact (eq_sym (f_equal recov_suffix Image)).
    + symmetry in Frame. rewrite <- Frame. exact Queue.
    + rewrite Frame. discriminate.
    + rewrite Frame. discriminate.
    + rewrite Frame. intro G. exfalso. apply G. reflexivity.
    + rewrite Frame. intro G. exfalso. apply G. reflexivity.
    + rewrite Frame. reflexivity.
  - rewrite Frame, Length. repeat split;reflexivity.
Qed.

Theorem Initialization o : options_ok o ->
  let c := src_core_core o empty_recovery in let h := restart_history blank in
  req_core_core o empty_recovery /\ R c h (abstract_of c h) /\
  logical (abstract_of c h) = [] /\ current (abstract_of c h) = (initial_config o,0) /\
  c_commit c = 0 /\ c_durable c = 0.
Proof.
  intro Opt. pose proof (RestartRelation o _ Opt (blank_disk o Opt)) as [Check [Rel _]].
  split; [exact Check|]. split; [exact Rel|].
  rewrite (proj2 (proj2 (InitialSource o Opt))). repeat split;reflexivity.
Qed.

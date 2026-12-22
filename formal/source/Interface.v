(* Public interface for the unbounded-prefix theorem. Only group options
   and the concrete execution contract may appear as premises. *)
Require Import Safety.

Definition source_checked :
  forall setup gid g actions cluster,
    group_options setup gid g -> execution setup actions cluster ->
    (forall n, node n -> defined_boot (setup n) empty_recovery) /\
    Forall call_verified actions /\
    exists s events, simulates setup gid g actions cluster s events /\
      genesis_mask s = g /\ related_group gid s cluster /\
      playback_of s (labels_of actions) events /\ history_safety s actions cluster events
  := SourceSafety.

Theorem EverySite setup gid g actions cluster :
  group_options setup gid g -> execution setup actions cluster ->
  exists s : world, (genesis_mask s = g /\ related_group gid s cluster /\ THistoryInputs s) /\
    forall n, node n ->
    let b := machines cluster n in let c := engine b in
    NoDup (issued_tickets (backend b) (retired b)) /\
    exists h, R c h (abstract_of c h) /\ sent_requests h = network cluster /\
      installed s (c_opt c) (current_image (backend b)) /\
      covered s (book h) (c_commit c) /\ covered s (book h) (c_applied c) /\
      (c_dispatched c <> 0 -> covered s (book h) (c_dispatched c)).
Proof.
  intros Boot Run. destruct (source_checked _ _ _ _ _ Boot Run) as [_ [_ [s [events [Sim [Origin [Group [_ Safe]]]]]]]].
  exists s;split;[exact (conj Origin (conj Group (history_inputs _ _ _ _ Safe)))|].
  intros n N. exact (proj2 (proj2 (ProjectGroup _ _ _ n Group N))).
Qed.

Require Export Resend.
Require Import Cpp Spec Threshold Contracts.

Definition commit_motion choose c := (at_commit choose c,decides choose c).
Definition removed c advanced :=
  advanced && negb (member c) && (c_config_index c <=? c_commit c).
Definition leader_result choose c o :=
  let '(d,growth) := commit_motion choose c in
  if removed d growth then (reset d phase_follower,o)
  else let '(b,q) := resend d o in after_change b q.
Definition continue_leader c o (growth : bool) :=
  if removed c growth then (reset c phase_follower,o)
  else let '(d,q) := resend c o in publish_and_read d q.
Definition leader_guard c o (growth : bool) :=
  if removed c growth then req_core_reset_leadership c phase_follower
  else (c_resend c = true -> req_core_broadcast (set_c_resend c false) o) /\
       let '(d,q) := resend c o in publish_guard d q.

Lemma leader_factor choose c o :
  src_core_advance_leader choose c o =
    (let '(d,advanced) := src_core_advance_commit choose c in continue_leader d o advanced) /\
  (req_core_advance_leader choose c o <->
    req_core_advance_commit choose c /\
    let '(d,advanced) := src_core_advance_commit choose c in leader_guard d o advanced).
Proof.
  unfold src_core_advance_leader,req_core_advance_leader.
  destruct (src_core_advance_commit choose c) as [d advanced].
  unfold continue_leader,leader_guard,resend. fold (member d) (removed d advanced).
  destruct (removed d advanced);[split;reflexivity|].
  destruct (c_resend d).
  - split;[reflexivity|].
    tauto.
  - split;[reflexivity|]. cbn beta iota zeta.
    intuition discriminate.
Qed.

Theorem DecisionSource choose c :
  nth_element choose -> leader_state c ->
  let '(d,growth) := commit_motion choose c in
  req_core_advance_commit choose c /\ src_core_advance_commit choose c = (d,growth) /\
  leader_state d /\ c_commit c <= c_commit d <= c_last c /\
  (growth = true -> direct c (c_commit d)) /\
  (growth = false -> d = c).
Proof.
  intros Law L. destruct (CommitSource choose c (c_last c) Law (primary_log _ L)
    (primary_window _ L) (identity_ok _ (primary_options _ L)) (primary_quorum _ L)
    (frontier_last _ L) (le_n _)) as [Def [Result Decision]].
  unfold commit_motion,at_commit. rewrite Result.
  split;[exact Def|]. destruct (decides choose c) eqn:Test.
  - destruct (Decision eq_refl) as [Cert Limit].
    pose proof (decision_advances _ _ Cert).
    split;[reflexivity|]. split;[apply at_least;auto;lia|].
    split;[change (c_commit c <= candidate choose c <= c_last c);lia|].
    split;[intro;exact Cert|discriminate].
  - split;[reflexivity|]. split;[exact L|].
    split;[split;[apply le_n|exact (cursor_tip _ (primary_cursors _ L))]|].
    split;[discriminate|auto].
Qed.

Definition continuation a o d q :=
  let b := set_c_resend a false in
  let ms := packets b (c_serial a) (resend_ids a) in
  exists z r e u,
    transmitted b o ms z r /\ leader_state z /\
    publication z r e u /\ d = after_read e /\ q = answer_read e u /\
    leader_state d /\ (read_pass e = true <-> grants_read (c_read e) (c_applied e) (c_config e)).

Lemma continuation_source a o growth :
  leader_state a ->
  leader_guard a o growth /\
  continue_leader a o growth =
    (if removed a growth then (reset a phase_follower,o)
     else let '(z,r) := resend a o in after_change z r) /\
  let '(d,q) := continue_leader a o growth in
  if removed a growth then d = reset a phase_follower /\ q = o
  else continuation a o d q.
Proof.
  intro L.
  unfold leader_guard,continue_leader. destruct (removed a growth).
  - split;[reflexivity|]. split;[reflexivity|now split].
  - destruct (ResendSource a o L) as [Def Post].
    destruct (resend a o) as [z r]. destruct Post as [Sent Z].
    destruct (PublishAndRead z r Z) as [Safe [Result Steps]].
    split;[now split|]. rewrite Result. split;[reflexivity|].
    destruct (after_change z r) as [d q]. destruct Steps as [D [e [u [Pub [Frame [Out Pass]]]]]].
    exists z,r,e,u. split;[exact Sent|]. split;[exact Z|]. split;[exact Pub|]. auto.
Qed.

Theorem AdvanceLeaderSource choose c o :
  nth_element choose -> leader_state c ->
  req_core_advance_leader choose c o /\
  src_core_advance_leader choose c o = leader_result choose c o /\
  let '(d,q) := leader_result choose c o in
  let '(a,growth) := commit_motion choose c in
  leader_state a /\ (growth = true -> direct c (c_commit a)) /\
  if removed a growth then d = reset a phase_follower /\ q = o
  else continuation a o d q.
Proof.
  intros Law L.
  destruct (leader_factor choose c o) as [Action Def].
  pose proof (DecisionSource choose c Law L) as First.
  unfold leader_result. destruct (commit_motion choose c) as [a growth].
  destruct First as [Guard [Result [A [_ [Cert _]]]]].
  destruct (continuation_source a o growth A) as [Safe [E Post]].
  rewrite Def,Action,Result. split;[now split|]. split;[exact E|].
  rewrite <- E. destruct (continue_leader a o growth) as [d q]. auto.
Qed.

Require Export Publication.
Require Import Spec Cpp.

Definition resend c o :=
  let b := set_c_resend c false in
  if c_resend c then src_core_broadcast b o else (b,o).
Definition resend_ids c := if c_resend c then recipients c else [].

Lemma primary_sent c o ns d q :
  leader_state c -> transmitted c o (packets c (c_serial c) ns) d q -> leader_state d.
Proof.
  intros [Opt R K D W P Q G T H] Sent.
  pose proof (IssueOrder _ _ _ _ _ R W P Sent) as Next.
  pose proof (wire_frame _ _ _ _ _ Sent) as Frame.
  constructor;[ | | | |exact (wire_ready _ _ _ _ _ Sent)|exact Next| | | | ];rewrite Frame.
  - exact Opt.
  - now apply retained_flights.
  - destruct K as [A B L X]. constructor;[exact A|exact B|exact L|exact X].
  - exact D.
  - exact Q.
  - exact G.
  - exact T.
  - exact H.
Qed.

Lemma reset_resend c : leader_state c -> leader_state (set_c_resend c false).
Proof.
  intros [Opt R [A B L X] D W P Q G T H].
  constructor;[exact Opt|now apply (same_storage c)|constructor;[exact A|exact B|exact L|exact X]|
    exact D|exact W|exact P|exact Q|exact G|exact T|exact H].
Qed.

Theorem ResendSource c o :
  leader_state c ->
  let b := set_c_resend c false in let ms := packets b (c_serial c) (resend_ids c) in
  (c_resend c = true -> req_core_broadcast b o) /\
  let '(d,q) := resend c o in
  transmitted b o ms d q /\ leader_state d.
Proof.
  intros L b ms. pose proof (reset_resend _ L) as B.
  fold b in B.
  assert (Next : forall d q, transmitted b o ms d q ->
        transmitted b o ms d q /\ leader_state d).
  { intros d q Sent. split;[exact Sent|exact (primary_sent _ _ (resend_ids c) _ _ B Sent)]. }
  unfold resend. fold b. unfold ms,resend_ids in *.
  destruct (c_resend c).
  - destruct (BroadcastSource b o (primary_log _ B) (primary_window _ B)
      (primary_quorum _ B) (primary_goal _ B)) as [Safe Wire].
    split;[auto|]. destruct (src_core_broadcast b o) as [d q]. apply Next. exact Wire.
  - split;[discriminate|]. apply Next. constructor;try reflexivity.
    + exact (primary_window _ B).
    + now rewrite Nat.add_0_r.
    + now rewrite app_nil_r.
    + intros;contradiction.
Qed.

Definition read_pair c o :=
  let '(r,q) := src_pending_read_advance (c_read c) (c_applied c) (c_config c) o in
  (set_c_read c r,q).
Definition read_guard c o := req_pending_read_advance (c_read c) (c_applied c) (c_config c) o.
Definition after_change c o :=
  let '(d,q) := maybe_publish c o in (after_read d,answer_read d q).

Lemma read_preserves c : leader_state c -> leader_state (after_read c).
Proof.
  intro L. unfold after_read. destruct (read_pass c);[|exact L].
  destruct L as [Opt R [A B L X] D W P Q G T H].
  constructor;[exact Opt|now apply (same_storage c)|constructor;[exact A|exact B|exact L|exact X]|
    exact D|exact W|exact P|exact Q|exact G|exact T|reflexivity].
Qed.

Definition publish_and_read c o :=
  if change_enabled c o then
    let '(d,q) := src_core_advance_change c o in read_pair d q
  else read_pair c o.
Definition publish_guard c o :=
  if change_enabled c o then req_core_advance_change c o /\
    let '(d,q) := src_core_advance_change c o in read_guard d q
  else read_guard c o.

Theorem PublishAndRead c o : leader_state c ->
  publish_guard c o /\ publish_and_read c o = after_change c o /\
  let '(z,r) := after_change c o in
  leader_state z /\ exists d q, publication c o d q /\ z = after_read d /\ r = answer_read d q /\
    (read_pass d = true <-> grants_read (c_read d) (c_applied d) (c_config d)).
Proof.
  intro L. destruct (PublicationSource c o L) as [Safe Post].
  unfold publish_guard,publish_and_read,after_change.
  split.
  - destruct (change_enabled c o) eqn:Enabled;[|exact I].
    split;[apply Safe;auto|]. destruct (src_core_advance_change c o);exact I.
  - split.
    + unfold maybe_publish. destruct (change_enabled c o);[|apply read_update].
      rewrite (proj2 (Safe eq_refl)). destruct (change_result c o);apply read_update.
    + destruct (maybe_publish c o) as [d q].
      pose proof (publication_state _ _ _ _ Post) as Primary.
      split;[now apply read_preserves|].
      exists d,q. split;[exact Post|]. split;[reflexivity|]. split;[reflexivity|].
      exact (proj1 (proj2 (ReadSource _ _ _ q (primary_quorum _ Primary) (primary_replies _ Primary)))).
Qed.

Require Export MemberSlot.
Local Opaque ids Quorum.

Lemma finished_replica s pool goals c xs v :
  replica s pool goals c xs v -> c_state c = phase_leader ->
  replica s pool goals (finished_goal c) xs v.
Proof.
  intros R Role. pose proof (replica_office _ _ _ _ _ _ R) as A.
  pose proof (phase_serving _ _ _ _ _ A Role) as L.
  destruct L as [H Cut Own Pipe Mail Policy Target Goal Seq Mask Read].
  apply (same_replica _ _ _ _ _ _ _ _ _ R);try reflexivity;[constructor;auto|now left|].
  apply leader_authority;[exact Role|exact (phase_window _ _ _ _ _ A)|exact (phase_mask _ _ _ _ _ A)|].
  constructor;[exact H|exact Cut|exact Own|exact Pipe| |exact Policy|exact Target| |exact Seq|
    exact Mask|exact Read].
  - apply (traffic_frame _ _ _ _ Mail (incl_refl _));reflexivity.
  - apply (goal_frame _ _ _ Goal);try reflexivity;now right.
Qed.

Definition changes_membership s pool goals v c o d q :=
  exists z ys, coherent z /\ changes_at (here c) s z /\ movement_record s z None /\
    effects_state z pool goals v d q ys /\
    c_state d = phase_leader /\ c_resend d = false /\
    prior_schedule c o d q /\ out_readable q = out_readable o.

Lemma publication_still s pool goals v c o xs d :
  coherent s -> effects_state s pool goals v c o xs ->
  c_state c = phase_leader -> c_resend c = false ->
  (d = c \/ d = finished_goal c) -> changes_membership s pool goals v c o d o.
Proof.
  intros C [R Sent] Leader SentAll Same.
  exists s,xs;split;[exact C|]. split;[apply change_self|]. split;[apply stationary_records|].
  split;[split;[destruct Same as [->| ->];[exact R|now apply finished_replica]|exact Sent]|].
  destruct Same as [->| ->];split;[exact Leader| |exact Leader|];
    split;[exact SentAll| |exact SentAll|];split;[repeat split;reflexivity|reflexivity|
      repeat split;reflexivity|reflexivity].
Qed.
Theorem MembershipReplica s pool goals v c o xs d q :
  coherent s -> effects_state s pool goals v c o xs -> c_state c = phase_leader ->
  c_resend c = false -> leader_state c -> publication c o d q ->
  changes_membership s pool goals v c o d q.
Proof.
  intros C State Leader SentAll Primary [_ _ _ _ Action].
  destruct Action as [[-> ->]|[[-> ->]|[a [joint [Stage [Ready [Can [Allowed [Free [-> [-> _]]]]]]]]]]].
  - exact (publication_still _ _ _ _ _ _ _ _ C State Leader SentAll (or_introl eq_refl)).
  - exact (publication_still _ _ _ _ _ _ _ _ C State Leader SentAll (or_intror eq_refl)).
  - destruct (change_permitted _ _ _ Primary Stage) as [_ [Same _]].
    destruct State as [R Sent]. rewrite (emit_idle _ _ Free) in R.
    assert (Before : replica s (stream pool o) goals a xs v)
      by (destruct Same as [->| ->];[exact R|now apply finished_replica]).
    assert (Role : c_state a = phase_leader) by (destruct Same as [->| ->];exact Leader).
    destruct (WriteMembership _ _ _ _ _ _ _ C Before Role Ready Can Allowed) as [Valid [By [Dec New]]].
    exists (carry s (addition s (key_here a) (config_entry a joint))),
      (xs ++ author_entries (key_here a) [config_entry a joint]).
    split;[exact Valid|]. split;[destruct Same as [->| ->];exact By|]. split.
    { split;[exact Dec|]. split;[reflexivity|].
      apply (metadata_only s (key_here a) (config_entry a joint)). destruct joint;discriminate. }
    split.
    + split;[rewrite emit_active by discriminate;exact New|].
      exact (retain_all _ _ _ C (changed _ _ _ By) Sent).
    + destruct Same as [->| ->];destruct joint;
        (split;[exact Leader|];split;[exact SentAll|];split;[repeat split;reflexivity|reflexivity]).
Qed.

Lemma resend_valid c : leader_state c -> Forall node (resend_ids c).
Proof.
  intro L;unfold resend_ids. destruct (c_resend c);[|constructor].
  exact (voters_valid _ (primary_quorum _ L) (primary_goal _ L)).
Qed.
Theorem ContinueReplica s pool goals v c o xs d q :
  coherent s -> effects_state s pool goals v c o xs -> c_state c = phase_leader ->
  leader_state c -> out_readable o = empty_read_barrier -> continuation c o d q ->
  exists z ys, coherent z /\ changes_at (here c) s z /\ movement_record s z None /\
    scheduled_state z pool goals v d q ys /\ prior_schedule c o d q.
Proof.
  intros C [R Sent] Leader Primary Read [b [r [a [u [Tx [Active [Action [-> [-> [_ Pass]]]]]]]]]].
  pose proof (send_effects _ _ _ _ _ _ _ _ _ (resend_ids c)
    (leader_resend _ _ _ _ _ _ false R Leader) Leader Sent (resend_valid _ Primary) Tx) as Net.
  pose proof (wire_frame _ _ _ _ _ Tx) as Frame.
  pose proof (wire_out _ _ _ _ _ Tx) as Out.
  assert (Before : prior_schedule c o b r) by (rewrite Frame,Out;repeat split;reflexivity).
  destruct (MembershipReplica _ _ _ _ _ _ _ _ _ C Net ltac:(rewrite Frame;exact Leader)
    ltac:(rewrite Frame;reflexivity) Active Action)
    as [z [ys [Z [Change [Dec [[New Valid] [Role [Clear [Prior Answer]]]]]]]]].
  destruct (AnswerReplica _ _ _ _ _ _ _ Z New Role ltac:(now rewrite Answer,Out) Pass)
    as [Next Report].
  exists z,ys;split;[exact Z|]. split;[rewrite Frame in Change;exact Change|]. split;[exact Dec|].
  split.
  - constructor;[split;[exact Next|unfold answer_read;destruct (read_pass a);exact Valid]|exact Report|].
    intro;unfold after_read;destruct (read_pass a);exact Clear.
  - apply (prior_add _ _ _ _ _ _ (prior_add _ _ _ _ _ _ Before Prior)).
    unfold after_read,answer_read;destruct (read_pass a);repeat split;reflexivity.
Qed.

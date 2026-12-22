Require Export Step Leader.

Record offering c : Prop := {
  offer_data : sendable c;
  offer_gate : open_gate c;
  offer_idle : c_resend c = false;
  offer_cursors : cursors c;
  offer_frontier : frontier_bound c (c_last c)
}.

Definition offered c ps d q :=
  staged c ps (stage_data c ps) /\
  transmitted (stage_data c ps) (set_out_io empty_effects (data_write c ps))
    (data_packets c ps) d q.

Lemma offer_frame c ps d q : offered c ps d q ->
  d = with_flights (with_log c (c_last c + length ps) (c_log (stage_data c ps)))
                   (c_serial d) (c_replication d).
Proof.
  intros [[Stage _ _ _] [Frame _ _ _ _ _ _ _ _]].
  rewrite Stage in Frame. exact Frame.
Qed.

Lemma offer_bounds c ps d q : offering c -> admissible c ps -> offered c ps d q ->
  leader_bounds d (c_last c) /\ open_gate d /\ c_state d = phase_leader /\
  c_resend d = false /\ member d = true /\ ~fresh_io q.
Proof.
  intros [[Opt Log Window Voters G Id Dur] Open Idle Position Bound] Can Offer.
  pose proof (offer_frame _ _ _ _ Offer) as Frame.
  destruct Offer as [Stage Wire].
  pose proof (wire_frame _ _ _ _ _ Wire) as Sent.
  destruct (stage_fields _ _ _ Stage) as [_ [_ [_ [_ [Rep _]]]]].
  destruct Can as [Role Size Member Room Phase Payload].
  assert (Valid : retained d).
  { rewrite Sent. apply retained_flights, (stage_valid _ _ _ Stage). }
  assert (Limit : frontier_bound d (c_last c)).
  { intros i I. unfold frontier_at.
    assert (OptD : c_opt d = c_opt c) by (rewrite Frame; reflexivity).
    assert (DurD : c_durable d = c_durable c) by (rewrite Frame; reflexivity).
    rewrite OptD, DurD, (wire_matches _ _ _ _ _ Wire _ I), Rep. apply Bound; auto. }
  split.
  - constructor; auto.
    + rewrite Frame. apply Nat.le_add_r.
    + exact (wire_ready _ _ _ _ _ Wire).
    + rewrite Frame. exact (identity_ok _ Opt).
    + rewrite Frame. exact Voters.
    + rewrite Frame. destruct Position as [A B E D].
      constructor; auto. change (c_commit c <= c_last c + length ps). lia.
    + rewrite Frame. exact (cursor_tip _ Position).
    + rewrite Frame. exact (budget_ok _ Opt).
  - rewrite Frame, (wire_out _ _ _ _ _ Wire).
    split; [exact Open|]. split; [exact Role|]. split; [exact Idle|]. split; [exact Member|].
    unfold fresh_io. discriminate.
Qed.

(* The previous frontier is still the only possible source of a decision.
   Neither submission nor transmission is a disk completion. An independent
   read or application can be delivered by the same step. *)
Record proposal_post choose c ps d q : Prop := {
  proposal_actions : exists a o,
    offered c ps a o /\
    (decides choose a = true -> direct a (candidate choose a)) /\
    scheduled (after_read (at_commit choose a)) (answer_read a o) d q;
  proposal_io : out_io q = data_write c ps;
  proposal_sends : out_sends q = data_packets c ps;
  proposal_durable : c_durable d = c_durable c;
  proposal_commit : c_commit c <= c_commit d <= c_last c;
  proposal_matches : forall i, node i -> matched (c_replication d) i = matched (c_replication c) i;
  proposal_log : c_last d = c_last c + length ps /\ c_log d = c_log (stage_data c ps);
  proposal_retained : retained d;
  proposal_cursors : cursors d;
  proposal_window : rep_ok (c_replication d);
  proposal_frame : d = set_c_dispatched
    (set_c_read (set_c_commit
      (with_flights (with_log c (c_last c + length ps) (c_log d)) (c_serial d) (c_replication d))
        (c_commit d)) (c_read d)) (c_dispatched d)
}.

Lemma action_fields choose a o d q :
  (decides choose a = true -> direct a (candidate choose a)) ->
  let b := after_read (at_commit choose a) in
  retained b -> cursors b -> scheduled b (answer_read a o) d q ->
  retained d /\ cursors d /\ c_commit d = c_commit b /\ c_commit a <= c_commit d /\
  out_sends q = out_sends o /\ out_io q = out_io o /\
  d = set_c_dispatched (set_c_read (set_c_commit a (c_commit d)) (c_read d)) (c_dispatched d).
Proof.
  intros Decision b Log Position Schedule.
  destruct (ApplicationProgress _ _ _ _ Schedule Position) as [R [_ [Commit [_ [IO [Sends _]]]]]].
  assert (Old : c_commit a <= c_commit b).
  { unfold b,after_read,at_commit. destruct (decides choose a) eqn:E.
    - specialize (Decision eq_refl). destruct Decision as [H _ _ _].
      destruct (read_pass _); apply Nat.lt_le_incl;exact H.
    - destruct (read_pass _);apply le_n. }
  split.
  - destruct Schedule; [exact Log|]. destruct Log. constructor; auto.
  - split; auto. split; auto. split; [lia|]. rewrite Sends,IO.
    split; [unfold answer_read;destruct (read_pass a);reflexivity|].
    split; [unfold answer_read;destruct (read_pass a);reflexivity|].
    destruct Schedule; unfold b,after_read,at_commit; destruct (decides choose a);
      destruct (read_pass _); reflexivity.
Qed.
Theorem ProposalStep choose c ps old :
  nth_element choose -> offering c -> admissible c ps ->
  step_ok choose c (OnProposals (mk_proposals ps)) old /\
  let '(d,q,s) := step choose c (OnProposals (mk_proposals ps)) old in
  s = status_ok /\ proposal_post choose c ps d q.
Proof.
  intros Law Valid Can.
  destruct (ProposalHandler c ps empty_effects (offer_data _ Valid)
    (offer_gate _ Valid) eq_refl) as [Safe Handler].
  destruct (src_core_handle_proposals c (mk_proposals ps) empty_effects)
     as [[a o] s] eqn:H.
  destruct Handler as [Status Post]. rewrite (proj2 (proposal_criteria _ _) Can) in Status.
  subst s. change (offered c ps a o) in Post.
  destruct (offer_bounds _ _ _ _ Valid Can Post)
    as [Bounds [Gate [Role [Idle [Voter Busy]]]]].
  destruct (LeaderWriteSource _ _ _ _ Law Bounds Gate Role Idle Voter Busy)
    as [Def [Decision [Limit [Log [Position Schedule]]]]].
  assert (Live : stopped c = false) by
    (unfold stopped; rewrite (proposal_role _ _ Can); reflexivity).
  assert (Admit : excluded c (OnProposals (mk_proposals ps)) = false).
  { unfold excluded, src_write_barrier_blocked. rewrite (offer_gate _ Valid). reflexivity. }
  destruct (RunStep choose c _ old a o status_ok Live Admit Safe H (fun _ => Def))
    as [Check E].
  rewrite E. unfold finish, stopped. rewrite Role.
  destruct (src_core_advance choose a o) as [d q].
  split; [exact Check|]. split; [reflexivity|].
  destruct (action_fields choose a o d q Decision Log Position Schedule)
    as [R [C [Commit [Monotone [Sent [IO Frame]]]]]].
  pose proof (offer_frame _ _ _ _ Post) as Before.
  destruct Post as [Stage Wire].
  pose proof (wire_out _ _ _ _ _ Wire) as Output.
  constructor.
  - exists a,o. split; [now split|now split].
  - rewrite IO,Output. reflexivity.
  - rewrite Sent,Output. reflexivity.
  - rewrite Frame,Before. reflexivity.
  - assert (Previous : c_commit a = c_commit c) by (rewrite Before; reflexivity).
    lia.
  - intros i I.
    assert (Peers : c_replication d = c_replication a) by (rewrite Frame; reflexivity).
    destruct (stage_fields _ _ _ Stage) as [_ [_ [_ [_ [Rep _]]]]].
    now rewrite Peers, (wire_matches _ _ _ _ _ Wire _ I), Rep.
  - rewrite Frame,Before. split;reflexivity.
  - exact R.
  - exact C.
  - rewrite Frame. exact (wire_ready _ _ _ _ _ Wire).
  - rewrite Frame, Before. reflexivity.
Qed.

Theorem AcceptedProposal choose c ps old d q :
  offering c ->
  step choose c (OnProposals (mk_proposals ps)) old = (d,q,status_ok) ->
  admissible c ps.
Proof.
  intros Valid Executed. rewrite StepSource in Executed.
  unfold transition in Executed.
  destruct (stopped c); [discriminate|]. destruct (excluded c _); [discriminate|].
  cbn [handle] in Executed.
  destruct (ProposalHandler c ps empty_effects (offer_data _ Valid)
    (offer_gate _ Valid) eq_refl) as [_ Handler].
  destruct (src_core_handle_proposals c (mk_proposals ps) empty_effects)
    as [[a o] s] eqn:H.
  unfold finish in Executed. destruct (stopped a); [discriminate|].
  destruct (src_core_advance choose a o) as [u w]. injection Executed as _ _ E.
  apply proposal_criteria. now rewrite <- (proj1 Handler).
Qed.

Require Export Window.
Require Import Cpp Spec Masks Threshold Contracts.

Local Opaque ids.

Definition family cfg := Sets (ids (cfg_voters cfg)) (ids (cfg_next cfg)).
Definition candidate choose c :=
  cpp_index choose (peer_matches (c_replication c)) (opt_self (c_opt c)) (c_durable c)
    (cfg_voters (c_config c)) (cfg_next (c_config c)).
Definition acknowledgers c k :=
  responders (cfg_voters (c_config c)) (cfg_next (c_config c))
    (peer_matches (c_replication c)) (opt_self (c_opt c)) (c_durable c) k.
Definition frontier_at c i :=
  if i =? opt_self (c_opt c) then c_durable c else matched (c_replication c) i.
Definition frontier_bound c bound := forall i, node i -> frontier_at c i <= bound.

Lemma voter_ack c k i :
  In i (acknowledgers c k) <->
  (In i (ids (cfg_voters (c_config c))) \/ In i (ids (cfg_next (c_config c)))) /\
  k <= frontier_at c i.
Proof. apply responders_spec. Qed.

Lemma ack_node c k i : In i (acknowledgers c k) -> node i /\ k <= frontier_at c i.
Proof. rewrite voter_ack, !ids_spec. tauto. Qed.

Lemma quorum_member cfg replies :
  Quorum (family cfg) replies = true -> exists i, In i replies.
Proof.
  intro Q. unfold family in Q. rewrite FamilyInterpretation in Q.
  specialize (Q _ (or_introl eq_refl)).
  destruct (filter (contains replies) (ids (cfg_voters cfg))) as [|i tail] eqn:E;
    [cbn [length] in Q;lia|].
  exists i. assert (H : In i (filter (contains replies) (ids (cfg_voters cfg))))
    by (rewrite E; now left).
  now rewrite filter_In, contains_spec in H; destruct H.
Qed.

Lemma candidate_bound choose c end_index :
  nth_element choose -> quorum_ok (c_config c) -> node (opt_self (c_opt c)) ->
  frontier_bound c end_index ->
  candidate choose c <= end_index /\
  Quorum (family (c_config c)) (acknowledgers c (candidate choose c)) = true.
Proof.
  intros Law [V [Live Next]] Self Bound.
  pose proof (Committable choose _ _ (peer_matches (c_replication c)) _
    (c_durable c) (candidate choose c) Law V Live Next Self (le_n _)) as Q.
  split; [|exact Q].
  destruct (quorum_member _ _ Q) as [i I].
  apply ack_node in I. specialize (Bound i (proj1 I)). lia.
Qed.

Definition decides choose c :=
  negb (c_commit c =? c_last c) &&
  (c_commit c <? candidate choose c) &&
  (src_core_term_at c (candidate choose c) =? hard_term (c_hard c)).

Record direct c k : Prop := {
  decision_advances : c_commit c < k;
  decision_current : src_core_term_at c k = hard_term (c_hard c);
  decision_in_log : k <= c_last c;
  decision_quorum : Quorum (family (c_config c)) (acknowledgers c k) = true
}.

Theorem CommitSource choose c upper :
  nth_element choose -> retained c -> rep_ok (c_replication c) ->
  node (opt_self (c_opt c)) -> quorum_ok (c_config c) -> frontier_bound c upper ->
  upper <= c_last c ->
  req_core_advance_commit choose c /\
  src_core_advance_commit choose c =
    (if decides choose c then (set_c_commit c (candidate choose c), true) else (c,false)) /\
  (decides choose c = true -> direct c (candidate choose c) /\ candidate choose c <= upper).
Proof.
  intros Law R Window Self Config Bounds End.
  destruct (candidate_bound _ _ _ Law Config Self Bounds) as [Bound Q].
  split.
  - unfold req_core_advance_commit. destruct (Nat.eqb _ _); [exact I|].
    split; [exact Config|]. split; [auto|]. split; [apply peer_extent;auto|].
    intros. apply term_defined;auto.
  - unfold decides, src_core_advance_commit. cbn [idx_value]. fold (candidate choose c).
    destruct (c_commit c =? c_last c); [split; [reflexivity|discriminate]|].
    rewrite Nat.ltb_antisym. destruct (Nat.leb_spec0 (candidate choose c) (c_commit c));
      [split; [reflexivity|discriminate]|].
    destruct (Nat.eqb_spec (src_core_term_at c (candidate choose c)) (hard_term (c_hard c)));
      split; try reflexivity; [intro;split; [constructor;auto;lia|auto]|discriminate].
Qed.

Corollary RemoteOnlySource choose c upper :
  nth_element choose -> retained c -> rep_ok (c_replication c) ->
  node (opt_self (c_opt c)) -> quorum_ok (c_config c) -> frontier_bound c upper ->
  upper <= c_last c -> decides choose c = true -> c_durable c < candidate choose c ->
  ~In (opt_self (c_opt c)) (acknowledgers c (candidate choose c)) /\
  Quorum (family (c_config c)) (acknowledgers c (candidate choose c)) = true.
Proof.
  intros Law R W Self C Bound End Dec Behind. split.
  - rewrite voter_ack. unfold frontier_at. rewrite Nat.eqb_refl. lia.
  - exact (proj2 (candidate_bound choose c upper Law C Self Bound)).
Qed.

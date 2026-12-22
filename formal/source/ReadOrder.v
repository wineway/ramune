Require Export CallHistory.
Local Opaque ids Quorum tip.

Definition reads_through h a i id :=
  decided_index id <= i /\
  firstn (decided_index id) (tapes h (deciding_as id)) =
  firstn (decided_index id) (tapes h a).

Lemma enough_at_barrier s m voters k :
  registry s -> evidence_read s m voters k ->
  forall id, In id (preceding s (marked m)) ->
    reads_through s (caller_of m) (position (proof_decision m)) id.
Proof.
  intros R [Begin [QuorumOK [Replies Bound]]] id Prior.
  unfold preceding in Prior. rewrite <-in_rev,in_map_iff in Prior.
  destruct Prior as [d [<- Earlier]]. rewrite filter_In,Nat.ltb_lt in Earlier.
  destruct Earlier as [D Time]. pose proof (proj1 (proj2 Begin)) as Base.
  pose proof (ReadProjection s m voters (position (proof_decision m)) R
    (conj Begin (conj QuorumOK (conj Replies (le_n _))))) as Confirm.
  destruct (proj2 (proj2 Confirm) d D Time) as [High Same].
  split;[exact High|].
  exact (equal_view _ _ _ _ (contents_exact _ R)
    (decision_owner _ _ (all_direct _ R _ D))
    (decision_owner _ _ (all_direct _ R _ Base)) Same).
Qed.

(* The invocation must be in this prefix, including when a single-node
   read opens and returns in one call. A later request cannot justify it. *)
Definition ordered_read (s : world) prefix n epoch r k :=
  exists prior choose c old d q rest m voters,
    prefix = prior ++ run_core n choose c OnReadRequest old d q status_ok :: rest /\
    here c = n /\ term c = epoch /\ S (c_serial c) = rd_round r /\
    c_commit c = rd_index r /\ c_last c = shape_at m /\
    used s (campaign_id epoch n) (rd_round r) m /\
    rd_index r = position (proof_decision m) /\ rd_index r <= k /\
    evidence_read s m voters k /\ TTiming s (reported m voters k) /\
    successful_read s (reported m voters k) /\
    commitments prior = preceding s (marked m) /\
    forall id, In id (commitments prior) ->
      reads_through s (campaign_id epoch n) (rd_index r) id.

Theorem ReadOrder setup gid g prefix more cluster z trace n epoch r k :
  simulates setup gid g (prefix++more) cluster z trace ->
  In (n,read_out epoch r k) (labels_of prefix) ->
  ordered_read z prefix n epoch r k.
Proof.
  intros Sim Answer.
  destruct (RelatedPrefix _ _ _ _ _ _ _ _ Sim)
    as [cur [s [events [Then [After [Pre Cut]]]]]].
  destruct (now_related _ _ _ _ _ _ _ Then) as [Group Play].
  pose proof (group_world _ _ _ Group) as C.
  pose proof (archive_ok _ C) as R.
  pose proof (archive_ok _ (group_world _ _ _ (proj1 (now_related _ _ _ _ _ _ _ Sim)))) as Z.
  destruct (In_nth_error _ _ Answer) as [i At].
  destruct (SuccessfulRead _ _ _ _ _ _ _ _ R Play At) as [m [voters [U [_ [Index [E _]]]]]].
  destruct (InvocationOrder _ _ _ _ _ _ _ _ _ Then (proj1 U))
    as [prior [action [rest [Eq [Call Early]]]]].
  rewrite (Cut _ (Nat.le_trans _ _ _ (proj1 (proj1 E)) (Nat.le_succ_diag_r _))) in Early.
  pose proof (earlier_read _ _ _ _ _ R (future_stage _ _ After) E) as Evidence.
  destruct (RealReadAction _ _ Call) as [p [choose [c [old [d [q [-> Name]]]]]]].
  pose proof (proj1 (proj2 (PrefixVerified _ _ _ _ _ _ _ Then))) as Valid.
  rewrite Eq,Forall_app in Valid.
  pose proof (proj1 (Forall_inv (proj2 Valid))) as Id.
  change (here c = p) in Id.
  unfold mark_id,key_here in Name;cbn [fst snd] in Name;rewrite (proj2 U) in Name.
  injection Name as T N Round Pos Tip. assert (P : p = n) by congruence.
  subst p. rewrite <-N in Eq.
  exists prior,choose,c,old,d,q,rest,m,voters.
  split;[exact Eq|]. split;[now symmetry|]. split;[now symmetry|]. split;[now symmetry|].
  split;[congruence|]. split;[now symmetry|]. split;[exact (prior_call _ _ _ _ _ After U)|].
  split;[exact Index|]. split;[rewrite Index;exact (proj2 (proj2 (proj2 E)))|].
  split;[exact Evidence|]. split;[exact (proj2 (proj2 (RegistryProjection _ Z)) _)|].
  split;[exact (ReadProjection _ _ _ _ Z Evidence)|]. split;[exact Early|].
  rewrite Early,Index,<-(proj2 U). exact (enough_at_barrier _ _ _ _ Z Evidence).
Qed.

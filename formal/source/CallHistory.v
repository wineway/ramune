Require Export ObservationSafety.
Local Opaque ids Quorum tip.

Definition portion {A} (a : option A) := match a with Some x => [x] | None => [] end.
Definition queries actions := flat_map (fun a => portion (query_of a)) actions.
Definition commitments actions := flat_map (fun a => portion (commit_of a)) actions.
Definition preceding (s : scene) t :=
  rev (map verdict_id (filter (fun d => decision_time d <? t) (decisions s))).

(* Erase time and private evidence. The remaining lists are exactly those
   obtained by inspecting concrete calls, in the same order and count. *)
Theorem RawRecords setup gid g actions cluster s events :
  simulates setup gid g actions cluster s events ->
  queries actions = rev (map mark_id (invocations s)) /\
  commitments actions = rev (map verdict_id (decisions s)).
Proof.
  intro Sim. induction Sim as [Boot|actions before s events action next z trace Old IH Step Move Prefix Play].
  - now split.
  - destruct IH as [Reads Votes].
    destruct (verified_records _ _ _ _ _ Move) as [Commit Query].
    unfold queries,commitments in *. rewrite !flat_map_app,Reads,Votes.
    cbn [flat_map]. split.
    + destruct (query_of action) as [id|].
      * destruct Query as [tag [m [Calls [Name Time]]]]. rewrite Calls;cbn [map rev].
        now rewrite Name.
      * rewrite Query;apply app_nil_r.
    + destruct (commit_of action) as [id|].
      * destruct Commit as [d [Dec [Name Time]]]. rewrite Dec;cbn [map rev].
        now rewrite Name.
      * rewrite Commit;apply app_nil_r.
Qed.

Lemma recent_decision (s z : world) vote t :
  decision_change s z vote -> t <= S (moment s) -> preceding z t = preceding s t.
Proof.
  unfold preceding. destruct vote as [id|];[|intros E _;now rewrite E].
  intros [d [Dec [_ Time]]] Bound.
  rewrite Dec. cbn [filter]. now rewrite (proj2 (Nat.ltb_ge (decision_time d) t) ltac:(lia)).
Qed.
Lemma select_every {A} (f : A -> bool) xs : (forall d, In d xs -> f d = true) -> filter f xs = xs.
Proof.
  intro All. induction xs as [|x xs IH];[reflexivity|].
  cbn [filter];rewrite (All _ (or_introl eq_refl)). f_equal.
  apply IH;intros d I;apply All;now right.
Qed.
Lemma before_now s :
  registry s -> preceding s (S (moment s)) = rev (map verdict_id (decisions s)).
Proof.
  intro R. unfold preceding. f_equal;f_equal.
  apply select_every. intros d D;apply Nat.ltb_lt.
  pose proof (commit_times _ _ _ (backed_by_media _ R) _ D). lia.
Qed.

Definition comes_from actions (s : world) tag m :=
  exists prior action rest, actions = prior ++ action::rest /\
    query_of action = Some (mark_id (tag,m)) /\ commitments prior = preceding s (marked m).

Theorem InvocationOrder setup gid g actions cluster s events tag m :
  simulates setup gid g actions cluster s events ->
  In (tag,m) (invocations s) -> comes_from actions s tag m.
Proof.
  intro Sim. induction Sim as [Boot|actions before s events action next z trace Old IH Step Move Prefix Play].
  - intro;contradiction.
  - destruct (verified_records _ _ _ _ _ Move) as [Commit Query].
    pose proof (group_world _ _ _ (proj1 (now_related _ _ _ _ _ _ _ Old))) as C.
    assert (Prior : In (tag,m) (invocations s) -> comes_from (actions ++ [action]) z tag m).
    { intro A. destruct (IH A) as [pre [call [more [List [Name Votes]]]]].
      exists pre,call,(more ++ [action]). split;[rewrite List,<-app_assoc;reflexivity|].
      split;[exact Name|]. rewrite Votes. symmetry. apply (recent_decision _ _ _ _ Commit).
      pose proof (proj1 (calls_started _ C _ _ A));lia. }
    destruct (query_of action) as [id|] eqn:Ask.
    + destruct Query as [j [r [Change [Name Time]]]].
      rewrite Change. intros [Equal|A];[|now apply Prior]. injection Equal as -> ->.
      exists actions,action,[];split;[reflexivity|]. split;[congruence|].
      rewrite Time,(recent_decision _ _ _ _ Commit (le_n _)),(before_now _ (archive_ok _ C)).
      exact (proj2 (RawRecords _ _ _ _ _ _ _ Old)).
    + rewrite Query;exact Prior.
Qed.
Lemma pop_call setup gid g prefix action cluster z trace :
  simulates setup gid g (prefix++[action]) cluster z trace ->
  exists before s events,
    simulates setup gid g prefix before s events /\
    future s z /\ prefix_of events trace /\
    forall i, i <= S (moment s) -> preceding s i = preceding z i.
Proof.
  intro Sim. remember (prefix++[action]) as actions eqn:E.
  destruct Sim as [Boot|actions before s events a next z trace Old Step Move Prefix Play].
  - symmetry in E;apply app_eq_nil in E;intuition discriminate.
  - apply app_inj_tail in E as [-> ->].
    exists before,s,events. split;[exact Old|].
    split;[exact (changed _ _ _ (verified_change _ _ _ _ _ Move))|].
    split;[exact Prefix|]. intros i I. symmetry.
    exact (recent_decision _ _ _ _ (proj1 (verified_records _ _ _ _ _ Move)) I).
Qed.

Theorem RelatedPrefix setup gid g prefix more cluster z trace :
  simulates setup gid g (prefix++more) cluster z trace ->
  exists before s events,
    simulates setup gid g prefix before s events /\
    future s z /\ prefix_of events trace /\
    forall i, i <= S (moment s) -> preceding s i = preceding z i.
Proof.
  revert cluster z trace. induction more using rev_ind;intros cluster z trace Sim.
  - rewrite app_nil_r in Sim. exists cluster,z,trace.
    split;[exact Sim|]. split;[apply same_future|]. split;[apply prefix_self|auto].
  - rewrite app_assoc in Sim. destruct (pop_call _ _ _ _ _ _ _ _ Sim)
      as [mid [w [steps [Next [After [First Cut]]]]]].
    destruct (IHmore _ _ _ Next) as [before [s [events [Earlier [Prior [Init Keep]]]]]].
    exists before,s,events. split;[exact Earlier|].
    split.
    + constructor.
      * exact (onward_trans _ _ _ (future_stage _ _ Prior) (future_stage _ _ After)).
      * exact (incl_tran (future_reads _ _ Prior) (future_reads _ _ After)).
    + split;[exact (prefix_extend _ _ _ Init First)|]. intros i I.
      rewrite (Keep i I). apply Cut. pose proof (later _ _ (future_stage _ _ Prior));lia.
Qed.

Theorem RealReadAction action id : query_of action = Some id ->
  exists n choose c old d q, action = run_core n choose c OnReadRequest old d q status_ok /\
    id = read_at (key_here c) (S (c_serial c)) (c_commit c) (c_last c).
Proof.
  destruct action as [n choose c e old d q status| |];try discriminate.
  destruct e;try discriminate. cbn [query_of source_query].
  destruct (Nat.eqb_spec status status_ok) as [->|];[|discriminate].
  intro H. injection H as <-. exists n,choose,c,old,d,q;now split.
Qed.

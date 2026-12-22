Require Export ReadOrder.
Require Import Contracts Threshold.
Local Opaque ids Quorum tip.

(* Identify the actual call, the batch offset, and the submitted I/O.
   No client identifiers, uniqueness of payloads or retries are assumed. *)
Definition actual_input action a i e :=
  exists choose c ps old d q j p,
    action = run_core (nominee a) choose c (OnProposals (mk_proposals ps)) old d q status_ok /\
    key_here c = a /\ nth_error ps j = Some p /\ i = c_last c + 1 + j /\
    e = datum (term c) p /\ proposal_post choose c ps d q /\
    out_io q = data_write c ps /\ out_sends q = data_packets c ps.

Lemma offer_preconditions choose c ps d q :
  local_transition choose c (OnProposals (mk_proposals ps)) d q status_ok ->
  quiescent c -> offering c /\ admissible c ps.
Proof.
  intros Step Idle. inversion Step as [| | |b r f o status Start Call Event Live Advance Move];subst.
  pose proof (proj1 Start) as Valid.
  pose proof (may_start _ _ Start eq_refl) as Open.
  pose proof (proj1 (proj1 (proj2 Event)) eq_refl) as Can.
  split;[|exact Can]. constructor;[exact (state_send _ Valid)|exact Open|now apply Idle|
    exact (state_cursors _ Valid)|].
  exact (frontier_last _ (state_primary _ Valid (proposal_role _ _ Can))).
Qed.

Definition checks_inputs action :=
  forall a i e, offered_slot (offer_of action) a i e -> actual_input action a i e.

Lemma actual_proposal n choose c ps old d q :
  nth_element choose -> quiescent c ->
  call_verified (run_core n choose c (OnProposals (mk_proposals ps)) old d q status_ok) ->
  checks_inputs (run_core n choose c (OnProposals (mk_proposals ps)) old d q status_ok).
Proof.
  intros Law Idle [Id [_ [Call [Step _]]]] a i e.
  cbn [offer_of source_offer]. rewrite Nat.eqb_refl.
  intros [Eq [j [p [At [Index ->]]]]]. change (key_here c = a) in Eq;subst a.
  destruct (offer_preconditions _ _ _ _ _ Step Idle) as [Ready Pass].
  pose proof (proj2 (ProposalStep _ _ _ old Law Ready Pass)) as Post. rewrite Call in Post.
  destruct Post as [_ Proof]. exists choose,c,ps,old,d,q,j,p.
  split;[now rewrite <-Id|]. split;[reflexivity|]. split;[exact At|].
  split;[exact Index|]. split;[reflexivity|]. split;[exact Proof|].
  split;[exact (proposal_io _ _ _ _ _ Proof)|exact (proposal_sends _ _ _ _ _ Proof)].
Qed.

Lemma step_inputs gid s g action next :
  related_group gid s g -> takes g action next -> call_verified action -> checks_inputs action.
Proof.
  intros Group Step Valid. destruct Step as [n c v prior choose ev old d q status N Site Law Rest| |].
  2,3: intros a i e Bad;contradiction.
  destruct ev as [|[ps]| | | | | | | | | | ];try solve [intros a i entry Bad;contradiction].
  destruct (Nat.eq_dec status status_ok) as [->|Bad].
  2: { intros a i e. cbn [offer_of]. rewrite (no_offer _ _ _ Bad). contradiction. }
  refine (actual_proposal _ _ _ _ _ _ _ Law _ Valid).
  destruct (present_core _ _ _ _ _ (group_sites _ _ _ Group _ N)) as [goals [xs R]].
  rewrite Site in R. cbn [engine backend] in R.
  now destruct R.
Qed.

Theorem AcceptedInputs setup gid g actions cluster s events :
  simulates setup gid g actions cluster s events -> Forall checks_inputs actions.
Proof.
  intro H. induction H as [|actions before s events action next z trace Old IH Step Move Prefix Play].
  - constructor.
  - apply Forall_app. split;[exact IH|]. constructor;[|constructor].
    exact (step_inputs _ _ _ _ _ (proj1 (now_related _ _ _ _ _ _ _ Old))
      Step (verified_action _ _ _ _ _ Move)).
Qed.
Definition input_at actions a i e k :=
  exists action, nth_error actions k = Some action /\ offered_slot (offer_of action) a i e.

Lemma input_bound actions a i e k : input_at actions a i e k -> k < length actions.
Proof. intros [action [At _]]. apply nth_error_Some;congruence. Qed.

Lemma input_next actions action a i e k :
  input_at (actions ++ [action]) a i e k <->
    input_at actions a i e k \/ (k = length actions /\ offered_slot (offer_of action) a i e).
Proof.
  split.
  - intros [x [At Given]]. destruct (lt_dec k (length actions)).
    + rewrite nth_error_app1 in At by assumption. left;now exists x.
    + rewrite nth_error_app2 in At by lia.
      destruct (k-length actions) as [|[|j]] eqn:Index;try discriminate.
      injection At as <-. right;split;[lia|exact Given].
  - intros [Old|[-> New]].
    + pose proof (input_bound _ _ _ _ _ Old) as Bound. destruct Old as [x [At Given]].
      exists x. rewrite nth_error_app1 by assumption. now split.
    + exists action. rewrite nth_error_app2,Nat.sub_diag by lia. now split.
Qed.

(* One occurrence in the concrete history for each newly authored data
   slot, even when two callers supply identical bytes. *)
Theorem InputHistory setup gid g actions cluster s events a i e :
  simulates setup gid g actions cluster s events ->
  (authored_data s a i e <-> exists k, input_at actions a i e k) /\
  (forall j k, input_at actions a i e j -> input_at actions a i e k -> j = k).
Proof.
  intro H. induction H as [|actions before s events action next z trace Old IH Step Move Prefix Play].
  - split.
    + split;[intros [Bad _];contradiction|].
      intros [k K]. pose proof (input_bound _ _ _ _ _ K) as Bound. cbn in Bound;lia.
    + intros j k J. pose proof (input_bound _ _ _ _ _ J) as Bound. cbn in Bound;lia.
  - destruct IH as [[Witness Fact] Unique].
    destruct (verified_offers _ _ _ _ _ Move) as [Only New].
    pose proof (persists _ _ (changed _ _ _ (verified_change _ _ _ _ _ Move))) as G.
    split.
    + split.
      * intro E. destruct (Only _ _ _ E) as [Past|Now].
        -- destruct (Witness Past) as [k K]. exists k. apply input_next;now left.
        -- exists (length actions). apply input_next. right;now split.
      * intros [k K]. apply input_next in K. destruct K as [Past|[_ Now]].
        -- exact (keep_data _ _ _ _ _ G (Fact (ex_intro _ k Past))).
        -- exact (proj1 (New _ _ _ Now)).
    + intros j k J K. apply input_next in J,K.
      destruct J as [J|[-> J]],K as [K|[-> K]];[now apply Unique| | |reflexivity].
      * exfalso. exact (proj2 (New _ _ _ K) (Fact (ex_intro _ j J))).
      * exfalso. exact (proj2 (New _ _ _ J) (Fact (ex_intro _ k K))).
Qed.
Lemma span_effect n node_id ev d q status span :
  In (n,span_out span) (at_site node_id (step_notices ev d q status)) ->
  span = out_apply q /\ out_apply q <> empty_application.
Proof.
  unfold at_site. rewrite in_map_iff. intros [label [Eq I]]. injection Eq as _ ->.
  unfold step_notices in I. cbn zeta in I. rewrite !in_app_iff in I.
  destruct I as [Done|[Restore|[Read|Span]]].
  - destruct (truth (completed_at ev status));[destruct Done as [E|[]];discriminate|contradiction].
  - unfold recovery_notice in Restore. destruct (out_restore q);
      [destruct Restore as [E|[]];discriminate|contradiction].
  - destruct (truth (rd_round (out_readable q)));[destruct Read as [E|[]];discriminate|contradiction].
  - destruct (truth (app_first (out_apply q))) eqn:Sent;[|contradiction].
    destruct Span as [E|[]]. injection E as <-. split;[reflexivity|].
    intro Blank;rewrite Blank in Sent;discriminate.
Qed.

Lemma earlier_batch action a i e n span j :
  call_verified action -> actual_input action a i e ->
  In (n,span_out span) (output_labels action) -> nth_error (app_batch span) j = Some e ->
  app_first span + j < i.
Proof.
  intros Valid [choose [c [ps [old [d [q [k [p [-> [_ [_ [Index [_ [Post _]]]]]]]]]]]]]] Emitted At.
  destruct Valid as [_ [_ [_ [_ [_ [_ [Position [xs [Log [_ Step]]]]]]]]]].
  destruct (span_effect _ _ _ _ _ _ _ Emitted) as [-> Nonempty].
  destruct Step as [[Bad _]|[_ [[Low High] [_ [_ Body]]]]];[contradiction|].
  assert (Bound : j < length (app_batch (out_apply q))) by (apply nth_error_Some;congruence).
  rewrite Body in Bound|-*. cbn [app_batch app_first] in Bound|-*.
  pose proof (display_length _ _ Log) as Size. pose proof (cursor_tip _ Position).
  rewrite interval_size in Bound by lia.
  pose proof (proposal_commit _ _ _ _ _ Post). lia.
Qed.

Lemma observed_origin (s : world) events labels k n span j e :
  registry s -> playback_of s labels events ->
  nth_error labels k = Some (n,span_out span) ->
  nth_error (app_batch span) j = Some e -> entry_type e = kind_data ->
  exists a, authored_data s a (app_first span + j) e.
Proof.
  intros R Play At Item Data.
  destruct (SpanSafety _ _ _ _ _ _ R Play At) as [d [[D _] [_ Each]]].
  destruct (Each _ _ Item) as [[Pos High] Bytes].
  pose proof (decision_owner _ _ (all_direct _ R _ D)) as A.
  pose proof (decision_bounds _ _ (all_direct _ R _ D)) as [_ [L H]].
  set (i := app_first span + j) in *.
  assert (Range : 1 <= i <= tip s (custodian d)) by lia.
  destruct (origin _ _ _ (provenance _ R) A Range) as [Win [[_ [End _]] [Start _]]].
  exists (who s (custodian d) i). split;[exact Win|]. split;[now split|].
  split;[rewrite <- (contents_exact _ R _ A _ Range);now symmetry|exact Data].
Qed.
Definition prior_input s actions prefix i e :=
  exists a k action,
    authored_data s a i e /\ nth_error prefix k = Some action /\
    actual_input action a i e /\ input_at actions a i e k /\
    forall other, input_at actions a i e other -> other = k.

(* An accepted proposal can trigger application of an older committed
   interval in the same call. None of that call's own new bytes can
   occupy a position in the interval. *)
Theorem ProposalOrder setup gid g prefix emit more cluster s events n span j e :
  simulates setup gid g (prefix ++ emit :: more) cluster s events ->
  In (n,span_out span) (output_labels emit) ->
  nth_error (app_batch span) j = Some e -> entry_type e = kind_data ->
  prior_input s (prefix ++ emit :: more) prefix (app_first span + j) e.
Proof.
  intros Sim Emitted At Data.
  assert (Cut : simulates setup gid g ((prefix ++ [emit]) ++ more) cluster s events).
  { rewrite <-app_assoc. exact Sim. }
  destruct (RelatedPrefix _ _ _ _ _ _ _ _ Cut) as [before [z [trace [Earlier [F _]]]]].
  destruct (now_related _ _ _ _ _ _ _ Earlier) as [Group Play].
  pose proof (archive_ok _ (group_world _ _ _ Group)) as R.
  assert (Seen : In (n,span_out span) (labels_of (prefix ++ [emit]))).
  { rewrite next_labels. now apply in_or_app;right. }
  destruct (In_nth_error _ _ Seen) as [p P].
  destruct (observed_origin _ _ _ _ _ _ _ _ R Play P At Data) as [a Original].
  set (i := app_first span + j) in *.
  destruct (proj1 (proj1 (InputHistory _ _ _ _ _ _ _ a i e Earlier)) Original) as [k K].
  pose proof (AcceptedInputs _ _ _ _ _ _ _ Earlier) as All.
  apply input_next in K. rewrite Forall_app in All.
  destruct K as [K|[_ Now]].
  - pose proof (input_bound _ _ _ _ _ K) as Limit.
    destruct K as [action [Call Offer]].
    pose proof (proj1 All) as Inputs. rewrite Forall_forall in Inputs.
    pose proof (Inputs _ (nth_error_In _ _ Call) _ _ _ Offer) as Real.
    assert (Full : input_at (prefix ++ emit :: more) a i e k).
    { exists action. rewrite nth_error_app1 by exact Limit. now split. }
    exists a,k,action. split;[exact (keep_data _ _ _ _ _ (persists _ _ F) Original)|].
    split;[exact Call|]. split;[exact Real|]. split;[exact Full|].
    intros other Given. exact (proj2 (InputHistory _ _ _ _ _ _ _ a i e Sim) _ _ Given Full).
  - pose proof (Forall_inv (proj2 All) _ _ _ Now) as Real.
    pose proof (proj1 (proj2 (PrefixVerified _ _ _ _ _ _ _ Earlier))) as Calls.
    rewrite Forall_app in Calls.
    pose proof (earlier_batch _ _ _ _ _ _ _ (Forall_inv (proj2 Calls)) Real Emitted At) as Before.
    exact (False_rect _ (Nat.lt_irrefl i Before)).
Qed.

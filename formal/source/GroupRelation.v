Require Export Execution.
Local Opaque ids Quorum.

Record present_site gid s pool n b : Prop := {
  installed_id : here (engine b) = n;
  installed_group : opt_group (c_opt (engine b)) = gid;
  no_reuse : NoDup (retired b);
  own_generation : fresh_generation (c_opt (engine b)) (retired b);
  present_core : exists goals xs, resident s pool goals (engine b) xs (backend b)
}.
Record related_group gid s g : Prop := {
  group_world : coherent s;
  group_messages : authentic s (network g);
  group_sites : forall n, node n -> present_site gid s (network g) n (machines g n)
}.

Lemma present_tickets gid s pool n b :
  present_site gid s pool n b ->
  NoDup (issued_tickets (backend b) (retired b)).
Proof.
  intros [_ _ Prior Fresh [goals [xs State]]].
  assert (Live : channel_bound (c_opt (engine b)) (c_serial (engine b)) (backend b)).
  { destruct b as [c v prior];cbn in *. destruct State;
      exact (device_serial _ _ _ _ (replica_journal _ _ _ _ _ _ H)). }
  apply NoDup_app;[exact (unique_ticket _ _ _ Live)|exact Prior|].
  intros t I J;exact (Fresh t J (proj1 (prior_issue _ _ _ Live _ I))).
Qed.
Lemma present_elsewhere gid s z g n m b pool :
  related_group gid s g -> changes_at n s z -> incl (network g) pool ->
  m <> n -> node m -> present_site gid z pool m (machines (new_site g n b pool) m).
Proof.
  intros [C Sent Sites] By More Other N.
  cbn [new_site machines]. unfold update;rewrite (proj2 (Nat.eqb_neq _ _) Other).
  destruct (Sites m N) as [Id Group Past Fresh [goals [xs State]]].
  constructor;try assumption. exists goals,xs.
  exact (resident_other _ _ _ _ _ _ (engine (machines g m)) _ _ C By ltac:(congruence) More State).
Qed.

Lemma replace_site gid s z g n b pool :
  related_group gid s g -> coherent z -> changes_at n s z -> incl (network g) pool ->
  authentic z pool -> present_site gid z pool n b ->
  related_group gid z (new_site g n b pool).
Proof.
  intros Old Z By More Sent Owner. constructor;[exact Z|exact Sent|].
  intros m N. destruct (Nat.eq_dec m n) as [->|Other].
  - cbn [new_site machines];unfold update;now rewrite Nat.eqb_refl.
  - exact (present_elsewhere _ _ _ _ _ _ _ _ Old By More Other N).
Qed.

Theorem InitializeGroup setup gid g :
  group_options setup gid g ->
  (forall n, node n -> defined_boot (setup n) empty_recovery) /\
  related_group gid (beginning g) (initial_group setup) /\ playback_of (beginning g) [] [].
Proof.
  intros [Voters O Id Group Origin].
  assert (Boot : forall n, node n ->
    let o := setup n in let c := src_core_core o empty_recovery in
    defined_boot o empty_recovery /\ resident (beginning g) [] [] c [] (opened empty_recovery) /\
      c_opt c = o).
  { intros n N o c. destruct (BootstrapReplica _ _ Voters (O n N) (Origin n N))
      as [Def [R [Options [Resend _]]]].
    split;[now split|]. split;[apply online;[exact R|intro;exact Resend]|exact Options]. }
  split;[intros n N;exact (proj1 (Boot n N))|].
  split.
  - constructor;[exact (initial_world _ Voters)|constructor|].
    intros n N. destruct (Boot n N) as [_ [R Opt]].
    constructor;cbn [initial_group activated machines engine retired backend].
    + unfold here;rewrite Opt;now apply Id.
    + rewrite Opt;now apply Group.
    + constructor.
    + intros t I;contradiction.
    + now exists [],[].
  - split;[constructor|]. split;[constructor|intros d D;contradiction].
Qed.

Theorem ProjectGroup gid s g n :
  related_group gid s g -> node n ->
  let b := machines g n in let c := engine b in
  here c = n /\ opt_group (c_opt c) = gid /\
  NoDup (issued_tickets (backend b) (retired b)) /\
  exists h, R c h (abstract_of c h) /\
    sent_requests h = network g /\ installed s (c_opt c) (current_image (backend b)) /\
    covered s (book h) (c_commit c) /\ covered s (book h) (c_applied c) /\
    (c_dispatched c <> 0 -> covered s (book h) (c_dispatched c)).
Proof.
  intros [C Valid Sites] N b c. pose proof (Sites n N) as Local.
  pose proof (present_tickets _ _ _ _ _ Local) as Unique.
  destruct Local as [Id Group _ _ [goals [xs State]]].
  split;[exact Id|]. split;[exact Group|]. split;[exact Unique|].
  destruct (ResidentRelation _ _ _ _ _ _ C State) as [Relation Book].
  destruct (resident_media _ _ _ _ _ _ State) as [Image [_ [_ [_ [_ Low _ Busy] Com _ _]]]].
  exists (project_history s (network g) goals c xs (backend b)).
  split;[exact Relation|]. split;[reflexivity|]. split;[exact Image|].
  unfold c,b. rewrite Book. split;[exact Com|].
  split;[exact (covered_down _ _ _ _ Com Low)|].
  intro Active;destruct Busy;[contradiction|apply (covered_down _ _ _ _ Com);lia].
Qed.

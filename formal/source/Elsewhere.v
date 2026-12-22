Require Export Authority OfferHistory.
Local Opaque ids Quorum.

Lemma earlier_owner (s z : scene) a k :
  growth s z -> owns s a k -> owns z a k.
Proof.
  intros G [d [D Rest]]. exists d;split;[exact (growth_decisions _ _ G _ D)|exact Rest].
Qed.
Lemma earlier_commit (s z : scene) a k :
  growth s z -> In a (elections s) -> led_commit s a k -> led_commit z a k.
Proof.
  intros G A Commit I. apply (earlier_owner s z _ _ G),Commit.
  unfold inherited in *;rewrite (growth_winner _ _ G _ A) in I;exact I.
Qed.
Lemma earlier_read_backed s z c :
  coherent s -> future s z -> read_backed s c -> read_backed z c.
Proof.
  intros C P B NZ. destruct (B NZ) as [m [U [D [Before [Cfg Signed]]]]].
  destruct (used_ready _ _ _ _ C U) as [_ [_ [_ [[_ High] _]]]].
  change (shape_at m <= tip s (caller_of m)) in High. rewrite (proj2 U) in High.
  exists m. split;[exact (prior_call _ _ _ _ _ P U)|]. split;[exact D|]. split;[exact Before|]. split.
  - rewrite (prefix_config_at _ _ _ _ (persists _ _ P) (used_owner _ _ _ _ C U) High);exact Cfg.
  - intros n N. exact (already_confirmed _ _ _ _ (future_stage _ _ P) (Signed _ N)).
Qed.

(* These four kinds of history may only be created by this owner. *)
Record preserves_owner (s z : world) n : Prop := {
  previous_wins : forall a, nominee a = n -> In a (elections z) -> In a (elections s);
  previous_log : forall a, nominee a = n -> tapes z a = tapes s a;
  previous_decisions : forall d, nominee (custodian d) = n -> In d (decisions z) -> In d (decisions s);
  previous_tags : forall a i m, nominee a = n -> used z a i m -> used s a i m
}.

Lemma previous_history n s z :
  changes_at n s z -> forall m, m <> n -> preserves_owner s z m.
Proof.
  intros [[_ _ W L D] _ U] m Ne. constructor.
  - intros a E;apply W;now rewrite E.
  - intros a E;apply L;now rewrite E.
  - intros d E;apply D;now rewrite E.
  - intros a i r E;apply U;now rewrite E.
Qed.
Lemma same_history s n : preserves_owner s s n.
Proof. constructor;auto. Qed.

Lemma earlier_leader s z pool larger goals c xs :
  coherent s -> future s z -> preserves_owner s z (here c) -> incl pool larger ->
  serving s pool goals c xs -> serving z larger goals c xs.
Proof.
  intros C F [_ Log Dec Read] More [[A Tape] Cut Commit Order Live Policy Target Goal Seq Mask Round].
  pose proof (persists _ _ F) as G.
  constructor;try assumption.
  - split;[exact (growth_elections _ _ G _ A)|rewrite Log;auto].
  - intros d D E. apply Cut;[apply Dec;[rewrite E;reflexivity|exact D]|exact E].
  - exact (earlier_commit _ _ _ _ G A Commit).
  - exact (traffic_include _ _ _ Live More).
  - intros i m U. apply (Seq i m),Read;auto.
  - exact (earlier_read_backed _ _ _ C F Round).
Qed.

Lemma earlier_standing s z c xs :
  coherent s -> future s z -> preserves_owner s z (here c) ->
  (draining c -> hard_term (stable_hard z (here c)) < term c) ->
  standing s c xs -> standing z c xs.
Proof.
  intros C F Owner Bound [Period Voted Last Fits Fresh Source _ Proof Votes Clear].
  pose proof (future_stage _ _ F) as P. pose proof (archive_ok _ C) as R.
  constructor;try assumption.
  - intro E;apply Fresh;exact (previous_wins _ _ _ Owner (key_here c) eq_refl E).
  - exact (preserved_source _ _ _ _ (extended _ _ P) Source).
  - intro B. exact (campaign_later _ _ _ _ R P (Proof B)).
  - intros n N;exact (older_ballot _ _ _ _ _ R P (Votes _ N)).
Qed.

Lemma earlier_replica s z pool larger goals c xs v u :
  coherent s -> future s z -> preserves_owner s z (here c) -> incl pool larger ->
  hard_term (stable_hard s (here c)) <= hard_term (stable_hard z (here c)) ->
  (c_state c = phase_candidate -> draining c -> hard_term (stable_hard z (here c)) < term c) ->
  replica s pool goals c xs v -> journal z c xs u -> replica z larger goals c xs u.
Proof.
  intros C F Owner More Epoch Drain [L P _ E H [Role Window Votes Idle Candidate Leader]] J.
  pose proof (persists _ _ F) as G.
  constructor.
  - exact (later_log _ _ _ _ G L).
  - exact (later_positions _ _ _ _ (archive_ok _ C) G P).
  - exact J.
  - exact (later_escrow _ _ _ _ F E).
  - intros a W N. specialize (H a (previous_wins _ _ _ Owner _ N W) N). lia.
  - constructor;try assumption.
    + intro K;exact (earlier_standing _ _ _ _ C F Owner (Drain K) (Candidate K)).
    + intro K;exact (earlier_leader _ _ _ _ _ _ _ C F Owner More (Leader K)).
Qed.

Theorem OtherReplica n s z pool larger goals c xs v :
  coherent s -> changes_at n s z -> here c <> n -> incl pool larger ->
  replica s pool goals c xs v -> replica z larger goals c xs v.
Proof.
  intros C Change Ne More R. pose proof (changed_stage _ _ _ Change) as By.
  pose proof (left_alone _ _ _ By _ Ne) as Point.
  change (present_point z (here c) = present_point s (here c)) in Point.
  apply (earlier_replica s z _ _ _ c xs v v C (changed _ _ _ Change)
    (previous_history _ _ _ Change _ Ne) More);[| |exact R|].
  - unfold stable_hard;rewrite Point;auto.
  - intros Candidate D. unfold stable_hard;rewrite Point.
    exact (wants_drain _ _ _ (phase_campaign _ _ _ _ _ (replica_office _ _ _ _ _ _ R) Candidate) D).
  - exact (JournalFrame _ _ _ _ _ (archive_ok _ C) (progress _ _ _ By) Point
      (replica_journal _ _ _ _ _ _ R)).
Qed.

Theorem MediaReplica s pool goals c xs v u :
  coherent s -> replica s pool goals c xs v -> storage_event v u ->
  exists z, coherent z /\ changes_at (here c) s z /\ (decisions z = decisions s /\ invocations z = invocations s /\ no_new_data s z) /\
    replica z pool goals c xs u.
Proof.
  intros C R Event.
  destruct R as [L P J E H A].
  pose proof (archive_ok _ C) as Reg.
  destruct (JournalArrival _ _ _ _ _ Reg (site_log _ _ _ L) (escrow_mode _ _ _ E) J Event)
    as [z [Z [[By [Dec [Won [Tape Epoch]]]] Next]]].
  destruct (carried _ _ _ C Z By) as [Valid Change].
  exists (carry s z). split;[exact Valid|]. split;[exact Change|]. split.
  { split;[exact Dec|]. split;[reflexivity|].
    exact (same_data _ _ (extended _ _ (progress _ _ _ By)) Won Tape). }
  apply (earlier_replica s _ pool _ _ _ _ v _ C (changed _ _ _ Change));try exact Next.
  - constructor;cbn [carry stage];[intros a _;rewrite Won;auto|intros a _;now rewrite Tape|
      intros d _;rewrite Dec;auto|intros;assumption].
  - apply incl_refl.
  - exact (proj1 Epoch).
  - intros Role Gate. pose proof (wants_full _ _ _ (phase_campaign _ _ _ _ _ A Role)) as Full.
    destruct (journal_idle _ _ _ _ Reg J (or_intror Gate) (local_length _ _ _ L) (eq_sym Full))
      as [_ [Wait _]].
    destruct Event;congruence.
  - constructor;assumption.
Qed.

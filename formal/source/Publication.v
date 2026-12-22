Require Export ChangeAdvance.

Record leader_state c : Prop := {
  primary_options : options_ok (c_opt c);
  primary_log : retained c;
  primary_cursors : cursors c;
  primary_durable : c_durable c <= c_last c;
  primary_window : rep_ok (c_replication c);
  primary_order : pipeline c;
  primary_quorum : quorum_ok (c_config c);
  primary_goal : word (chg_target (c_change c));
  primary_target : target_ok c;
  primary_replies : word (pending_replies (c_read c))
}.

Lemma frontier_last c : leader_state c -> frontier_bound c (c_last c).
Proof.
  intros [_ _ _ D _ Order _ _ _ _] i I. unfold frontier_at.
  pose proof (send_position _ _ _ (Order _ I)). destruct (Nat.eqb _ _);lia.
Qed.

Lemma on_change c : leader_state c -> leader_state (finished_goal c).
Proof.
  intros [Opt R K D W P Q G T H].
  constructor;[exact Opt|now apply (same_storage c)| |exact D|exact W|exact P|exact Q|exact G|exact T|exact H].
  destruct K as [A B N Busy]. constructor;[exact A|exact B|exact N|exact Busy].
Qed.

Lemma at_least c n : leader_state c -> c_commit c <= n <= c_last c ->
  leader_state (set_c_commit c n).
Proof.
  intros [Opt R [A B N Busy] D W P Q G T H] [Low High].
  constructor;[exact Opt|now apply (same_storage c)| |exact D|exact W|exact P|exact Q|exact G| |exact H].
  - constructor;[exact A| |exact High|];cbn [set_c_commit c_applied c_dispatched c_commit];lia.
  - unfold target_ok. cbn [set_c_commit c_commit c_config c_change c_config_index]. intros Active.
    destruct (T Active) as [Zero [Index Different]]. split;[exact Zero|]. split;[lia|exact Different].
Qed.

Lemma change_permitted c d joint : leader_state c ->
  change_decision c = Some (d,joint) ->
  leader_state d /\ (d = c \/ d = finished_goal c) /\
  can_publish d joint /\ src_core_ready d = true.
Proof.
  intro L. pose proof (primary_quorum _ L) as Q. pose proof (primary_goal _ L) as G.
  pose proof (on_change _ L) as Finished.
  unfold change_decision. rewrite <- (proj1 (proj2 (MembershipSource _ Q G))).
  destruct (src_core_ready c) eqn:Ready;[|discriminate]. cbn [negb].
  unfold src_core_membership. destruct (nonzero (chg_target _)) eqn:Target.
  - apply nonzero_spec in Target. destruct (truth (chg_through _));cbn [change_phase_catching_up change_phase_draining].
    + destruct (negb (caught_all c));[discriminate|]. intro E. injection E as <- <-.
      split;[exact Finished|]. split;[now right|]. split;[exact Target|exact Ready].
    + intro E. injection E as <- <-. split;[exact L|]. split;[now left|].
      split;[exact Target|exact Ready].
  - destruct (nonzero (cfg_next _)) eqn:Joint;
      destruct (Nat.ltb_spec (c_commit c) (c_config_index c));try discriminate.
    intro E. injection E as <- <-. split;[exact L|]. split;[now left|].
    split;[split;[now apply nonzero_spec|auto]|exact Ready].
Qed.

Lemma config_position c joint : can_publish c joint -> target_ok c ->
  quorum_ok (c_config c) -> word (chg_target (c_change c)) -> c_commit c <= c_last c ->
  let d := changing_to c joint in
  quorum_ok (c_config d) /\ chg_target (c_change d) = 0%N.
Proof.
  intros Allowed Target Q Width L d.
  pose proof (proj1 (proj2 (PublishSource _ _ Q Width Target L Allowed))) as Next.
  unfold d. destruct joint.
  - split;[exact Next|reflexivity].
  - split;[exact Next|]. change (chg_target (c_change c) = 0%N).
    destruct (N.eq_dec (chg_target (c_change c)) 0%N);auto.
    destruct Allowed as [Live _]. exfalso. now apply Live,Target.
Qed.

Lemma change_preserves c joint :
  leader_state c -> can_publish c joint -> change_blocked c = false ->
  leader_state (changing_to c joint).
Proof.
  intros L Allowed Busy. destruct L as [Opt R K D W P Q G T H].
  pose proof (cursor_tip _ K) as Last.
  destruct (config_position c joint Allowed T Q G Last) as [Cfg Zero].
  unfold change_blocked in Busy. rewrite orb_false_iff,negb_false_iff in Busy.
  pose proof (proj2 (config_delta _ joint R (space_fits _ _ _ (proj2 Busy)))) as Delta;
    pose proof (delta_retained _ _ _ Delta) as Ret;
    constructor;[destruct joint;exact Opt|now apply (same_storage (splice c joint))| | |
       destruct joint;exact W| |exact Cfg|rewrite Zero;reflexivity|
       unfold target_ok;rewrite Zero;tauto|destruct joint;reflexivity].
  all: try (destruct K as [A B C E];constructor;
            [destruct joint;exact A|destruct joint;exact B|
             destruct joint;change (c_commit c <= S (c_last c));lia|destruct joint;exact E]).
  all: try (destruct joint;change (c_durable c <= S (c_last c));lia).
  all: apply (pipeline_next c);[exact P|destruct joint;reflexivity|
    destruct joint;change (c_last c <= S (c_last c));lia].
Qed.
Definition change_enabled c o :=
  negb (truth (tkt_serial (io_id (out_io o)))) &&
    (nonzero (cfg_next (c_config c)) || nonzero (chg_target (c_change c))).
Definition maybe_publish c o :=
  if change_enabled c o then change_result c o else (c,o).
Definition published_entry c o d q :=
  exists a joint,
    change_decision c = Some (a,joint) /\ src_core_ready a = true /\
    can_publish a joint /\ change_blocked a = false /\ fresh_io o /\
    d = changing_to a joint /\ q = set_out_io o (config_write a joint) /\
    publish_at c (c_config d) = true /\ c_read d = empty_pending_read /\ closed_gate d.
Record publication c o d q : Prop := {
  publication_state : leader_state d;
  publication_commit : c_commit d = c_commit c;
  publication_log : c_last c <= c_last d <= S (c_last c);
  publication_serial : c_serial c <= c_serial d <= S (c_serial c);
  publication_effect : (d = c /\ q = o) \/ (d = finished_goal c /\ q = o) \/
     published_entry c o d q
}.

Lemma publication_idle c o : leader_state c -> publication c o c o.
Proof. intros. constructor;auto;lia. Qed.

Theorem PublicationSource c o :
  leader_state c ->
  (change_enabled c o = true -> req_core_advance_change c o /\
     src_core_advance_change c o = change_result c o) /\
  let '(d,q) := maybe_publish c o in publication c o d q.
Proof.
  intro L. pose proof L as Copy. destruct Copy as [Opt R K D W P Q G T H].
  assert (Free : change_enabled c o = true -> fresh_io o).
  { unfold change_enabled,fresh_io. rewrite andb_true_iff,negb_true_iff,truth_false. tauto. }
  split;[intro E;exact (AdvanceChangeSource _ _ R Opt D W Q G (Free E))|].
  unfold maybe_publish,change_result.
  destruct (change_enabled c o) eqn:Enabled;[|now apply publication_idle].
  destruct (change_decision c) as [[a joint]|] eqn:Choice;[|now apply publication_idle].
  destruct (change_permitted _ _ _ L Choice) as [A [Form [Allowed Ready]]].
  unfold try_publish. destruct (change_blocked a) eqn:Busy.
  - destruct Form as [-> | ->];[now apply publication_idle|].
    constructor;[exact A|reflexivity| | |now right;left].
    + change (c_last c <= c_last c <= S (c_last c)). lia.
    + change (c_serial c <= c_serial c <= S (c_serial c)). lia.
  - pose proof (change_preserves _ _ A Allowed Busy) as Next.
    destruct A as [O Log C B V Order Config Width Target Read].
    destruct (PublishSource _ _ Config Width Target (cursor_tip _ C) Allowed)
       as [_ [_ [Published _]]].
    constructor.
    + exact Next.
    + destruct Form as [-> | ->];destruct joint;reflexivity.
    + destruct Form as [-> | ->];destruct joint;change (c_last c <= S (c_last c) <= S (c_last c));lia.
    + destruct Form as [-> | ->];destruct joint;change (c_serial c <= S (c_serial c) <= S (c_serial c));lia.
    + right;right. exists a,joint. split;[exact Choice|]. split;[exact Ready|].
      split;[exact Allowed|]. split;[exact Busy|]. split;[auto|].
      split;[reflexivity|]. split;[reflexivity|].
      split;[destruct Form as [-> | ->];destruct joint;exact Published|destruct joint;split;reflexivity].
Qed.

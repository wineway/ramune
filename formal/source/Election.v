Require Export Client.
Require Import Cpp Masks.
Local Opaque ids cpp_bit take_ids cpp_quorum.

Definition campaign_action c d q s :=
  let v := src_core_campaign_status c in
  (d,q,s) = if v =? status_ok then (launch c,tick_reset empty_effects,status_ok)
            else (c,empty_effects,v).

Lemma campaign_works c : election_bounds c -> proceed c ->
  let '(d,q,s) := src_core_handle_campaign c tt empty_effects in
  campaign_action c d q s /\ proceed d.
Proof.
  intros Bounds Still. rewrite (proj2 (CampaignSource _ _ Bounds)).
  unfold campaign_action. destruct (Nat.eqb _ _);[|auto].
  split;[reflexivity|]. intro. apply is_draining;reflexivity.
Qed.

Theorem HandleCampaign c : startable c OnCampaign -> handled c OnCampaign (campaign_action c).
Proof.
  intro Start. pose proof (stay _ _ Start) as Still. destruct Start as [S _].
  pose proof (state_election c S) as B.
  split;[exact (proj1 (CampaignSource _ _ B))|exact (campaign_works c B Still)].
Qed.

Definition pre_action c d q s :=
  let b := begin_probe c in let v := src_core_campaign_status c in
  if v =? status_ok then
     if won b then campaign_action b d q s
     else (d,q,s) = (b,election_mail b empty_effects,status_ok)
  else (d,q,s) = (c,empty_effects,v).

Lemma advisory_state c : election_bounds c -> open_gate c ->
  c_state c = phase_pre_candidate -> options_ok (c_opt c) -> proceed c.
Proof.
  intros [R Cache K I D] Gate Phase Opt _.
  apply is_following;[exact Gate|now right|constructor;[exact R|exact K|exact (budget_ok _ Opt)]|exact D].
Qed.

Theorem HandlePreElection c : startable c OnPreElection -> handled c OnPreElection (pre_action c).
Proof.
  intro Start. pose proof (stay _ _ Start) as Still. pose proof (may_start _ _ Start eq_refl) as Gate.
  destruct Start as [S _]. pose proof (state_election c S) as B.
  destruct (PreElectionSource c empty_effects B (state_quorum _ S)) as [Def Post].
  split;[exact Def|]. cbn [handle]. rewrite Post. unfold pre_action.
  destruct (Nat.eqb _ _);[|auto]. pose proof (proj1 (probe_fields _ B)) as Bounds.
  pose proof (advisory_state _ Bounds Gate eq_refl (state_options _ S)) as Next.
  destruct (won (begin_probe c));[|auto].
  apply campaign_works;[exact Bounds|exact Next].
Qed.

Record countable c : Prop := {
  count_ready : candidate_ready c;
  count_cursor : cursors c;
  count_pending : word (pending_replies (c_read c));
  count_target : target_ok c;
  count_votes : word (c_votes c);
  count_term : term c < log_limit
}.

Lemma election_room c d : operable c -> c_state c = phase_candidate ->
  (d = c \/ d = reopen c) -> open_gate d -> countable d.
Proof.
  intros S Candidate D Gate. destruct (state_candidate _ S Candidate) as [Dur Room].
  pose proof (state_send _ S) as Send. pose proof (state_cursors _ S) as K.
  destruct D as [-> | ->]; (constructor;[ |keep_cursors K|exact (state_pending _ S)|
    exact (state_policy _ S)|exact (state_votes _ S)|exact (state_term _ S)]).
  all: constructor;[ |exact Room|exact Candidate|apply writing_idle;split;[exact Gate|
    change (c_last c <= c_durable c);rewrite Dur;apply le_n]].
  - exact Send.
  - destruct Send as [O R W Q G I D].
    constructor;[exact O|now apply (same_storage c)|exact W|exact Q|exact G|exact I|exact D].
Qed.

Lemma elected_order c : sendable c ->
  rep_ok (c_replication (elected c)) /\ pipeline (elected c) /\
  (forall i, node i -> inflight_count (c_replication (elected c)) i = 0).
Proof.
  intros [Opt R W Q G I D].
  destruct (BeginTermSource (c_replication c) (elect_mask c) (c_last c) W
    (minus_word _ _ (voters_word _ Q)) (Nat.lt_le_incl _ _ (top_range _ R))) as [_ [V Init]].
  unfold pipeline.
  change (c_replication (elected c)) with (election_window c).
  change (c_last (elected c)) with (S (c_last c)).
  split;[exact V|].
  assert (Empty : forall i, node i -> inflight_count (election_window c) i = 0).
  { intros i Node. unfold inflight_count,election_window. rewrite (Init i Node).
    destruct (in_dec _ _ _);reflexivity. }
  split;[|exact Empty]. intros i Node. apply empty_order;[|auto].
  unfold matched,cursor,election_window. rewrite (Init i Node).
  destruct (in_dec _ _ _);cbn [peer_match peer_next empty_peer_state];lia.
Qed.
Lemma inaugural_primary c o :
  countable c -> fresh_io o -> leader_state (elected c).
Proof.
  intros [Ready [A B C K] Read Goal Votes Term] Fresh.
  destruct (inaugural_write _ _ Ready Fresh) as [_ [_ [_ [_ [R _]]]]].
  destruct (elected_order _ (candidate_send _ Ready)) as [W [P _]].
  destruct (candidate_send _ Ready) as [Opt Log V Q G I D].
  constructor;[exact Opt|exact R| |change (c_durable c <= S (c_last c));lia|
    exact W|exact P|exact Q|exact G|exact Goal|exact Read].
  constructor;[exact A|exact B|change (c_commit c <= S (c_last c));lia|exact K].
Qed.

Definition elected_action c o d q :=
  transmitted (elected c) (election_io c o) (election_packets c) d q /\
  c_state d = phase_leader /\ c_leader d = opt_self (c_opt c) /\
  c_last d = S (c_last c) /\ c_durable d = c_durable c /\
  contents d (S (c_last c)) = noop c /\
  (forall i, node i -> matched (c_replication d) i = 0) /\
  out_io q = new_write c operation_append (S (c_last c)) [noop c].

Lemma win_ready c o : countable c -> fresh_io o ->
  let '(d,q) := src_core_win c o in elected_action c o d q /\ proceed d.
Proof.
  intros C F. pose proof (count_ready _ C) as Ready.
  pose proof (candidate_send _ Ready) as Send.
  pose proof (proj2 (WinSource _ o Ready F)) as Win.
  destruct (src_core_win c o) as [d q]. split;[exact Win|intro].
  destruct Win as [Sent [Leader _]]. pose proof (inaugural_primary _ _ C F) as L.
  pose proof (idle_gate c (candidate_idle _ Ready)) as Open.
  apply drive_leader;[rewrite (wire_frame _ _ _ _ _ Sent);exact Open|exact Leader|
    exact (primary_sent (elected c) _ (recipients c) _ _ L Sent)].
Qed.

Definition counted c i o d q :=
  let b := add_vote c i in
  if decided b then elected_action b o d q
  else d = b /\ q = (if i =? opt_self (c_opt c) then election_mail b o else o).

Theorem CountAndRun c i o :
  countable c -> fresh_io o ->
  req_core_count_vote c i o /\
  let '(d,q) := src_core_count_vote c i o in counted c i o d q /\ proceed d.
Proof.
  intros C F.
  destruct (CountVoteSource c i o (count_ready _ C) (count_votes _ C) (count_term _ C) F)
    as [Def E].
  assert (B : countable (add_vote c i)).
  { destruct C as [R K W G H T].
    constructor;[exact (votes_ready _ _ R)|keep_cursors K|exact W|exact G|
      apply union_word;[exact H|apply bit_word]|exact T]. }
  split;[exact Def|]. rewrite E. unfold count_result,counted. cbn zeta.
  destruct (decided (add_vote c i));[now apply win_ready|].
  split;[now split|intro]. pose proof (count_ready _ B) as R.
  pose proof (candidate_send _ R) as Send.
  apply is_running;[exact (idle_gate _ (candidate_idle _ R))|exact (candidate_phase _ R)|].
  constructor;[exact (send_log _ Send)|exact (count_cursor _ B)|exact (budget_ok _ (send_options _ Send))].
Qed.

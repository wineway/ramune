Require Export Elected.
Local Opaque ids Quorum.

Lemma inaugural_record c :
  retained (lead c) -> fits c 1 -> primary_append (lead c) (elected c) [noop c].
Proof.
  intros Log Fit.
  pose proof (proj2 (append_result (lead c) (noop c) Log Fit (Nat.le_0_l 256))) as Delta.
  change (log_delta (lead c) [noop c] (inaugural c)) in Delta.
  pose proof (delta_ticket _ _ _ Log Delta eq_refl eq_refl (Nat.lt_0_succ _)) as Ticket.
  assert (Range : src_core_start (inaugural c) < c_last (inaugural c) <= c_last (inaugural c)).
  { pose proof (live_range _ Log).
    change (src_core_start (lead c) < S (c_last (lead c)) <= S (c_last (lead c)));lia. }
  pose proof (delta_last _ _ _ Delta) as Length.
  pose proof (unmarked_tail _ _ _ Delta (c_last (inaugural c)) ltac:(cbn [length] in Length;lia)) as Clear.
  destruct (OrdinaryTicket _ _ 1 (delta_retained _ _ _ Delta) Range Clear)
    as [Valid [_ [_ [_ [_ [_ [Same _]]]]]]].
  constructor;[reflexivity|exact Valid| |exact Ticket].
  rewrite <-(suffix_delta _ _ _ Log Delta).
  unfold suffix. fold (elected c) in Same. rewrite (map_ext _ _ Same). reflexivity.
Qed.

Theorem WinReplica s pool goals c xs v o d q :
  coherent s -> replica s pool goals c xs v -> open_gate c -> c_state c = phase_candidate ->
  decided c = true -> plain_effects o -> elected_action c o d q ->
  handler_post s pool goals c v 0 d q.
Proof.
  intros C R O F Enough Output [Sent _].
  destruct (BecomeLeader _ _ _ _ _ _ C R O F Enough) as [z [Z [By [Dec Leader]]]].
  apply (compose_handler _ _ _ _ _ (lead c) _ _ _ Z By Dec ltac:(repeat split)).
  pose proof (wants_space _ _ _ (phase_campaign _ _ _ _ _ (replica_office _ _ _ _ _ _ R) F)) as Fit.
  pose proof (inaugural_record c (local_retained _ _ _ (replica_log _ _ _ _ _ _ Leader)) Fit) as Write.
  apply (handler_after_write _ _ _ _ _ _ _ _ (election_io c o) _ _ (recipients c) None
    Z Leader eq_refl O Write).
  - constructor;[|constructor]. split;[reflexivity|]. split;[apply Nat.le_0_l|].
    split;[right;now split|reflexivity].
  - exact Output.
  - reflexivity.
  - exact (replica_targets _ _ _ _ _ _ C R).
  - exact Sent.
  - apply no_offers. apply (metadata_only z (key_here (lead c)) (noop c));discriminate.
Qed.

Lemma add_ballot s pool goals c xs v i :
  replica s pool goals c xs v -> open_gate c -> c_state c = phase_candidate ->
  node i -> ballot s (key_here c) (describes xs) i ->
  replica s pool goals (add_vote c i) xs v.
Proof.
  intros R O F N Vote.
  pose proof (replica_office _ _ _ _ _ _ R) as A.
  destruct (candidate_authority _ _ _ _ _ A F) as [[T H Full Fit New Source Drain Proof Votes Blank] Idle].
  apply (same_replica _ _ _ _ _ _ _ _ _ R);try reflexivity;[constructor;auto|now left|].
  apply running_authority;[exact F|exact (phase_window _ _ _ _ _ A)|
    exact (union_word _ _ (phase_mask _ _ _ _ _ A) (bit_word _))|exact Idle|].
  constructor;[exact T|exact H|exact Full|exact Fit|exact New|exact Source|exact Drain|exact Proof| |exact Blank].
  intros j J. destruct (proj1 (accumulated _ _ _ N) J) as [Old| ->];[now apply Votes|exact Vote].
Qed.

Theorem CountReplica s pool goals c xs v i o d q :
  coherent s -> replica s pool goals c xs v -> open_gate c -> c_state c = phase_candidate ->
  node i -> ballot s (key_here c) (describes xs) i ->
  plain_effects o -> fresh_io o -> counted c i o d q ->
  handler_post s pool goals c v 0 d q.
Proof.
  intros C R O F N Vote Outputs IO Decision.
  pose proof (add_ballot _ _ _ _ _ _ _ R O F N Vote) as B.
  apply (handler_shift s pool goals c (add_vote c i) _ _ _ _ ltac:(repeat split)).
  unfold counted in Decision;cbn zeta in Decision. destruct (decided (add_vote c i)) eqn:Won.
  - exact (WinReplica _ _ _ _ _ _ _ _ _ C B O F Won Outputs Decision).
  - destruct Decision as [-> ->]. destruct Outputs as [Blank [Apply [Read Restore]]].
    destruct (Nat.eqb i (opt_self (c_opt c))).
    + apply (keep_handler _ _ _ _ _ _ _ C B);try assumption.
      * apply (election_messages _ _ _ _ (site_log _ _ _ (replica_log _ _ _ _ _ _ B))).
        -- intro;exact (wants_proof _ _ _
            (phase_campaign _ _ _ _ _ (replica_office _ _ _ _ _ _ B) F) (or_introl O)).
        -- rewrite Blank;constructor.
    + apply (keep_handler _ _ _ _ _ _ _ C B);try assumption;rewrite Blank;constructor.
Qed.

Theorem CountReply s pool goals c xs v m d q :
  coherent s -> replica s pool goals c xs v -> open_gate c -> c_state c = phase_candidate ->
  certified s m -> envelope m (c_opt c) -> msg_type m = rpc_voted -> msg_term m = term c ->
  counted c (msg_from m) empty_effects d q -> handler_post s pool goals c v 0 d q.
Proof.
  intros C R O F Sent Env K T Decision.
  unfold certified in Sent;rewrite K in Sent. cbn [rpc_voted] in Sent.
  destruct Sent as [ver [Proof Vote]].
  unfold target_key in Proof,Vote;rewrite T,(rpc_to _ _ Env) in Proof,Vote.
  pose proof (wants_proof _ _ _ (phase_campaign _ _ _ _ _ (replica_office _ _ _ _ _ _ R) F)
    (or_introl O)) as V.
  rewrite (CampaignVersion _ _ _ _ (archive_ok _ C) Proof V) in Vote.
  apply (CountReplica _ _ _ _ _ _ _ empty_effects _ _ C R O F (rpc_sender _ _ Env) Vote ltac:(repeat split) eq_refl Decision).
Qed.

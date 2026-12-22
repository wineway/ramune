Require Export StartReplica.
Local Opaque ids Quorum.

Lemma leader_authority s pool goals c xs : c_state c = phase_leader ->
  rep_ok (c_replication c) -> word (c_votes c) -> serving s pool goals c xs ->
  authority s pool goals c xs.
Proof.
  intros L W M A. constructor;try assumption;rewrite L;try congruence;auto. discriminate.
Qed.
Lemma follower_authority s pool goals c xs :
  (c_state c = phase_follower \/ c_state c = phase_pre_candidate) ->
  rep_ok (c_replication c) -> word (c_votes c) -> inactive c -> authority s pool goals c xs.
Proof.
  intros [K|K] W M A;constructor;try assumption;try solve [intros;assumption];
    rewrite K;try discriminate;unfold phase_leader,phase_follower,phase_pre_candidate;lia.
Qed.
Lemma running_authority (s : world) pool goals c xs : c_state c = phase_candidate ->
  rep_ok (c_replication c) -> word (c_votes c) -> inactive c -> standing s c xs ->
  authority s pool goals c xs.
Proof.
  intros K W Mask Idle Active. constructor;try assumption;try solve [auto];rewrite K;
    [unfold phase_candidate,phase_leader;lia|discriminate].
Qed.

Lemma read_frame s c d :
  read_backed s c -> key_here d = key_here c ->
  c_config d = c_config c -> c_commit c <= c_commit d ->
  c_read d = c_read c \/ c_read d = empty_pending_read -> read_backed s d.
Proof.
  intros B Key Cfg Com [R|R] NZ;rewrite R in NZ;[|contradiction].
  destruct (B NZ) as [m [U [Cut [Low Rest]]]]. exists m. rewrite R,Cfg,Key.
  split;[exact U|]. split;[exact Cut|]. split;[lia|exact Rest].
Qed.
Lemma mask_frame c d : word (pending_replies (c_read c)) ->
  c_read d = c_read c \/ c_read d = empty_pending_read -> word (pending_replies (c_read d)).
Proof. intros M [->| ->];[exact M|reflexivity]. Qed.
Lemma goal_frame c d g :
  goal_kept c g -> c_hard d = c_hard c -> c_last c <= c_last d ->
  (c_change d = c_change c \/ c_change d = set_chg_through (c_change c) 0) ->
  goal_kept d g.
Proof.
  unfold goal_kept,learning. intros Kept Hard L [Eq|Eq];rewrite Eq,Hard;intros NZ;
    destruct (Kept NZ) as [i [I [B A]]];exists i;split;[exact I|split;[lia|exact A]|
    exact I|split;[lia|left;reflexivity]].
Qed.

Lemma serving_same s pool larger goals c d xs :
  serving s pool goals c xs ->
  c_opt d = c_opt c -> c_hard d = c_hard c -> projected d = projected c ->
  c_last d = c_last c -> c_commit d = c_commit c ->
  c_change d = c_change c -> c_serial c <= c_serial d ->
  pipeline d -> traffic d larger ->
  word (pending_replies (c_read d)) -> read_backed s d ->
  serving s larger goals d xs.
Proof.
  intros [H Cut Own Pipe Pack Policy Mask Goal Tags _ _] Opt Hard Proj Last Commit Change
    Serial Order Live Word Read.
  assert (Key : key_here d = key_here c) by (unfold key_here,term,here;now rewrite Opt,Hard).
  unfold projected in Proj. injection Proj as Cfg Index.
  constructor;try assumption.
  - now rewrite Key.
  - now rewrite Key,Commit.
  - now rewrite Key,Commit.
  - unfold target_ok;rewrite Change,Cfg,Index,Commit;exact Policy.
  - now rewrite Change.
  - exact (goal_frame c d goals Goal Hard ltac:(rewrite Last;auto) (or_introl Change)).
  - rewrite Key;intros i m U. specialize (Tags i m U);lia.
Qed.

Lemma copy_leadership s pool larger goals c d xs :
  serving s pool goals c xs -> incl pool larger ->
  c_opt d = c_opt c -> c_hard d = c_hard c -> projected d = projected c ->
  c_last d = c_last c -> c_commit d = c_commit c ->
  c_change d = c_change c -> c_serial c <= c_serial d ->
  c_replication d = c_replication c ->
  c_read d = c_read c \/ c_read d = empty_pending_read -> serving s larger goals d xs.
Proof.
  intros L More Opt H Config Last Index Change Seq W Read.
  apply (serving_same s pool larger goals c d xs L Opt H Config Last Index Change Seq).
  - unfold pipeline;rewrite W,Last;exact (leads_order _ _ _ _ _ L).
  - apply (traffic_frame _ _ _ _ (leads_packets _ _ _ _ _ L) More Opt H W Seq);rewrite Last;auto.
  - exact (mask_frame _ _ (leads_mask _ _ _ _ _ L) Read).
  - apply (read_frame _ _ _ (leads_read _ _ _ _ _ L));try assumption.
    + unfold key_here,here,term;now rewrite Opt,H.
    + exact (f_equal fst Config).
    + rewrite Index;auto.
Qed.

Lemma standing_frame s c d xs :
  standing s c xs -> c_opt d = c_opt c -> c_hard d = c_hard c ->
  c_last d = c_last c -> c_durable d = c_durable c -> src_core_start c <= src_core_start d ->
  c_votes d = c_votes c -> gate_reply (c_barrier d) = gate_reply (c_barrier c) ->
  (draining d -> draining c) ->
  (open_gate d \/ (closed_gate d /\ io_type (active_write d) = operation_publish) ->
     open_gate c \/ (closed_gate c /\ io_type (active_write c) = operation_publish)) ->
  standing s d xs.
Proof.
  intros [T V Full Space New Source Drain Sent Votes Clear] O H L D B Mask Blank G P.
  assert (Key : key_here d = key_here c) by (unfold key_here,here,term;now rewrite O,H).
  constructor.
  - unfold term;now rewrite H.
  - unfold here;now rewrite H,O.
  - now rewrite L,D.
  - unfold fits in *;rewrite L,O;lia.
  - now rewrite Key.
  - unfold term;now rewrite H.
  - unfold here,term;rewrite O,H;auto.
  - rewrite Key;auto.
  - now rewrite Key,Mask.
  - now rewrite Blank.
Qed.

Lemma copy_authority s pool larger goals c d xs :
  authority s pool goals c xs -> incl pool larger -> c_opt d = c_opt c -> c_hard d = c_hard c ->
  projected d = projected c -> c_last d = c_last c -> c_commit d = c_commit c ->
  c_change d = c_change c -> c_serial c <= c_serial d -> c_replication d = c_replication c ->
  c_read d = c_read c \/ c_read d = empty_pending_read ->
  c_state d = c_state c -> c_votes d = c_votes c -> c_resend d = c_resend c ->
  (c_state c = phase_candidate -> standing s c xs -> standing s d xs) ->
  authority s larger goals d xs.
Proof.
  intros [State Window Mask Idle Candidate Leader] More O H C L K Change S W Read Role
    Votes Resend Standing.
  constructor;rewrite ?Role,?W,?Votes;try assumption.
  - intro N. destruct (Idle N) as [R [G False]]. unfold inactive.
    rewrite Change,Resend. destruct Read as [->| ->];auto.
  - auto.
  - intro E. exact (copy_leadership _ _ _ _ _ _ _ (Leader E) More O H C L K Change S W Read).
Qed.

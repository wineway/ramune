Require Export ContactStep.
Local Opaque ids Quorum.

Definition owner_write c es := new_write c operation_append (S (c_last c)) es.

Record primary_append c d es : Prop := {
  primary_record : d = with_log (set_c_serial c (S (c_serial c))) (c_last d) (c_log d);
  primary_valid : retained d;
  primary_data : suffix d = suffix c ++ es;
  primary_batch : appended_ticket c d (owner_write c es)
}.

Lemma issued_length c es : length (author_entries c es) = length es.
Proof. apply length_map. Qed.
Lemma erase_issued c es : erase (author_entries c es) = es.
Proof. unfold erase,author_entries. induction es;[auto|cbn;now rewrite IHes]. Qed.
Lemma after_old_log c xs es :
  length xs <= length (xs ++ author_entries c es) /\
  erase (skipn (length xs) (xs ++ author_entries c es)) = es.
Proof.
  split;[rewrite length_app;lia|].
  rewrite skipn_app,skipn_all,Nat.sub_diag. exact (erase_issued c es).
Qed.
Lemma suffix_enlarged c xs es cut :
  cut <= length xs ->
  erase (skipn cut (xs ++ author_entries c es)) = erase (skipn cut xs) ++ es.
Proof.
  intro Bound. rewrite skipn_app,erase_join. replace (cut-length xs) with 0 by lia.
  rewrite skipn_O,erase_issued;reflexivity.
Qed.

Lemma written_display c d xs es a :
  displays c xs -> retained d -> c_opt d = c_opt c -> c_base d = c_base c ->
  c_last d = c_last c + length es -> cache_ok d -> suffix d = suffix c ++ es ->
  displays d (xs ++ author_entries a es).
Proof.
  intros D Log Opt Base L Cache Data.
  pose proof (display_length _ _ D) as Len.
  pose proof (display_base _ _ D) as Root.
  pose proof (root_bounds _ _ _ Root) as Size.
  apply view_is_log;try assumption.
  - rewrite length_app,issued_length,Len;exact (eq_sym L).
  - rewrite Opt,Base. exact (root_copy _ _ _ _ Root (share_prefix _ _ _ (prefix_app _ _) Size)).
  - rewrite Data,(shown_suffix _ _ D),Base;now rewrite suffix_enlarged.
Qed.

Lemma written_log (s z : scene) c d xs es :
  growth s z -> local_log s c xs -> displays d (xs ++ author_entries (key_here c) es) ->
  c_opt d = c_opt c -> c_hard d = c_hard c -> c_base d = c_base c ->
  leader_history z (key_here c) (xs ++ author_entries (key_here c) es) ->
  local_log z d (xs ++ author_entries (key_here c) es).
Proof.
  intros G [O Origin D H B _] Log Opt Hard Base [A Tape].
  constructor.
  - now rewrite Opt.
  - rewrite Opt,(growth_genesis _ _ G);exact Origin.
  - exact Log.
  - now rewrite Hard.
  - unfold term;now rewrite Base,Hard,Opt.
  - right. exists (key_here c). split.
    + split;[exact A|rewrite Tape;apply prefix_self].
    + unfold term;rewrite Hard;apply le_n.
Qed.

Lemma issued_past s z c d xs :
  earlier_wins s (here c) -> issued_history s z (key_here c) xs ->
  c_opt d = c_opt c -> earlier_wins z (here d).
Proof.
  intros H [By Won Dec Log At Time] Opt. unfold earlier_wins,stable_hard,here.
  rewrite Opt,At,Won;exact H.
Qed.
Lemma issued_owner s z a xs extra :
  leader_history s a xs -> issued_history s z a extra ->
  leader_history z a (xs ++ extra).
Proof.
  intros [A E] [_ Won Dec Tape _ _]. split;[now rewrite Won|now rewrite Tape,E].
Qed.
Lemma issued_prior (s z : scene) a n extra :
  cutoff s a n -> issued_history s z a extra -> cutoff z a n.
Proof.
  intros Cut W. unfold cutoff;rewrite (issued_decisions _ _ _ _ W);exact Cut.
Qed.
Lemma issued_journal s z c xs v extra :
  registry s -> journal s c xs v -> issued_history s z (key_here c) extra -> journal z c xs v.
Proof.
  intros R J W. exact (JournalFrame _ _ _ _ _ R (progress _ _ _ (issued_by _ _ _ _ W))
    (issued_at _ _ _ _ W _) J).
Qed.

Lemma ordinary_projection a es cfg i :
  Forall (ordinary_in a) es -> project_suffix cfg i es = cfg.
Proof.
  intros H;revert i. induction H as [|x tail [_ [_ [Kind _]]] Rest IH];intros i;[reflexivity|].
  cbn [project_suffix]. unfold src_entry_membership. destruct Kind as [->|[-> _]];exact (IH (S i)).
Qed.
Lemma primary_display c d xs es :
  displays c xs -> primary_append c d es -> Forall (ordinary_in (key_here c)) es ->
  displays d (xs ++ author_entries (key_here c) es).
Proof.
  intros D [Frame R Data Ticket] Ordinary.
  assert (Base : c_base d = c_base c) by (rewrite Frame;reflexivity).
  assert (Opt : c_opt d = c_opt c) by (rewrite Frame;reflexivity).
  apply (written_display _ _ _ _ _ D R Opt Base (append_end _ _ _ Ticket));[|exact Data].
  unfold cache_ok,image_config,image. cbn [recov_base recov_suffix].
  rewrite Opt,Base,Data,project_join,(ordinary_projection _ _ _ _ Ordinary).
  rewrite Frame;exact (display_cache _ _ D).
Qed.

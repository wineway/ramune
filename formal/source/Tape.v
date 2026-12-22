Require Export Growth.
Local Opaque ids.

Definition transition_ok_at e := src_entry_membership e = true -> quorum_ok (entry_config e).
Definition sound_tape g t xs :=
  extension (founding g) 0 t (erase xs) /\
  Forall transition_ok_at (erase xs) /\ Forall (fun x => node (author x)) xs.
Definition latest g xs := project_suffix (founding g,0) 0 (erase xs).
Definition end_term xs := entry_term (last (erase xs) empty_entry).

Lemma latest_at_end g xs : config_prefix g xs (length xs) = latest g xs.
Proof. unfold config_prefix. now rewrite firstn_all. Qed.
Lemma valid_before cfg t u xs ys : prefix_of xs ys -> extension cfg u t (erase ys) ->
  extension cfg u t (erase xs).
Proof.
  intros [_ <-]. unfold erase. rewrite <- firstn_map.
  revert cfg u. generalize (length xs) as n. generalize (map bytes ys) as l.
  induction l;intros [|n] cfg u H;try exact I.
  destruct H as [E Rest]. split;[exact E|]. now apply IHl.
Qed.
Lemma valid_later cfg low t u ys : t <= u -> extension cfg low t ys -> extension cfg low u ys.
Proof.
  intro Bound. revert cfg low. induction ys;intros g n H;[exact I|].
  destruct H as [[NZ [L [U More]]] Rest]. split;[split;[exact NZ|split;[exact L|split;[lia|exact More]]]|auto].
Qed.
Lemma each_first {A} (P:A->Prop) n xs : Forall P xs -> Forall P (firstn n xs).
Proof. intro H. rewrite <- (firstn_skipn n xs), Forall_app in H. exact (proj1 H). Qed.
Lemma last_default {A} (xs:list A) x y : xs <> [] -> last xs x = last xs y.
Proof.
  induction xs using rev_ind;[contradiction|]. intro. now rewrite !last_last.
Qed.
Lemma tape_prior g t u xs ys :
  sound_tape g t ys -> prefix_of xs ys -> t <= u -> sound_tape g u xs.
Proof.
  intros [E [F A]] P High. split;[eapply valid_later;[exact High|eapply valid_before;eauto]|].
  destruct P as [_ Cut]. rewrite <-Cut. split;[unfold erase;rewrite <- firstn_map|];
    apply each_first;assumption.
Qed.

Lemma checked_config xs cfg i : quorum_ok (fst cfg) -> Forall transition_ok_at xs ->
  quorum_ok (fst (project_suffix cfg i xs)).
Proof.
  revert cfg i. induction xs;intros cfg i Q H;[exact Q|].
  inversion H;subst. cbn [project_suffix]. apply IHxs;[|assumption].
  destruct (src_entry_membership a) eqn:M;[apply H2;exact M|exact Q].
Qed.

Lemma tape_quorum g t xs :
  quorum_ok (founding g) -> sound_tape g t xs -> quorum_ok (fst (latest g xs)).
Proof.
  intros Q [_ [H _]]. exact (checked_config _ (founding g,0) 0 Q H).
Qed.

Lemma extension_end xs cfg low high :
  low <= high -> extension cfg low high xs ->
  entry_term (last xs (set_entry_term empty_entry low)) <= high.
Proof.
  revert cfg low. induction xs as [|a xs IH];intros cfg low Bound E;[exact Bound|].
  destruct E as [[_ [_ [Upper _]]] Rest].
  pose proof (IH _ _ Upper Rest) as L.
  destruct xs as [|e xs];[exact Upper|]. cbn [last] in L |- *.
  change (entry_term (last (e :: xs) (set_entry_term empty_entry low)) <= high).
  now rewrite (last_default _ _ (set_entry_term empty_entry (entry_term a))) by discriminate.
Qed.

Lemma tape_end g t xs : sound_tape g t xs -> end_term xs <= t.
Proof. intros [E _]. exact (extension_end _ _ _ _ (Nat.le_0_l _) E). Qed.

Lemma concat_valid cfg base xs ys low high d :
  extension (fst cfg) low high xs ->
  extension (fst (project_suffix cfg base xs)) (entry_term (last xs d)) high ys ->
  entry_term d = low ->
  extension (fst cfg) low high (xs ++ ys).
Proof.
  revert cfg base low d. induction xs as [|e xs IH];intros cfg base low d Check Next Initial.
  - now subst low.
  - destruct Check as [First Tail]. split;[exact First|].
    cbn [project_suffix] in Next.
    set (p := if src_entry_membership e then (entry_config e,S base) else cfg) in *.
    assert (Same : fst p = effective (fst cfg) e) by
      (unfold p,effective;destruct (src_entry_membership e);reflexivity).
    rewrite <-Same in Tail |- *. apply (IH p (S base) (entry_term e) e Tail);[|reflexivity].
    destruct xs;[exact Next|]. now rewrite (last_default _ _ d) by discriminate.
Qed.

Lemma tape_append g t xs a e :
  sound_tape g t xs -> node a -> legal_entry (fst (latest g xs)) (end_term xs) t e ->
  transition_ok_at e -> sound_tape g t (xs ++ [authored a e]).
Proof.
  intros [Check [F A]] Node Entry Transition.
  unfold sound_tape,erase. rewrite map_app. split.
  - apply (concat_valid (founding g,0) 0 _ _ _ _ empty_entry Check);[split;[exact Entry|exact I]|reflexivity].
  - split;rewrite Forall_app;split;try assumption;now constructor.
Qed.

Lemma latest_join g xs ys :
  latest g (xs ++ ys) = project_suffix (latest g xs) (length xs) (erase ys).
Proof.
  unfold latest,erase. rewrite map_app,project_join,length_map,Nat.add_0_l. reflexivity.
Qed.
Lemma latest_add g xs a e :
  latest g (xs ++ [authored a e]) =
    if src_entry_membership e then (entry_config e,S (length xs)) else latest g xs.
Proof. rewrite latest_join;reflexivity. Qed.

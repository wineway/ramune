Require Export World.
Local Opaque ids Quorum.

(* A copied slot stays associated with its original campaign. The part
   inherited on election never counts as a new proposal by the winner. *)
Definition authored_data h a i e :=
  In a (elections h) /\ inherited h a < i <= tip h a /\
    command_at h a i = e /\ entry_type e = kind_data.
Definition no_new_data h z :=
  forall a i e, authored_data z a i e -> authored_data h a i e.

Lemma keep_data h z a i e : growth h z ->
  authored_data h a i e -> authored_data z a i e.
Proof.
  intros G [A [Range [Bytes Data]]].
  split;[exact (growth_elections _ _ G _ A)|]. split.
  - unfold inherited in *. rewrite (growth_winner _ _ G _ A).
    pose proof (longer_tip _ _ _ G A). lia.
  - rewrite (prefix_bytes _ _ _ i G A ltac:(lia)). now split.
Qed.
Lemma no_data_change h : no_new_data h h.
Proof. intros a i e Proof;exact Proof. Qed.
Lemma no_data_trans h s z : no_new_data h s -> no_new_data s z -> no_new_data h z.
Proof. intros A B a i e E;exact (A _ _ _ (B _ _ _ E)). Qed.
Lemma same_data h z :
  growth h z -> elections z = elections h -> tapes z = tapes h -> no_new_data h z.
Proof.
  intros G Old Tape a i e. unfold authored_data,inherited,tip,command_at.
  rewrite Old,Tape. intros [A Rest]. rewrite (growth_winner _ _ G _ A) in Rest. now split.
Qed.

Lemma inherited_data (s : scene) c xs voters when :
  no_new_data s (election s c xs voters when).
Proof.
  intros a i e. unfold authored_data,election,pause,tip,inherited,command_at.
  cbn [catalog winners elections tapes]. destruct (key_eq_dec a c) as [->|Ne].
  - rewrite !key_now. cbn [win_tail]. intros [_ [Range _]]. lia.
  - rewrite !key_other by exact Ne. intros [[Same|A] Rest];[congruence|now split].
Qed.

Record offer_id := offer_at {
  offering_as : key;
  prior_tip : nat;
  submitted_values : list (list nat)
}.
Definition offered_slot (input : option offer_id) a i e :=
  match input with
  | Some id => offering_as id = a /\
      exists j p, nth_error (submitted_values id) j = Some p /\
        i = prior_tip id + 1 + j /\ e = datum (period a) p
  | None => False
  end.

(* Every new data slot is explained by the current request. Conversely
   every accepted input occupies its own fresh slot in that campaign. *)
Definition records_data h z input :=
  (forall a i e, authored_data z a i e ->
    authored_data h a i e \/ offered_slot input a i e) /\
  (forall a i e, offered_slot input a i e ->
    authored_data z a i e /\ ~authored_data h a i e).

Lemma no_offers h z : no_new_data h z -> records_data h z None.
Proof. intro H. split;[intros;left;now apply H|intros a i e Bad;contradiction]. Qed.
Lemma without_offers h z : records_data h z None -> no_new_data h z.
Proof. intros [H _] a i e E. destruct (H _ _ _ E);[assumption|contradiction]. Qed.
Lemma records_later h s z input :
  records_data h s input -> no_new_data s z -> growth s z -> records_data h z input.
Proof.
  intros [Before After] NoneHere G. split.
  - intros a i e E. exact (Before _ _ _ (NoneHere _ _ _ E)).
  - intros a i e E. destruct (After _ _ _ E) as [Fact New].
    split;[exact (keep_data _ _ _ _ _ G Fact)|exact New].
Qed.
Lemma other_batch (s : scene) c es a : a <> c ->
  tapes (batch_writes s c es) a = tapes s a.
Proof.
  intro Ne. revert s. induction es as [|e es IH];intro s;[reflexivity|].
  cbn [batch_writes]. rewrite IH. apply tape_other;exact Ne.
Qed.

Lemma batch_bytes (s : scene) c es j e :
  nth_error es j = Some e ->
  command_at (batch_writes s c es) c (tip s c + 1 + j) = e.
Proof.
  intro At. unfold command_at,occupied,tip.
  rewrite (issued_log _ _ _ _ (batch_history s c es)).
  assert (Lookup : nth_error (tapes s c ++ author_entries c es)
    (length (tapes s c) + 1 + j - 1) = Some (authored (nominee c) e)).
  { rewrite nth_error_app2 by lia.
    replace (length (tapes s c) + 1 + j - 1 - length (tapes s c)) with j by lia.
    unfold author_entries. now rewrite nth_error_map,At. }
  rewrite (nth_error_nth _ _ missing Lookup). reflexivity.
Qed.

Lemma batch_slot (s : scene) c es a i e :
  authored_data (batch_writes s c es) a i e ->
  authored_data s a i e \/
    (a = c /\ exists j, i = tip s c + 1 + j /\ nth_error es j = Some e).
Proof.
  set (z := batch_writes s c es).
  pose proof (batch_history s c es) as History. fold z in History.
  pose proof (extended _ _ (progress _ _ _ (issued_by _ _ _ _ History))) as G.
  intros [A [[Low High] [Bytes Kind]]]. rewrite (issued_elections _ _ _ _ History) in A.
  unfold inherited in Low;rewrite (growth_winner _ _ G _ A) in Low.
  destruct (le_dec i (tip s a)) as [Old|New].
  - left. rewrite (prefix_bytes _ _ _ i G A ltac:(lia)) in Bytes. repeat split;assumption.
  - right. destruct (key_eq_dec a c) as [->|Other].
    2: { unfold tip,z in High;rewrite other_batch in High by exact Other. contradiction. }
    split;[reflexivity|]. set (j := i - (tip s c + 1)).
    assert (At : i = tip s c + 1 + j) by (unfold j;lia).
    exists j. split;[exact At|].
    assert (Bound : j < length es).
    { unfold tip in High;rewrite (issued_log _ _ _ _ History),length_app in High.
      unfold author_entries in High;rewrite length_map in High.
      unfold tip in At. lia. }
    pose proof (nth_error_nth' es empty_entry Bound) as N.
    unfold z in Bytes. rewrite At,(batch_bytes s c _ _ _ N) in Bytes. now rewrite N,Bytes.
Qed.

Lemma metadata_only (s : scene) c e : entry_type e <> kind_data -> no_new_data s (addition s c e).
Proof.
  intros Ne a i x H. destruct (batch_slot s c [e] _ _ _ H) as [Old|[_ [j [_ At]]]];[exact Old|].
  destruct j as [|[|j]];try discriminate. injection At as ->.
  exact (False_rect _ (Ne (proj2 (proj2 (proj2 H))))).
Qed.

Theorem BatchOrigins (s : scene) a ps :
  registry s -> In a (elections s) ->
  records_data s (batch_writes s a (map (datum (period a)) ps))
    (Some (offer_at a (tip s a) ps)).
Proof.
  intros R A. set (es := map (datum (period a)) ps). set (z := batch_writes s a es).
  pose proof (batch_history s a es) as History. fold z in History.
  pose proof (extended _ _ (progress _ _ _ (issued_by _ _ _ _ History))) as G.
  split.
  - intros b i e E. destruct (batch_slot s a es _ _ _ E) as [Old|[-> [j [Index At]]]];[now left|].
    right. split;[reflexivity|]. unfold es in At. rewrite nth_error_map in At.
    destruct (nth_error ps j) as [p|] eqn:P;[|discriminate].
    injection At as <-. exists j,p. split;[exact P|now split].
  - intros b i e [Eq [j [p [At [Index ->]]]]]. change (a = b) in Eq. subst b.
    change (i = tip s a + 1 + j) in Index. subst i.
    change (nth_error ps j = Some p) in At.
    assert (N : nth_error es j = Some (datum (period a) p)) by (unfold es;now rewrite nth_error_map,At).
    split.
    + split;[exact (growth_elections _ _ G _ A)|]. split.
      * unfold inherited. rewrite (growth_winner _ _ G _ A).
        pose proof (tail_bound _ _ (shape _ (provenance _ R)) A).
        assert (J : j < length es) by (apply nth_error_Some;congruence).
        unfold tip,inherited in *. rewrite (issued_log _ _ _ _ History),length_app.
        unfold author_entries;rewrite length_map. lia.
      * split;[exact (batch_bytes _ _ _ _ _ N)|reflexivity].
    + intros [_ [Range _]]. lia.
Qed.

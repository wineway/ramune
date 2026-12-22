Require Export ReadEvidence.
Local Opaque ids Quorum tip set_eq.

(* A decision announces a new upper bound. An observation is an indexed
   prefix, so one callback, restore or applied span need not reach it. *)
Inductive notification :=
| announce (d : certificate)
| observe_at (replica : nat) (history : list item) (index : nat) (witness : certificate).

Definition justified h previous e :=
  match e with
  | announce d => In d (decisions h)
  | observe_at n xs k d =>
      node n /\ 0 < k /\ In (announce d) previous /\ certifies h xs k d
  end.
Inductive account h : list notification -> Prop :=
| empty_account : account h []
| next_account events e : account h events -> justified h events e -> account h (events ++ [e]).
Definition accounted h events :=
  account h events /\ forall d, In d (decisions h) -> In (announce d) events.

Lemma justified_later s z events e :
  registry s -> growth s z -> justified s events e -> justified z events e.
Proof.
  intros R G. destruct e as [d|n xs k d];cbn [justified];[apply (growth_decisions _ _ G)|].
  intros [N [Pos [Earlier [D [Bound Same]]]]].
  pose proof (decision_owner _ _ (all_direct _ R _ D)) as A.
  split;[exact N|]. split;[exact Pos|]. split;[exact Earlier|].
  split;[exact (growth_decisions _ _ G _ D)|]. split;[exact Bound|].
  exact (share_trans _ _ _ _ Same (share_prefix _ _ _ (growth_tape _ _ G _ A) (proj1 (proj2 Same)))).
Qed.
Lemma account_later s z events :
  registry s -> growth s z -> account s events -> account z events.
Proof. intros R G Acc. induction Acc;constructor;[auto|exact (justified_later _ _ _ _ R G H)]. Qed.

Lemma keep_account s z events :
  registry s -> growth s z -> decisions z = decisions s ->
  accounted s events -> accounted z events.
Proof.
  intros R G E [A D]. split;[exact (account_later _ _ _ R G A)|now rewrite E].
Qed.
Lemma record_decision s z events d :
  registry s -> growth s z -> decisions z = d::decisions s ->
  accounted s events -> accounted z (events ++ [announce d]).
Proof.
  intros R G E [A D]. split.
  - constructor;[exact (account_later _ _ _ R G A)|]. change (In d (decisions z)). rewrite E;now left.
  - intros q Q. rewrite E in Q. apply in_or_app. destruct Q as [<-|Q];[right;now left|now left;apply D].
Qed.
Lemma record_delivery h events n xs k :
  accounted h events -> node n -> 0 < k -> covered h xs k ->
  exists d, certifies h xs k d /\ accounted h (events ++ [observe_at n xs k d]).
Proof.
  intros [A D] N Pos [Z|[d Proof]];[lia|]. exists d. split;[exact Proof|]. split.
  - constructor;[exact A|]. split;[exact N|]. split;[exact Pos|]. split;[apply D;exact (proj1 Proof)|exact Proof].
  - intros q Q. apply in_or_app;left;auto.
Qed.

Definition blank_view := visible (decision vacant_key 0 0 0 []) 0 [] (fun _ => 0) (fun _ => []).
Definition apply_view h old e :=
  match e with
  | announce d =>
      if committed_size old <? position d
      then visible d (position d) (log_keys h (custodian d)) (locations old) (views old)
      else old
  | observe_at n _ k d =>
      visible (exposed old) (committed_size old) (exposed_log old)
        (update (locations old) n k) (update (views old) n (log_keys h (custodian d)))
  end.
Definition play h events := fold_left (apply_view h) events blank_view.
Definition playback h events i := play h (firstn i events).

Lemma play_more h events e : play h (events ++ [e]) = apply_view h (play h events) e.
Proof. unfold play. now rewrite fold_left_app. Qed.

Lemma announced_size h events d : In (announce d) events -> position d <= committed_size (play h events).
Proof.
  induction events using rev_ind;[contradiction|]. rewrite in_app_iff,play_more.
  destruct x as [q|n xs k a];cbn [In apply_view].
  - destruct (Nat.ltb_spec (committed_size (play h events)) (position q));
      cbn [committed_size];intros [Old|[Eq|No]];try contradiction;
      [specialize (IHevents Old)|injection Eq as ->|specialize (IHevents Old)|injection Eq as ->];lia.
  - intros [Old|[Eq|No]];[now apply IHevents|discriminate|contradiction].
Qed.
Lemma node_name n : node n -> In n names.
Proof. intro N. apply in_seq. unfold node in N. lia. Qed.
Lemma one_application h events e : TEndpoints h -> justified h events e ->
  TNext h (play h events) (play h (events ++ [e])) \/
  Tvars h (play h (events ++ [e])) = Tvars h (play h events).
Proof.
  intros E J. rewrite play_more. destruct e as [d|n xs k d];cbn [apply_view].
  - destruct (Nat.ltb_spec (committed_size (play h events)) (position d));[|now right].
    left;left. exists d. split;[exact J|]. split;[lia|]. repeat split.
  - destruct J as [N [Pos [Before [D [Bound Copy]]]]].
    left;right. exists n. split;[now apply node_name|].
    exists (custodian d). split;[exact (proj1 (end_bound _ _ E D))|].
    exists d. split;[exact D|]. exists k.
    split;[pose proof (announced_size h _ _ Before);lia|].
    split;[exact (owner_observes _ _ _ E D Bound)|]. repeat split.
Qed.

Lemma recorded_step h events i e : account h events -> nth_error events i = Some e ->
  justified h (firstn i events) e.
Proof.
  intro A. induction A.
  - destruct i;discriminate.
  - destruct (lt_dec i (length events)) as [Old|New].
    + rewrite nth_error_app1 by lia. rewrite (prefix_part _ _ i (prefix_app events [e0]) ltac:(lia)).
      apply IHA.
    + rewrite nth_error_app2 by lia. destruct (i-length events) eqn:K.
      * intro Eq. injection Eq as <-. replace i with (length events) by lia.
        rewrite (proj2 (prefix_app events [e0])). exact H.
      * destruct n;discriminate.
Qed.
Lemma nth_more {A} (events:list A) i e :
  nth_error events i = Some e -> firstn (S i) events = firstn i events ++ [e].
Proof.
  revert i. induction events;intros [|i] H;try discriminate.
  - injection H as <-. reflexivity.
  - change (a :: firstn (S i) events = a :: (firstn i events ++ [e])). f_equal;now apply IHevents.
Qed.

Theorem ApplicationProjection h events :
  TEndpoints h -> account h events -> TSpec h (playback h events).
Proof.
  intros E A. split.
  - split;[reflexivity|]. split;[apply set_same|]. split;[apply set_same|]. reflexivity.
  - intro i. unfold playback. destruct (nth_error events i) as [e|] eqn:At.
    + rewrite (nth_more _ _ _ At). exact (one_application _ _ _ E (recorded_step _ _ _ _ A At)).
    + apply nth_error_None in At. rewrite !firstn_all2 by lia. now right.
Qed.
Theorem ObservedBytes h events i n xs k d :
  TEndpoints h -> account h events -> nth_error events i = Some (observe_at n xs k d) ->
  let post := playback h events (S i) in
  locations post n = k /\ views post n = log_keys h (custodian d) /\
  k <= committed_size post /\ firstn k xs = firstn k (tapes h (custodian d)) /\
  forall j, 1 <= j <= k -> bytes (occupied xs j) = command_at h (custodian d) j.
Proof.
  intros E A At. unfold playback. rewrite (nth_more _ _ _ At),play_more.
  destruct (recorded_step _ _ _ _ A At) as [N [Pos [Before [D [Bound Copy]]]]].
  cbn [apply_view locations views committed_size]. unfold update. rewrite Nat.eqb_refl.
  split;[reflexivity|]. split;[reflexivity|]. split;[pose proof (announced_size h _ _ Before);lia|].
  split;[exact (proj2 (proj2 Copy))|]. intros j J. unfold command_at;now rewrite (share_slot _ _ _ _ Copy J).
Qed.

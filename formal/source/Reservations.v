Require Export Notification.
Local Opaque ids Quorum.

Record appended_ticket c d w : Prop := {
  append_ticket : io_id w = fresh_ticket c (S (c_last c));
  append_positive : 0 < width w;
  append_options : c_opt d = c_opt c;
  append_durable : c_durable d = c_durable c;
  append_serial : c_serial d = S (c_serial c);
  append_end : c_last d = c_last c + width w;
  append_existing : forall i, src_core_start c < i <= c_last c -> metadata d i = metadata c i;
  append_descriptor : metadata d (S (c_last c)) =
    mk_log_slot (S (c_serial c)) (width w) false 0 0 0;
  append_others : forall i, S (c_last c) < i <= c_last d -> metadata d i = empty_log_slot
}.

Lemma ticket_split c d w i :
  appended_ticket c d w -> src_core_start c <= c_durable c -> live_slot d i ->
  (live_slot c i /\ slot_tied c d i) \/
  (i = S (c_last c) /\ active_id d i = io_id w).
Proof.
  intros [Tag N O D Srl L Old New Other] Root [[Low High] Size].
  destruct (le_dec i (c_last c)) as [Before|After].
  - specialize (Old i ltac:(lia)). rewrite Old in Size. left.
    split;[unfold live_slot;lia|unfold slot_tied;rewrite Old;auto].
  - destruct (Nat.eq_dec i (S (c_last c))) as [->|Later].
    + right. split;[reflexivity|]. unfold active_id. rewrite O,New,Tag. reflexivity.
    + rewrite Other in Size by lia. exfalso;exact (Nat.lt_irrefl 0 Size).
Qed.
Theorem ReserveOrdinary c d v w i :
  channel_bound (c_opt c) (c_serial c) v -> tickets c v i ->
  src_core_start c <= c_durable c -> appended_ticket c d w ->
  channel_bound (c_opt d) (c_serial d) (enqueue v w) /\ tickets d (enqueue v w) i.
Proof.
  intros V T Root App.
  pose proof (append_ticket _ _ _ App) as Tag.
  destruct (ChannelSubmission _ _ _ w V ltac:(rewrite Tag;reflexivity) ltac:(rewrite Tag;reflexivity))
    as [New [_ [_ NotDone]]].
  split;[rewrite (append_options _ _ _ App),(append_serial _ _ _ App);exact New|].
  pose proof (append_durable _ _ _ App) as D. pose proof (append_end _ _ _ App) as L.
  pose proof (append_descriptor _ _ _ App) as Head.
  constructor.
  - intros k K Done. destruct (le_dec k (c_last c)).
    + rewrite (append_existing _ _ _ App k ltac:(lia)) in Done |- *.
      apply (ticket_positive _ _ _ T);auto;lia.
    + destruct (Nat.eq_dec k (S (c_last c))) as [->|H].
      * rewrite Head in Done;discriminate.
      * rewrite (append_others _ _ _ App k ltac:(lia)) in Done;discriminate.
  - intros k K. destruct (ticket_split _ _ _ _ App Root K) as [[Old Same]|[-> Id]].
    + destruct (ticket_head _ _ _ T _ Old) as [U [I C]].
      destruct (tied_id _ _ _ (append_options _ _ _ App) Same) as [E P].
      rewrite E,P,(proj2 (proj2 Same)). split;[lia|]. split;[now right|exact C].
    + unfold through. rewrite Id,Head. cbn [slot_length slot_complete].
      split;[lia|]. split;[now left|]. split;[discriminate|intro H;contradiction].
  - intros k K High. destruct (ticket_split _ _ _ _ App Root K) as [[Old Same]|[-> Id]].
    + destruct (tied_id _ _ _ (append_options _ _ _ App) Same) as [E P]. rewrite P in High.
      destruct (ticket_waiting _ _ _ T _ Old High) as [a [I [X Y]]].
      exists a. split;[apply in_or_app;now left|]. rewrite E,(proj1 (proj2 Same)). auto.
    + exists w. split;[apply in_or_app;right;now left|]. rewrite Id,Head. auto.
Qed.

Lemma staged_ticket c ps d :
  staged c ps d -> 0 < length ps -> appended_ticket c d (data_write c ps).
Proof.
  intros [Frame Valid Old New] Len.
  assert (Count : width (data_write c ps) = length ps) by
    (change (length (data_batch c ps) = length ps);unfold data_batch;apply length_map).
  constructor.
  - unfold data_write,new_write. rewrite Nat.add_1_r. reflexivity.
  - lia.
  - rewrite Frame;reflexivity.
  - rewrite Frame;reflexivity.
  - rewrite Frame;reflexivity.
  - rewrite Frame,Count;reflexivity.
  - intros i I;exact (proj2 (Old i I)).
  - specialize (New _ _ (nth_error_nth' ps [] Len)). rewrite Count.
    now rewrite <-Nat.add_1_r, <- (Nat.add_0_r (c_last c+1)) at 1.
  - intros i I. rewrite Frame in I. change (S (c_last c) < i <= c_last c + length ps) in I.
    set (k := i - (c_last c + 1)).
    pose proof (proj2 (New _ _ (nth_error_nth' ps [] (n:=k) ltac:(unfold k;lia)))) as Slot.
    replace (c_last c + 1 + k) with i in Slot by (unfold k;lia).
    now rewrite (proj2 (Nat.eqb_neq k 0) ltac:(unfold k;lia)) in Slot.
Qed.

(* Marking a freshly allocated range, including the inaugural no-op,
   creates one descriptor regardless of its length. *)
Lemma delta_ticket c a es :
  retained c -> log_delta c es a ->
  c_durable a = c_durable c -> c_serial a = c_serial c ->
  0 < length es ->
  appended_ticket c (mark a (S (c_last c)) (length es))
    (new_write c operation_append (S (c_last c)) es).
Proof.
  intros R [Log L O Start H Old New] D Serial Len.
  pose proof (live_range _ R).
  assert (Empty : forall i, c_last c < i <= c_last a -> metadata a i = empty_log_slot).
  { intros i I. set (k := i - (c_last c + 1)).
    pose proof (proj2 (New _ _ (nth_error_nth' es empty_entry (n:=k) ltac:(unfold k;lia)))) as Slot.
    replace (c_last c + 1 + k) with i in Slot by (unfold k;lia). exact Slot. }
  destruct (OrdinaryTicket a (S (c_last c)) (length es) Log ltac:(lia) (Empty (S (c_last c)) ltac:(lia)))
    as [_ [_ [_ [_ [_ [Slot [_ Before]]]]]]].
  constructor;try reflexivity.
  - exact Len.
  - exact O.
  - exact D.
  - rewrite <-Serial;reflexivity.
  - exact L.
  - intros i I. rewrite Before by lia. exact (proj2 (Old _ I)).
  - rewrite Slot,Serial;reflexivity.
  - intros i I. change (S (c_last c) < i <= c_last a) in I. rewrite Before by lia;apply Empty;lia.
Qed.

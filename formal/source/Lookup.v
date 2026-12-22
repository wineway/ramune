Require Export Follow.

Definition live_tag w m j :=
  flight_seq (packet_at w (msg_from m) j) = msg_seq m.
Definition first_match w m i j :=
  i <= j < inflight_count w (msg_from m) /\ live_tag w m j /\
  forall k, i <= k < j -> ~live_tag w m k.
Definition unmatched w m i :=
  forall j, i <= j < inflight_count w (msg_from m) -> ~live_tag w m j.

Section Lookup.
  Variable w : replication_window_t.
  Variable m : message_t.
  Variable handle : nat -> replication_window_t * bool.
  Let a := msg_from m.
  Let n := inflight_count w a.
  Definition find_flight i : flow nat (replication_window_t * bool) :=
    if i <? n then if negb (msg_seq m =? flight_seq (packet_at w a i)) then again (S i)
      else answer (handle i)
    else leave i.

  Lemma search_defined check :
    (forall i, i <= n -> check i) ->
    forall fuel i, i <= n -> n < i + fuel -> cycle_safe fuel find_flight check i.
  Proof.
    intros Def. induction fuel;intros i I F;[lia|].
    cbn [cycle_safe]. split;[auto|]. unfold find_flight.
    destruct (Nat.ltb_spec i n); [|exact Logic.I].
    destruct (negb _);[apply IHfuel;lia|exact Logic.I].
  Qed.

  Lemma search_result fuel i :
    i <= n -> n < i + fuel ->
    let r := cycle fuel find_flight i in
    (r = inl n /\ unmatched w m i) \/
    exists j, first_match w m i j /\ r = inr (handle j).
  Proof.
    revert i. induction fuel;intros i I F;[lia|].
    cbn [cycle]. unfold find_flight at 1 3.
    destruct (Nat.ltb_spec i n) as [Inside|After].
    - destruct (Nat.eqb_spec (msg_seq m) (flight_seq (packet_at w a i))) as [Found|Miss].
      + right. exists i. split;[|reflexivity]. split;[unfold n,a in *;lia|].
        split;[exact (eq_sym Found)|intros;lia].
      + assert (Absent : ~ live_tag w m i) by (intro H;apply Miss;exact (eq_sym H)).
        destruct (IHfuel (S i) ltac:(lia) ltac:(lia)) as [[End NoneLeft]|[j [[J [Tag Prefix]] Out]]].
        * left. split;[exact End|]. intros k B. destruct (Nat.eq_dec k i) as [->|D];auto.
          apply NoneLeft;lia.
        * right. exists j. split;[|exact Out]. split;[lia|]. split;[auto|].
          intros k B. destruct (Nat.eq_dec k i) as [->|D];auto. apply Prefix;lia.
    - left. split;[f_equal;lia|]. unfold unmatched. intros j B. change (i <= j < n) in B. lia.
  Qed.
End Lookup.

Lemma inflight_defined w i x : rep_ok w -> node i ->
  req_replication_window_inflight w i x.
Proof.
  intros W I. destruct (storage_bound w i x W I) as [A [B C]].
  exact (conj (proj1 I) (conj A (conj (proj1 (depth_range _ W)) (conj B C)))).
Qed.

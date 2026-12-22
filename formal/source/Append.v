Require Export Bounds.

(* The source constructor, the follower and a leader proposal share this
   primitive. Configuration entries additionally refresh the projection and
   invalidate a pending read. *)
Definition with_log c last r := set_c_log (set_c_last c last) r.
Definition append_one c e := src_core_append_entry c e.
Definition append_many c xs := fold_left src_core_append_entry xs c.
Definition fits c n :=
  c_last c + n < log_limit /\
  c_last c - src_core_start c + n <= opt_capacity (c_opt c).

Lemma space_fits c n reserve : src_core_space c n reserve = true -> fits c n.
Proof.
  unfold src_core_space, fits. rewrite !andb_true_iff, !Nat.leb_le, Nat.ltb_lt. lia.
Qed.

Lemma space_defined c n reserve :
  options_ok (c_opt c) -> retained c -> c_durable c <= c_last c -> reserve <= 3 ->
  req_core_space c n reserve.
Proof.
  intros [Id G Inc Gen Cap Batch Win Pipe Budget Img] [R S Top L C M] D Small.
  pose proof (proj2 machine_bounds). unfold req_core_space. rewrite !andb_true_iff, !Nat.leb_le.
  split; [lia|]. split; [intro; split; [apply start_defined|lia]|lia].
Qed.

Lemma append_shape c e :
  let next := with_log c (S (c_last c)) (write_slot (c_log c) (S (c_last c)) e) in
  append_one c e =
    if src_entry_membership e
    then set_c_read (set_c_config_index (set_c_config next (entry_config e))
                       (S (c_last c))) empty_pending_read
    else next.
Proof.
  unfold append_one, src_core_append_entry, src_core_append, src_entry_membership.
  cbn zeta. destruct (orb _ _); reflexivity.
Qed.

Lemma append_fields c e :
  c_last (append_one c e) = S (c_last c) /\
  c_log (append_one c e) = write_slot (c_log c) (S (c_last c)) e /\
  c_opt (append_one c e) = c_opt c /\
  src_core_start (append_one c e) = src_core_start c /\
  c_hard (append_one c e) = c_hard c.
Proof.
  rewrite append_shape. destruct (src_entry_membership e); repeat split; reflexivity.
Qed.

Record log_delta c (xs : list entry_t) d : Prop := {
  delta_retained : retained d;
  delta_last : c_last d = c_last c + length xs;
  delta_opt : c_opt d = c_opt c;
  delta_start : src_core_start d = src_core_start c;
  delta_hard : c_hard d = c_hard c;
  delta_before : forall i, src_core_start c < i <= c_last c ->
     contents d i = contents c i /\ metadata d i = metadata c i;
  delta_after : forall j e, nth_error xs j = Some e ->
     contents d (c_last c + 1 + j) = e /\ metadata d (c_last c + 1 + j) = empty_log_slot
}.

Lemma append_result c e : retained c -> fits c 1 -> bounded e ->
  req_core_append_entry c e /\ log_delta c [e] (append_one c e).
Proof.
  intros H [Top Free] B. destruct H as [R S L Size C M].
  pose proof (proj2 machine_bounds).
  destruct (RingStore _ (Datatypes.S (c_last c)) _ R ltac:(lia) B)
    as [Safe [R' [C' [M' [Value [Fresh Old]]]]]].
  split.
  - unfold req_core_append_entry, req_core_append. rewrite Nat.ltb_lt.
    split; [apply start_defined|]. split; [lia|]. split; [lia|]. split; [lia|]. exact Safe.
  - destruct (append_fields c e) as [Last [Log [Opts [Start Hard]]]].
    constructor; auto.
    + constructor; rewrite ?Last, ?Log, ?Opts, ?Start, ?C', ?M'; auto; lia.
    + cbn [length]. lia.
    + intros i I. unfold contents, metadata. rewrite Log. apply Old; lia.
    + intros [|[|j]] x E; try discriminate. inversion E; subst.
      unfold contents, metadata. rewrite Log. replace (c_last c + 1 + 0) with (Datatypes.S (c_last c)) by lia.
      auto.
Qed.

Lemma delta_cons c e xs d : retained c ->
  log_delta c [e] (append_one c e) -> log_delta (append_one c e) xs d ->
  log_delta c (e::xs) d.
Proof.
  intros Rc [R1 L1 O1 S1 H1 Before1 After1] [R L O Start Hard Before After].
  cbn [length] in L1. constructor; auto; try congruence.
  - cbn [length]. lia.
  - intros i I. specialize (Before i ltac:(lia)). specialize (Before1 i I). intuition congruence.
  - intros [|j] x E.
    + specialize (After1 0 x E). specialize (Before (c_last c + 1 + 0)).
      pose proof (live_range _ Rc).
      specialize (Before ltac:(lia)). intuition congruence.
    + replace (c_last c + 1 + S j) with (c_last (append_one c e) + 1 + j) by lia.
      exact (After j x E).
Qed.

Theorem AppendRange c xs : retained c -> fits c (length xs) -> Forall bounded xs ->
  fold_safe src_core_append_entry req_core_append_entry xs c /\
  log_delta c xs (append_many c xs).
Proof.
  revert c. induction xs as [|e xs IH]; intros c R [Top Free] Payload.
  - split; [exact I|]. change (log_delta c [] c).
    constructor; auto; try (cbn [length];lia). intros [|j] x H; discriminate.
  - cbn [length] in Top, Free. inversion Payload as [|? ? B Rest]; subst.
    destruct (append_result c e R ltac:(unfold fits;lia) B) as [Safe Step].
    pose proof (append_fields c e) as [L [_ [O [A _]]]].
    destruct (IH (append_one c e) (delta_retained _ _ _ Step)
       ltac:(unfold fits; rewrite L,O,A; pose proof (live_range _ R); lia) Rest) as [Checks Delta].
    split; [split; auto|]. eapply delta_cons; eauto.
Qed.

Definition datum t (payload : list nat) := mk_entry t kind_data empty_configuration payload.
Definition data_batch c := map (datum (hard_term (c_hard c))).
Definition add_value c p := src_core_append c (hard_term (c_hard c)) kind_data empty_configuration p.
Definition add_safe c p := req_core_append c (hard_term (c_hard c)) kind_data empty_configuration p.
Definition add_values c ps := fold_left add_value ps c.

Lemma data_fold c ps :
  append_many c (data_batch c ps) = add_values c ps /\
  (fold_safe src_core_append_entry req_core_append_entry (data_batch c ps) c <->
   fold_safe add_value add_safe ps c) /\
  add_values c ps =
    with_log c (c_last (add_values c ps)) (c_log (add_values c ps)).
Proof.
  revert c. induction ps as [|p ps IH]; intro c.
  - split; [reflexivity|]. split; [reflexivity|]. destruct c. reflexivity.
  - pose proof (IH (add_value c p)) as [E [R Frame]].
    assert (H : data_batch c ps = data_batch (add_value c p) ps) by reflexivity.
    unfold data_batch at 1 2. cbn [map]. fold (data_batch c ps).
    rewrite H. split; [exact E|]. split.
    + cbn [fold_safe]. apply and_iff_compat_l. apply R.
    + exact Frame.
Qed.

Lemma delta_view c xs d : retained c -> log_delta c xs d -> 0 < length xs ->
  length xs <= opt_batch (c_opt c) ->
  src_core_view d (c_last c + 1) (length xs) = xs.
Proof.
  intros Rc [R L O A H Before After] N Bound.
  assert (F : src_core_start d < c_last c + 1).
  { pose proof (live_range _ Rc). lia. }
  rewrite ViewExact by (auto; rewrite ?O; lia).
  apply nth_error_ext. intro j. destruct (lt_dec j (length xs)) as [J|J].
  - rewrite nth_error_map, (nth_error_nth' (n:=j) (seq (c_last c + 1) (length xs)) 0 ltac:(now rewrite length_seq)).
    rewrite seq_nth by auto. cbn [option_map]. pose proof (nth_error_nth' _ empty_entry J) as SomeX.
    rewrite (proj1 (After j _ SomeX)). auto.
  - assert (A1 : nth_error (map (contents d) (seq (c_last c + 1) (length xs))) j = None)
      by (apply nth_error_None; rewrite length_map,length_seq;lia).
    rewrite A1.
    symmetry. apply nth_error_None. lia.
Qed.

(* Public proof interface. Both sides are generated from the build inputs.
   The hypotheses of a proof cannot silently grow by editing its proof file. *)
Require Import Machine Library Masks Cpp Spec Quorum Selection Threshold PilotSafety.

Theorem calculations_defined :
  (forall i, ok_bit i) /\
  (forall m, word m -> ok_each 64 m) /\
  (forall a b r, ok_all a b /\ ok_quorum a b r) /\
  (forall choose a b peers self durable,
    nth_element choose -> word a -> a <> 0%N -> word b -> node self ->
    ok_index peers self durable a b).
Proof.
  exact (conj BitDefined (conj EachDefined (conj QuorumDefined IndexDefined))).
Qed.

Definition replies_checked :
  forall voters next replies,
    word voters -> word next -> word replies ->
    (cpp_quorum voters next replies = true <->
     Quorum (Sets (ids voters) (ids next)) (ids replies) = true)
  := QuorumSource.

Definition index_checked :
  forall choose voters next peers self durable k,
    nth_element choose -> word voters -> voters <> 0%N -> word next -> node self ->
    safe_threshold voters peers self durable /\
    (next <> 0%N -> safe_threshold next peers self durable) /\
    (k <= cpp_index choose peers self durable voters next <->
    Quorum (Sets (ids voters) (ids next))
      (responders voters next peers self durable k) = true)
  := QuorumIndexSource.

(* Set semantics of the SANY operators used by the pilot. Duplicate-free
   carriers give finite cardinality. Equal members of a joint family do not
   need special treatment when universally quantified. *)
Theorem FamilyInterpretation a b s :
  Quorum (Sets a b) s = true <->
  forall c, (c = a \/ b <> [] /\ c = b) ->
    length c < length (filter (contains s) c) * 2.
Proof.
  unfold Quorum, Sets, empty, Majority, intersection.
  destruct b as [|i b]; cbn [length Nat.eqb forallb]; rewrite !andb_true_iff, !Nat.ltb_lt.
  - split.
    + intros [H _] c [-> | [Hfalse _]]; [exact H|contradiction].
    + intros H. split; [apply H; auto|reflexivity].
  - split.
    + intros [H [K _]] c [-> | [_ ->]]; auto.
    + intro H. split; [apply H; auto|]. split; [apply (H (i :: b)); right; split; congruence|reflexivity].
Qed.

Theorem IntersectionInterpretation c s :
  NoDup c -> NoDup (intersection c s) /\
  forall i, In i (intersection c s) <-> In i c /\ In i s.
Proof.
  intro H. split; [now apply NoDup_filter|].
  intro i. unfold intersection. now rewrite filter_In, contains_spec.
Qed.

Example ExcludedLeader :
  cpp_index reference (fun slot => if slot =? 0 then 4 else 9) 64 0 3 2 = 4.
Proof. vm_compute. reflexivity. Qed.

Example HighestVoter : cpp_each 64 (cpp_bit 64) = Some [64].
Proof. vm_compute. reflexivity. Qed.

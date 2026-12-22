Require Import Machine Masks Spec Cpp Quorum Selection.
Local Opaque ids cpp_each.

(* The logical map is one based. The physical std::array is zero based. *)
Definition frontier (peers : nat -> nat) self durable i :=
  if i =? self then durable else peers (i - 1).

Definition responders voters next peers self durable k :=
  filter (fun i => k <=? frontier peers self durable i) (ids (cpp_all voters next)).

Lemma responders_spec v n p s d k i :
  In i (responders v n p s d k) <->
  (In i (ids v) \/ In i (ids n)) /\ k <= frontier p s d i.
Proof. unfold responders, cpp_all. rewrite filter_In, union_ids, Nat.leb_le. tauto. Qed.

Lemma responders_unique v n p s d k : NoDup (responders v n p s d k).
Proof. apply NoDup_filter, ids_unique. Qed.

Lemma length_filter_map {A} (f : A -> nat) k xs :
  above k (map f xs) = length (filter (fun i => k <=? f i) xs).
Proof.
  unfold above. induction xs as [|a xs IH]; auto. cbn [map filter].
  destruct (k <=? f a); cbn [length]; congruence.
Qed.

Lemma counts_correspond v n p s d k m visits :
  (m = v \/ m = n) -> Permutation (ids m) visits ->
  above k (map (cpp_store p s d) visits) =
    length (intersection (ids m) (responders v n p s d k)).
Proof.
  intros Part P. rewrite length_filter_map, <- (filter_size_perm _ _ _ P).
  unfold intersection. f_equal. apply filter_ext_in. intros i Hin.
  apply eq_true_iff_eq. rewrite contains_spec, responders_spec, Nat.leb_le.
  unfold frontier, cpp_store, cpp_match. destruct Part as [-> | ->]; tauto.
Qed.

(* At step j only slots [0,j) have been initialized. No store can overflow
   the buffer or access a peer outside [0,64). *)
Definition safe_fill visits :=
  forall j i, nth_error visits j = Some i ->
    j < 64 /\ 1 <= i <= 64 /\ i - 1 < 64 /\ i < 256.

Lemma array_bounds m visits : Permutation (ids m) visits -> safe_fill visits.
Proof.
  intros P j i E. pose proof (nth_error_In _ _ E) as Hin.
  apply (Permutation_in _ (Permutation_sym P)) in Hin. apply ids_spec in Hin.
  assert (L : j < length visits) by (apply nth_error_Some; congruence).
  rewrite <- (Permutation_length P) in L. pose proof (ids_bound m).
  unfold node in *. lia.
Qed.

Definition safe_threshold m p s d :=
  exists visits,
    cpp_each 64 m = Some visits /\ safe_fill visits /\
    initialized (cpp_buffer p s d visits) = map (frontier p s d) visits /\
    safe_select (cpp_buffer p s d visits).

Theorem ThresholdSource choose v n p s d k m :
  nth_element choose -> (m = v \/ m = n) -> word m -> m <> 0%N ->
  safe_threshold m p s d /\
  (k <= cpp_threshold choose p s d m <->
    Majority (ids m) (responders v n p s d k) = true).
Proof.
  intros Law Part W Live.
  destruct (EachSource m W) as [vs [E [_ [Bound [_ P]]]]].
  assert (Len : count (cpp_buffer p s d vs) = length (ids m)).
  { change (length (map (cpp_store p s d) vs) = length (ids m)).
    rewrite length_map. symmetry. apply Permutation_length, P. }
  assert (Pos : 0 < count (cpp_buffer p s d vs)).
  { rewrite Len. assert (ids m <> []) by (rewrite empty_ids by auto; auto).
    destruct (ids m); [congruence|cbn [length]; lia]. }
  assert (Cap : count (cpp_buffer p s d vs) <= capacity (cpp_buffer p s d vs)).
  { rewrite Len. apply ids_bound. }
  destruct (SelectSource choose _ k Law Pos Cap) as [Safe Eq].
  split.
  - exists vs. split; [auto|]. split; [apply (array_bounds m _ P)|]. split; [reflexivity|exact Safe].
  - unfold cpp_threshold. rewrite E. cbn beta iota zeta. rewrite Eq, Len.
    change (length (ids m) < above k (map (cpp_store p s d) vs) * 2 <-> Majority (ids m) (responders v n p s d k) = true).
    rewrite (counts_correspond v n p s d k m vs Part P). unfold Majority. now rewrite Nat.ltb_lt.
Qed.

Theorem QuorumIndexSource choose voters next peers self durable k :
  nth_element choose -> word voters -> voters <> 0%N -> word next -> node self ->
  safe_threshold voters peers self durable /\
  (next <> 0%N -> safe_threshold next peers self durable) /\
  (k <= cpp_index choose peers self durable voters next <->
   Quorum (Sets (ids voters) (ids next)) (responders voters next peers self durable k) = true).
Proof.
  intros Law W V Nw Self.
  destruct (ThresholdSource choose voters next peers self durable k voters Law
              (or_introl eq_refl) W V) as [Safe A].
  pose proof (ThresholdSource choose voters next peers self durable k next Law
              (or_intror eq_refl) Nw) as B.
  split; [exact Safe|]. split; [intro H; exact (proj1 (B H))|].
  unfold cpp_index. rewrite family_quorum by auto.
  destruct (nonzero next) eqn:Joint.
  - unfold nonzero in Joint. apply negb_true_iff, N.eqb_neq in Joint.
    cbn [negb orb]. rewrite Nat.min_glb_iff, andb_true_iff, A, (proj2 (B Joint)). tauto.
  - cbn [negb orb]. now rewrite andb_true_r.
Qed.

Corollary Committable choose v n p s d k :
  nth_element choose -> word v -> v <> 0%N -> word n -> node s ->
  k <= cpp_index choose p s d v n ->
  Quorum (Sets (ids v) (ids n)) (responders v n p s d k) = true.
Proof.
  intros Law W V Nw Self K.
  apply (proj1 (proj2 (proj2 (QuorumIndexSource choose v n p s d k Law W V Nw Self)))); auto.
Qed.

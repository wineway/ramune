Require Export Channel.
Local Opaque ids Quorum.

(* The unconnected writes form adjacent intervals. Later intervals may
   already have successful completions in the ring. *)
Definition first_slot w := tkt_first (io_id w).
Definition width w := length (io_batch w).
Record block h xs i j w : Prop := {
  block_mode : io_type w = operation_append;
  block_start : first_slot w = S i;
  block_live : i < j;
  block_bound : j <= length xs;
  block_bytes : io_batch w = interval xs i j;
  block_epoch : io_state w = h
}.
Inductive spool h xs : nat -> list write_t -> Prop :=
| spool_end i : i = length xs -> spool h xs i []
| spool_cons i j w rest : block h xs i j w ->
    spool h xs j rest -> spool h xs i (w::rest).

Lemma block_size h xs i j w : block h xs i j w -> i + width w = j.
Proof.
  intros [_ _ L U E _]. unfold width;rewrite E,interval_size by lia;lia.
Qed.
Lemma block_extend h xs ys i j w :
  prefix_of xs ys -> block h xs i j w -> block h ys i j w.
Proof.
  intros P [A B C D E F]. constructor;try assumption.
  - pose proof (proj1 P);lia.
  - unfold interval. now rewrite (prefix_part _ _ _ P D).
Qed.
Lemma spool_add h xs ys i waits w :
  prefix_of xs ys -> spool h xs i waits ->
  block h ys (length xs) (length ys) w -> spool h ys i (waits ++ [w]).
Proof.
  intros P Queue Write. induction Queue as [i E|i j a rest Head Tail IH].
  - subst i. apply (spool_cons _ _ _ _ _ _ Write);now constructor.
  - exact (spool_cons _ _ _ _ _ _ (block_extend _ _ _ _ _ _ P Head) IH).
Qed.
Lemma spool_front h xs i waits w : spool h xs i waits -> In w waits -> i < first_slot w.
Proof.
  intro S. induction S as [i E|i j a tail H T IH];[contradiction|].
  intros [<-|Later].
  - rewrite (block_start _ _ _ _ _ H);lia.
  - pose proof (block_live _ _ _ _ _ H). specialize (IH Later);lia.
Qed.
Lemma spool_empty h xs i waits : spool h xs i waits -> i = length xs -> waits = [].
Proof.
  intros S E. destruct S as [j _|j k a rest [_ _ L U _ _] _];[reflexivity|lia].
Qed.
Lemma first_in_queue h xs i w rest a : spool h xs i (w::rest) ->
  In a (w::rest) -> first_slot a = S i -> a = w.
Proof.
  intros S [E|Tail] F;[auto|]. inversion S as [|? j ? ? B T];subst.
  pose proof (spool_front _ _ _ _ _ T Tail). pose proof (block_live _ _ _ _ _ B). lia.
Qed.

Definition through c i := i - 1 + slot_length (metadata c i).
Definition reservation c v i :=
  exists w, In w (waiting v) /\ io_id w = active_id c i /\ width w = slot_length (metadata c i).
Record tickets c v r : Prop := {
  ticket_positive : forall i, c_durable c < i <= c_last c ->
    slot_complete (metadata c i) = true -> 0 < slot_length (metadata c i);
  ticket_head : forall i, live_slot c i ->
    through c i <= c_last c /\ In (active_id c i) (ids_sent v) /\
    (slot_complete (metadata c i) = true <-> In (active_id c i) (callbacks v));
  ticket_waiting : forall i, live_slot c i -> r < through c i -> reservation c v i
}.
Lemma idle_tickets c v r :
  c_durable c = c_last c -> tickets c v r.
Proof. intros Full. constructor;unfold live_slot;intros;lia. Qed.
Lemma no_heads c v r :
  (forall i, c_durable c < i <= c_last c ->
    slot_length (metadata c i) = 0 /\ slot_complete (metadata c i) = false) ->
  tickets c v r.
Proof.
  intros H. constructor.
  - intros i I Complete. rewrite (proj2 (H _ I)) in Complete;discriminate.
  - intros i [I L]. specialize (H _ I);lia.
  - intros i [I L]. specialize (H _ I);lia.
Qed.
Lemma ticket_safety c v r :
  retained c -> src_core_start c <= c_durable c <= c_last c ->
  tickets c v r -> completion_bounds c.
Proof.
  intros R B [Pos T W]. constructor;[exact R|exact B| |].
  - intros i I C. specialize (Pos i I C).
    exact (conj Pos (proj1 (T i (conj I Pos)))).
  - intros i A. exact (proj1 (T i A)).
Qed.

Definition slot_tied c d i :=
  slot_serial (metadata d i) = slot_serial (metadata c i) /\
  slot_length (metadata d i) = slot_length (metadata c i) /\
  slot_complete (metadata d i) = slot_complete (metadata c i).
Lemma tied_id c d i :
  c_opt d = c_opt c -> slot_tied c d i ->
  active_id d i = active_id c i /\ through d i = through c i.
Proof. unfold slot_tied,active_id,through. intros O [S [L _]]. now rewrite O,S,L. Qed.
Lemma same_tickets c d v u r :
  c_opt d = c_opt c -> c_last d = c_last c -> c_durable d = c_durable c ->
  (forall i, c_durable c < i <= c_last c -> slot_tied c d i) ->
  waiting u = waiting v -> submissions u = submissions v -> callbacks u = callbacks v ->
  tickets c v r -> tickets d u r.
Proof.
  intros O L K M Q I C [Pos T W]. constructor.
  - intros i D. rewrite K,L in D. destruct (M _ D) as [_ [B E]]. rewrite B,E. apply Pos;auto.
  - intros i [D A]. rewrite K,L in D. pose proof (M _ D) as Same.
    destruct (tied_id _ _ _ O Same) as [Id Size]. destruct Same as [_ [B E]].
    unfold ids_sent. rewrite Id,Size,L,I,E,C. rewrite B in A. apply T;now split.
  - intros i [D A] Bound. rewrite K,L in D. pose proof (M _ D) as Same.
    destruct (tied_id _ _ _ O Same) as [Id Size]. destruct Same as [_ [B E]].
    rewrite Size in Bound. unfold reservation. rewrite Id,Q,B. rewrite B in A. exact (W _ (conj D A) Bound).
Qed.

Lemma tickets_exposed c v h xs i w rest :
  waiting v = w::rest -> spool h xs i (waiting v) ->
  tickets c v i -> tickets c (expose v w rest) (i + width w).
Proof.
  intros Q Chain [Pos T W]. constructor;[exact Pos|exact T|].
  intros j Active End. destruct (W j Active ltac:(lia)) as [a [A [Tag Length]]].
  rewrite Q in A,Chain. destruct A as [<-|A].
  - inversion Chain as [|? k ? ? B _];subst.
    pose proof (block_start _ _ _ _ _ B) as First.
    unfold first_slot in First. rewrite Tag in First. change (j = S i) in First.
    unfold through in End. lia.
  - exists a. split;[exact A|auto].
Qed.

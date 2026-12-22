(* Value and library semantics of the supported LP64 fragment.  Index values
   are mathematical naturals.  A separate proof checks the range of every
   potentially narrowing conversion, subscript, shift and iterator. *)
From Coq Require Export Arith NArith Bool Lia List Sorting.Permutation.
Export ListNotations.

Definition word (m : N) := (m < 2 ^ 64)%N.
Definition int_limit := 2 ^ 31.
Global Opaque int_limit.
Definition node (i : nat) := 1 <= i <= 64.
Definition selected (m : N) (i : nat) := N.testbit m (N.of_nat (i - 1)).
Definition ids (m : N) := filter (selected m) (seq 1 64).
Definition popcount (m : N) := length (ids m).
Definition nonzero (m : N) := negb (N.eqb m 0).

Fixpoint trailing (p : positive) : nat :=
  match p with xO q => S (trailing q) | _ => 0 end.
Definition countr_zero (m : N) :=
  match m with N0 => 64 | Npos p => trailing p end.

(* A loop trace includes every invocation of the closure, in order.
   Running out of fuel at a live guard is failure, never a truncated trace. *)
Fixpoint iterate (guard : N -> bool) (visit : N -> nat) (advance : N -> N)
                 (fuel : nat) (m : N) : option (list nat) :=
  if guard m then
    match fuel with
    | 0 => None
    | S n => option_map (cons (visit m)) (iterate guard visit advance n (advance m))
    end
  else Some [].

Fixpoint iterate_safe (guard : N -> bool) (advance : N -> N)
                      (test step : N -> Prop) (fuel : nat) (m : N) : Prop :=
  test m /\
  if guard m then
    match fuel with
    | 0 => False
    | S n => step m /\ iterate_safe guard advance test step n (advance m)
    end
  else True.

(* Each store at count++ initializes the next element of the stack array.
   initialized records exactly the readable prefix. *)
Record buffer := { initialized : list nat; capacity : nat }.
Definition fill (size : nat) (f : nat -> nat) (visits : list nat) : buffer :=
  {| initialized := map f visits; capacity := size |}.
Definition read (b : buffer) (i : nat) := nth i (initialized b) 0.
Definition count (b : buffer) := length (initialized b).
Definition minmax (a b : nat) := (Nat.min a b, Nat.max a b).
Definition clamp (x lo hi : nat) := Nat.max lo (Nat.min hi x).

(* A contract on the returned element only. No particular sort, pivot
   selection or order among equal elements is assumed. *)
Definition partitioned (xs : list nat) (rank result : nat) :=
  exists before after,
    Permutation xs (before ++ result :: after) /\
    length before = rank /\
    Forall (fun a => a <= result) before /\
    Forall (fun a => result <= a) after.
Definition selection := list nat -> nat -> nat.
Definition nth_element (choose : selection) :=
  forall xs rank, rank < length xs -> partitioned xs rank (choose xs rank).

(* Finite TLA+ sets have duplicate-free carrier lists. Families occur only
   under universal quantification, so duplicate electorates are harmless. *)
Definition contains (xs : list nat) (i : nat) :=
  existsb (Nat.eqb i) xs.
Definition intersection (xs ys : list nat) := filter (contains ys) xs.
Definition empty (xs : list nat) := Nat.eqb (length xs) 0.

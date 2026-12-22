Require Export Machine.
Require Import Cpp.
Set Primitive Projections.

(* Concrete fixed-length vector storage. The functions are total for logic,
   and callers separately establish bounds before every access. *)
Record storage (A : Type) := array_of { extent : nat; cell : nat -> A }.
Arguments array_of {A} _ _.
Arguments extent {A} _.
Arguments cell {A} _ _.

Definition alloc {A} n (x : A) := array_of n (fun _ => x).
Definition put {A} (v : storage A) (i : nat) (x : A) :=
  array_of (extent v) (fun j => if j =? i then x else cell v j).
Definition borrow {A} (v : storage A) i n := map (cell v) (seq i n).

Lemma extent_put {A} (v : storage A) i x : extent (put v i x) = extent v.
Proof. reflexivity. Qed.

Lemma get_put {A} (v : storage A) i x : cell (put v i x) i = x.
Proof. unfold put. cbn. now rewrite Nat.eqb_refl. Qed.

Lemma get_other {A} (v : storage A) i j x : j <> i -> cell (put v i x) j = cell v j.
Proof. intro H. unfold put. cbn. now rewrite (proj2 (Nat.eqb_neq j i) H). Qed.

Lemma borrow_size {A} (v : storage A) i n : length (borrow v i n) = n.
Proof. unfold borrow. now rewrite length_map, length_seq. Qed.

Lemma borrow_at {A} (v : storage A) i n j : j < n ->
  nth_error (borrow v i n) j = Some (cell v (i + j)).
Proof.
  intro H. unfold borrow. rewrite nth_error_map.
  rewrite (nth_error_nth' (n:=j) (seq i n) 0 ltac:(now rewrite length_seq)).
  rewrite seq_nth by auto. reflexivity.
Qed.

Definition log_limit := Nat.pred (2 ^ 63).
Definition max_capacity := Nat.pred (2 ^ 32).
Definition max_serial := Nat.pred (2 ^ 64).
Global Opaque log_limit max_capacity max_serial.

Definition truth (i : nat) := negb (Nat.eqb i 0).
Definition present {A} (v : option A) := match v with Some _ => true | None => false end.
Definition or_default {A} (v : option A) (initial : A) :=
  match v with Some x => x | None => initial end.
Definition take_ids m := or_default (Cpp.cpp_each 64 m) [].

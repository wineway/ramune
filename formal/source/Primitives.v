Require Export Comparisons.
Require Import Cpp.

Definition peer_matches w i := peer_match (cell (rep_peers w) i).

Definition quorum_ok cfg :=
  word (cfg_voters cfg) /\ cfg_voters cfg <> 0%N /\ word (cfg_next cfg).

(* Fold safety follows the exact same sequence of intermediate states as
   the value computation. *)
Fixpoint fold_safe {A B} (step : A -> B -> A) (valid : A -> B -> Prop)
                   (xs : list B) (s : A) : Prop :=
  match xs with
  | [] => True
  | x::tail => valid s x /\ fold_safe step valid tail (step s x)
  end.
(* The fuel is a termination bound. Exhaustion is always a proof failure
   unless the loop has already stopped or returned. *)
Inductive flow (S A : Type) := again (s : S) | leave (s : S) | answer (a : A).
Arguments again {S A} _.
Arguments leave {S A} _.
Arguments answer {S A} _.

Fixpoint cycle {S A} (fuel : nat) (body : S -> flow S A) (s : S) : S + A :=
  match fuel with
  | O => inl s
  | Datatypes.S f =>
    match body s with
    | again next => cycle f body next
    | leave final => inl final
    | answer a => inr a
    end
  end.
Fixpoint cycle_safe {S A} (fuel : nat) (body : S -> flow S A)
                    (valid : S -> Prop) (s : S) : Prop :=
  match fuel with
  | O => False
  | Datatypes.S f =>
    valid s /\ match body s with again next => cycle_safe f body valid next | _ => True end
  end.
Fixpoint scan {A B} (step : A -> B -> option A) (xs : list B) (s : A) : bool :=
  match xs with
  | [] => true
  | x :: rest => match step s x with
                 | None => false
                 | Some s' => scan step rest s'
                 end
  end.
Fixpoint scan_safe {A B} (step : A -> B -> option A) (valid : A -> B -> Prop)
                   (xs : list B) (s : A) : Prop :=
  match xs with
  | [] => True
  | x :: rest => valid s x /\ match step s x with
                 | None => True
                 | Some s' => scan_safe step valid rest s'
                 end
  end.

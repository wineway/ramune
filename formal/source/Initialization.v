Require Export Source.

(* Local scalar placeholders are unobservable. This checks the projection
   of every uninitialized declaration and the reference it may bind to. *)
Theorem LocalInitialization : definite_assignment local_accesses.
Proof.
  apply AssignmentSound.
  reflexivity.
Qed.

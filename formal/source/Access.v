From Coq Require Import List Bool.
Import ListNotations.

(* A projection of one scalar's accesses. Branches allow either outcome
   and loops allow arbitrarily many iterations. An output reference is
   observed at every return, including returns within the loop body. *)
Inductive access_op := fresh_local | assign_local | read_local.
Inductive accesses :=
| a_skip
| a_one (op : access_op)
| a_seq (first second : accesses)
| a_choice (yes no : accesses)
| a_loop (body : accesses).

Inductive access_path : accesses -> list access_op -> Prop :=
| path_skip : access_path a_skip []
| path_one op : access_path (a_one op) [op]
| path_seq a b xs ys :
    access_path a xs -> access_path b ys -> access_path (a_seq a b) (xs ++ ys)
| path_left a b xs : access_path a xs -> access_path (a_choice a b) xs
| path_right a b xs : access_path b xs -> access_path (a_choice a b) xs
| path_zero a : access_path (a_loop a) []
| path_more a xs ys :
    access_path a xs -> access_path (a_loop a) ys -> access_path (a_loop a) (xs ++ ys).

Definition access_step op (ready : bool) :=
  match op with
  | fresh_local => Some false
  | assign_local => Some true
  | read_local => if ready then Some true else None
  end.

Fixpoint access_run xs ready : option bool :=
  match xs with
  | [] => Some ready
  | x :: more => match access_step x ready with
                 | Some r => access_run more r | None => None end
  end.

(* Some false means the variable may be uninitialized. None signals a
   possible invalid read. A loop invariant must hold on its back edge. *)
Fixpoint analyze_access p (known : bool) : option bool :=
  match p with
  | a_skip => Some known
  | a_one op => access_step op known
  | a_seq a b => match analyze_access a known with
                 | Some middle => analyze_access b middle | None => None end
  | a_choice a b =>
    match analyze_access a known, analyze_access b known with
    | Some x, Some y => Some (x && y)
    | _, _ => None
    end
  | a_loop a =>
    match analyze_access a known with
    | Some r => if implb known r then Some known else None
    | None => None
    end
  end.

Lemma access_join xs ys b :
  access_run (xs ++ ys) b =
  match access_run xs b with Some r => access_run ys r | None => None end.
Proof.
  revert b. induction xs as [|x xs IH];intro b; simpl;auto.
  destruct (access_step x b);auto.
Qed.

Definition guarantees (lower actual : bool) := lower = true -> actual = true.

Lemma access_sound p xs (Path : access_path p xs) :
  forall lower result b, analyze_access p lower = Some result -> guarantees lower b ->
  exists r, access_run xs b = Some r /\ guarantees result r.
Proof.
  induction Path;intros k u b0 Ok Ready; simpl in Ok.
  - inversion Ok;subst. now exists b0.
  - destruct op,k,b0;simpl in *;try discriminate;
    unfold guarantees in *;intuition discriminate || eauto.
  - destruct (analyze_access a k) as [m|] eqn:A;try discriminate.
    destruct (IHPath1 _ _ _ A Ready) as [r [R G]].
    rewrite access_join,R. exact (IHPath2 _ _ _ Ok G).
  - destruct (analyze_access a k) as [x|] eqn:A;try discriminate.
    destruct (analyze_access b k) as [y|];try discriminate.
    inversion Ok;subst. destruct (IHPath _ _ _ A Ready) as [r [R G]].
    exists r. split;auto. intro E. apply G. now apply andb_true_iff in E as [E _].
  - destruct (analyze_access a k) as [x|];try discriminate.
    destruct (analyze_access b k) as [y|] eqn:B;try discriminate.
    inversion Ok;subst. destruct (IHPath _ _ _ B Ready) as [r [R G]].
    exists r. split;auto. intro E. apply G. now apply andb_true_iff in E as [_ E].
  - destruct (analyze_access a k) as [x|];try discriminate.
    destruct (implb k x);inversion Ok;subst. now exists b0.
  - pose proof Ok as Loop.
    destruct (analyze_access a k) as [x|] eqn:A in Ok;try discriminate.
    destruct (implb k x) eqn:Impl in Ok;try discriminate.
    destruct (IHPath1 _ _ _ A Ready) as [r [R G]].
    rewrite access_join,R. apply (IHPath2 k u r Loop).
    intro K. apply G. now rewrite K in Impl.
Qed.

Definition all_assigned ps :=
  forallb (fun p => match analyze_access p false with Some _ => true | None => false end) ps.

Definition definite_assignment ps :=
  forall p, In p ps -> forall prefix rest, access_path p (prefix ++ rest) ->
  exists r, access_run prefix false = Some r.

Theorem AssignmentSound ps : all_assigned ps = true -> definite_assignment ps.
Proof.
  unfold all_assigned. rewrite forallb_forall. intros H p I prefix rest Path.
  specialize (H p I). destruct (analyze_access p false) as [r|] eqn:R;try discriminate.
  destruct (access_sound _ _ Path _ _ false R (fun f => f)) as [b [B _]].
  rewrite access_join in B. destruct (access_run prefix false);eauto;discriminate.
Qed.

Require Import Machine.
From Coq Require Import Sorting.Sorted Sorting.Mergesort.

(* The selection contract is satisfiable, and the controls can reduce it
   on concrete inputs. The main proof quantifies over all implementations. *)
Definition reference : selection := fun xs i => nth i (NatSort.sort xs) 0.

Lemma sorted_parts before x after :
  StronglySorted (fun a b => (a <=? b) = true) (before ++ x :: after) ->
  Forall (fun a => a <= x) before /\ Forall (fun a => x <= a) after.
Proof.
  induction before as [|a l IH]; intro H; apply StronglySorted_inv in H as [Tail All].
  - split; [constructor|]. eapply Forall_impl; [|exact All].
    intros y. apply Nat.leb_le.
  - destruct (IH Tail) as [L R]. split; [|auto]. constructor; [|exact L].
    apply Nat.leb_le. rewrite Forall_forall in All. apply All. apply in_or_app.
    right. now left.
Qed.

Theorem SelectionRealizable : nth_element reference.
Proof.
  intros xs r H. pose proof (NatSort.Permuted_sort xs) as P.
  rewrite (Permutation_length P) in H.
  destruct (nth_split _ 0 H) as [before [after [E L]]].
  pose proof (NatSort.StronglySorted_sort xs) as SortedList.
  specialize (SortedList ltac:(intros a b c;
    change ((a <=? b) = true -> (b <=? c) = true -> (a <=? c) = true);
    rewrite !Nat.leb_le; lia)).
  exists before, after. unfold reference. split; [rewrite <- E; exact P|].
  split; [auto|]. rewrite E in SortedList. apply sorted_parts. exact SortedList.
Qed.

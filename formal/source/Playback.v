Require Export Notices.
Local Opaque ids Quorum.

(* A label records the replica and concrete output. The notification tape
   additionally contains direct decisions, logical logs and certificates.
   Remove just the announcements to recover all labels, in order. *)
Inductive aligned (s : world) : list (nat * notice) -> list notification -> Prop :=
| align_nil : aligned s [] []
| align_announce labels events d :
    aligned s labels events -> aligned s labels (events ++ [announce d])
| align_observe labels events n xs event d :
    aligned s labels events -> describes_notice s n xs event ->
    aligned s (labels ++ [(n,event)]) (events ++ [observe_at n xs (level event) d]).

Definition playback_of s labels events :=
  aligned s labels events /\ accounted s events.

Lemma later_alignment s z labels events :
  coherent s -> future s z -> aligned s labels events -> aligned z labels events.
Proof.
  intros C F A. induction A.
  - constructor.
  - now apply align_announce.
  - apply align_observe;[exact IHA|exact (notice_later _ _ _ _ _ C F H)].
Qed.

Lemma alignment_length s labels events :
  aligned s labels events -> length labels <= length events.
Proof. intro A;induction A;rewrite ?length_app;cbn [length];lia. Qed.

Lemma aligned_index s labels events i n event :
  aligned s labels events -> nth_error labels i = Some (n,event) ->
  exists j xs d, i <= j /\ nth_error events j = Some (observe_at n xs (level event) d) /\
    describes_notice s n xs event.
Proof.
  intro A.
  induction A as [|labels events d Old IH|labels events p xs e d Old IH Seen].
  - destruct i;discriminate.
  - intros At. destruct (IH At) as [j [ys [f [J [E V]]]]]. exists j,ys,f.
    split;[exact J|]. rewrite nth_error_app1;[auto|apply nth_error_Some;congruence].
  - intros At. pose proof (alignment_length _ _ _ Old) as Size.
    destruct (lt_dec i (length labels)) as [Earlier|Last].
    + rewrite nth_error_app1 in At by exact Earlier.
      destruct (IH At) as [j [ys [f [J [E V]]]]]. exists j,ys,f.
      split;[exact J|]. rewrite nth_error_app1;[auto|apply nth_error_Some;congruence].
    + rewrite nth_error_app2 in At by lia. destruct (i-length labels) eqn:Index.
      * inversion At;subst p e. exists (length events),xs,d. split;[lia|].
        rewrite nth_error_app2,Nat.sub_diag by lia. now split.
      * destruct n0;discriminate.
Qed.

Lemma playback_step s z labels events :
  coherent s -> future s z -> decision_step s z -> playback_of s labels events ->
  exists trace, prefix_of events trace /\ playback_of z labels trace.
Proof.
  intros C F Step [Align Account]. pose proof (archive_ok _ C) as R.
  pose proof (later_alignment _ _ _ _ C F Align) as A.
  destruct Step as [Quiet|[d Changed]].
  - exists events;split;[apply prefix_self|]. split;[exact A|exact (keep_account _ _ _ R (persists _ _ F) Quiet Account)].
  - exists (events ++ [announce d]);split;[apply prefix_app|]. split;[now apply align_announce|].
    exact (record_decision _ _ _ _ R (persists _ _ F) Changed Account).
Qed.

Definition at_site (n : nat) events := map (fun event : notice => (n,event)) events.

Theorem RecordNotices s labels events n xs outputs :
  playback_of s labels events -> node n -> Forall (observed_from s n xs) outputs ->
  exists trace, prefix_of events trace /\ playback_of s (labels ++ at_site n outputs) trace.
Proof.
  intros Start N All.
  revert labels events Start. induction All as [|event outputs [High [Cover Meaning]] Rest IH].
  - intros labels events Start. exists events;split;[apply prefix_self|now rewrite app_nil_r].
  - intros labels events [A Acc].
    destruct (record_delivery _ _ _ _ _ Acc N High Cover) as [d [_ Next]].
    pose proof (align_observe _ _ _ _ _ _ d A Meaning) as Align.
    destruct (IH _ _ (conj Align Next)) as [trace [Later Result]].
    exists trace. split;[exact (prefix_extend _ _ _ (prefix_app _ _) Later)|].
    rewrite <-app_assoc in Result;exact Result.
Qed.

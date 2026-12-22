Require Export Switch.
Local Opaque ids Quorum.

Definition here c := opt_self (c_opt c).
Definition key_here c := campaign_id (term c) (here c).
Definition leader_at c := campaign_id (term c) (c_leader c).
Definition no_tickets c :=
  forall i, c_durable c < i <= c_last c ->
    slot_length (metadata c i) = 0 /\ slot_complete (metadata c i) = false.

(* The new root is predicted from the outstanding exclusive operation.
   Installing a snapshot can temporarily hide a suffix of either image. *)
Definition image_target s c xs b ys :=
  let w := active_write c in
  match io_type w with
  | 0 => b = c_base c /\ ys = xs /\ c_last c = c_durable c
  | 1 | 2 => b = c_base c /\ ys = xs /\ c_state c <> phase_candidate
  | 3 => b = io_checkpoint w /\ ys = xs /\ c_last c = c_durable c
  | 4 => b = io_checkpoint w /\ c_state c = phase_follower /\
      (if io_retain_suffix w then ys = xs else length ys = cut b) /\
      anchored_at s (leader_at c) ys (cut b)
  | _ => False
  end.

Record exclusive_state (s : scene) c xs v w b ys : Prop := {
  exclusive_match : set_io_batch w [] = active_write c;
  exclusive_switch : switching s (c_opt c) v w (c_hard c) b ys;
  exclusive_volume : storage_shape (c_opt c) (c_hard c) b ys;
  exclusive_index : covered s ys (cut b);
  exclusive_prefix : shares_to xs ys (c_durable c);
  exclusive_target : image_target s c xs b ys;
  exclusive_vote : c_state c = phase_candidate -> io_type (active_write c) = operation_hard ->
    switch_vote s (here c) v (c_hard c) ys
}.

Record journal (s : scene) c xs v : Prop := {
  device_image : installed s (c_opt c) (current_image v);
  device_serial : channel_bound (c_opt c) (c_serial c) v;
  device_tickets : tickets c v (durable_size s (here c));
  device_prefix : shares_to xs (local_disk s (here c)) (c_durable c);
  device_epoch : fixed_extends (stable_hard s (here c)) (c_hard c);
  device_buffer : open_gate c \/ draining c -> buffered s (c_opt c) (c_base c) xs v;
  device_stable : open_gate c -> stable_hard s (here c) = c_hard c;
  device_closed : closed_gate c -> no_tickets c /\
    exists w b ys, exclusive_state s c xs v w b ys
}.

Lemma device_limit s c xs v : registry s -> journal s c xs v ->
  c_durable c <= durable_size s (here c).
Proof.
  intros R J. rewrite <-(disk_length s _ R). exact (proj1 (proj2 (device_prefix _ _ _ _ J))).
Qed.
Lemma no_pending c : c_durable c = c_last c -> no_tickets c.
Proof. intros E i I;lia. Qed.
Lemma closed_ordinary s c xs v t :
  journal s c xs v -> classify c t = Ordinary -> ~closed_gate c.
Proof.
  intros J Ordinary Closed. destruct (ordinary_guard _ _ Ordinary) as [[I Size] _].
  pose proof (proj1 (device_closed _ _ _ _ J Closed) _ I);lia.
Qed.
Lemma no_barrier c : open_gate c \/ draining c -> ~closed_gate c.
Proof. unfold open_gate,closed_gate,draining. intros [->| ->];discriminate. Qed.
Lemma no_queue c : closed_gate c -> ~(open_gate c \/ draining c).
Proof. intros C B. exact (no_barrier _ B C). Qed.
Lemma exclusive_tag c t : classify c t = Exclusive ->
  closed_gate c /\ t = io_id (active_write c).
Proof. intro E. exact (proj1 (exclusive_guard _ _) (proj2 (proj1 (current_exclusive _ _) E))). Qed.

Lemma free_journal s c xs v :
  registry s -> installed s (c_opt c) (current_image v) ->
  local_disk s (here c) = xs -> stable_hard s (here c) = c_hard c ->
  recov_base (current_image v) = c_base c ->
  channel_bound (c_opt c) (c_serial c) v -> waiting v = [] ->
  open_gate c -> length xs = c_last c -> c_durable c = c_last c ->
  journal s c xs v.
Proof.
  intros R I Log Hard Base Bound Empty Open Size Full.
  constructor;[exact I|exact Bound|now apply idle_tickets| | | |auto|].
  - rewrite Log. apply equal_share;lia.
  - rewrite Hard;apply fixed_self.
  - intro. exact (buffered_idle _ _ _ _ _ R Log Base Empty).
  - intro H. exfalso. exact (no_barrier _ (or_introl Open) H).
Qed.

Theorem JournalRelation s c xs v :
  registry s -> journal s c xs v -> wal_ok c (mount s (c_opt c) v) xs.
Proof.
  intros R J. pose proof (device_serial _ _ _ _ J) as Bound.
  constructor.
  - exact (unique_ticket _ _ _ Bound).
  - exact (prior_issue _ _ _ Bound).
  - exact (stored_issue _ _ _ Bound).
  - exact (stored_callback _ _ _ Bound).
  - unfold mount;cbn [media];rewrite whole_disk. exact (proj2 (device_prefix _ _ _ _ J)).
  - exact (device_stable _ _ _ _ J).
  - intro Gate. destruct (proj2 (device_closed _ _ _ _ J Gate)) as [w [b [ys E]]].
    exists w. split;[exact (proj1 (exclusive_switch _ _ _ _ _ _ _ E))|exact (exclusive_match _ _ _ _ _ _ _ E)].
  - exact (ticket_head _ _ _ (device_tickets _ _ _ _ J)).
Qed.

Lemma target_earlier h z c xs b ys : growth h z ->
  image_target h c xs b ys -> image_target z c xs b ys.
Proof.
  intro G. unfold image_target.
  destruct (io_type _) as [|[|[|[|[|m]]]]];try tauto.
  intros [B [F [Size Anchor]]]. split;[exact B|]. split;[exact F|].
  split;[exact Size|exact (earlier_anchor _ _ _ _ _ G Anchor)].
Qed.

Lemma earlier_exclusive s z c xs v w b ys :
  registry s -> onward s z -> present_point z (here c) = present_point s (here c) ->
  exclusive_state s c xs v w b ys -> exclusive_state z c xs v w b ys.
Proof.
  intros R P Eq [Id Write Shape Index Prefix Target Vote]. pose proof (extended _ _ P) as G.
  constructor;[exact Id|exact (switch_later _ _ _ _ _ _ _ _ R P Eq Write)|exact Shape|
    exact (old_cover _ _ _ _ R G Index)|exact Prefix|
    exact (target_earlier _ _ _ _ _ _ G Target)|].
  intros Active Hard. exact (vote_later _ _ _ _ _ _ R P Eq (Vote Active Hard)).
Qed.

Theorem JournalFrame s z c xs v :
  registry s -> onward s z -> present_point z (here c) = present_point s (here c) ->
  journal s c xs v -> journal z c xs v.
Proof.
  intros R P Eq [Image Bound Tickets Copy Time Queue Hard Blocked].
  pose proof (extended _ _ P) as G.
  constructor;[exact (previous_install _ _ _ _ R G Eq Image)|exact Bound| | | | | |].
  - unfold durable_size;now rewrite Eq.
  - now rewrite (disk_same _ _ _ R G Eq).
  - unfold stable_hard;now rewrite Eq.
  - intros Ready. exact (buffered_earlier _ _ _ _ _ _ R P Eq (Queue Ready)).
  - intros Open. unfold stable_hard;rewrite Eq;auto.
  - intros Closed. destruct (Blocked Closed) as [No [w [b [ys L]]]]. split;[exact No|].
    exists w,b,ys. exact (earlier_exclusive _ _ _ _ _ _ _ _ R P Eq L).
Qed.

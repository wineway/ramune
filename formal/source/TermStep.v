Require Export Nomination.
Local Opaque ids Quorum.

Definition receiving c := (open_gate c \/ draining c) /\ gate_reply (c_barrier c) = empty_message.
Lemma idle_receiving s pool goals c xs v :
  replica s pool goals c xs v -> open_gate c -> receiving c.
Proof. intros R O. split;[now left|exact (escrow_blank _ _ _ (replica_escrow _ _ _ _ _ _ R) O)]. Qed.
Lemma block_wait c : receiving c -> src_write_barrier_blocked (c_barrier c) = true -> draining c.
Proof. intros [[O|D] _] B;[unfold src_write_barrier_blocked in B;unfold open_gate in O;
  rewrite O in B;discriminate|exact D]. Qed.
Lemma block_open c : src_write_barrier_blocked (c_barrier c) = false -> open_gate c.
Proof. unfold src_write_barrier_blocked,open_gate;now rewrite negb_false_iff,Nat.eqb_eq. Qed.

Lemma idle_frame c d : (open_gate c \/ draining c) -> c_opt d = c_opt c ->
  c_hard d = c_hard c -> projected d = projected c -> c_base d = c_base c ->
  c_last d = c_last c -> c_durable d = c_durable c -> c_log d = c_log c ->
  c_serial c <= c_serial d -> c_barrier d = c_barrier c ->
  c_applied d = c_applied c -> local_frame c d.
Proof.
  intros Mode O H Cfg B L D G S Gate Apply.
  constructor;try assumption;[|rewrite Apply;auto|];intros Closed;exfalso;exact (no_barrier _ Mode Closed).
Qed.
Lemma observe_frame s pool goals c d xs v :
  replica s pool goals c xs v -> (open_gate c \/ draining c) ->
  c_opt d = c_opt c -> c_hard d = c_hard c -> projected d = projected c ->
  c_base d = c_base c -> c_last d = c_last c -> c_durable d = c_durable c ->
  c_log d = c_log c -> c_serial c <= c_serial d -> c_barrier d = c_barrier c ->
  c_applied d = c_applied c -> c_dispatched d = c_dispatched c ->
  c_commit d = c_commit c -> (c_learned d = c_learned c \/ c_learned d = c_commit c) ->
  c_state d = phase_follower -> c_replication d = c_replication c ->
  word (c_votes d) -> inactive d -> replica s pool goals d xs v.
Proof.
  intros R Mode O H Cfg B L D G S Gate Apply Busy Com Learn Role W Mask I.
  pose proof (idle_frame _ _ Mode O H Cfg B L D G S Gate Apply) as F.
  apply (same_replica _ _ _ _ _ _ _ _ _ R F Apply Busy Com Learn).
  apply follower_authority;[now left|rewrite W;exact (phase_window _ _ _ _ _ (replica_office _ _ _ _ _ _ R))|
    exact Mask|exact I].
Qed.
Lemma reset_replica s pool goals c xs v :
  replica s pool goals c xs v -> (open_gate c \/ draining c) ->
  replica s pool goals (reset c phase_follower) xs v.
Proof. intros R O;apply (observe_frame _ _ _ _ _ _ _ R O);try reflexivity;[now right|repeat split]. Qed.

Lemma enter_same c m : same_application c (enter c m).
Proof. unfold enter;destruct (higher c m);repeat split. Qed.

Theorem IncomingTerm s pool goals c xs v m :
  replica s pool goals c xs v -> open_gate c -> envelope m (c_opt c) ->
  replica s pool goals (enter c m) xs v /\ receiving (enter c m).
Proof.
  intros R O Env. pose proof (idle_receiving _ _ _ _ _ _ R O) as Free.
  unfold enter. destruct (higher c m) eqn:High;[|now split].
  unfold higher in High;apply Nat.ltb_lt in High.
  assert (Limit : effective_term c m < log_limit).
  { unfold effective_term,Dispatch_Effective. destruct (Dispatch_Advisory _);
      [exact (local_upper _ _ _ (replica_log _ _ _ _ _ _ R))|exact (proj2 (rpc_term _ _ Env))]. }
  split;[|split;[right;reflexivity|exact (proj2 Free)]].
  apply (start_draining _ _ _ _ _ _ _ R (or_introl O));try reflexivity.
  - now right.
  - split;[exact (Nat.lt_le_incl _ _ High)|].
    intro Eq. change (term c = effective_term c m) in Eq;lia.
  - split;[exact Limit|]. split;[apply Nat.le_0_l|auto].
  - left;exact (proj2 Free).
  - apply follower_authority;[left;reflexivity|exact (phase_window _ _ _ _ _ (replica_office _ _ _ _ _ _ R))|
      reflexivity|repeat split].
Qed.

Lemma defer_reply s pool goals c xs v r :
  replica s pool goals c xs v -> c_state c = phase_follower -> draining c ->
  owed r -> (forall z, coherent z -> future s z -> stable_hard z (here c) = c_hard c ->
    local_disk z (here c) = xs -> certified z r) ->
  replica s pool goals (queue_reply c r) xs v.
Proof.
  intros R F Drain Owed Later. pose proof (replica_office _ _ _ _ _ _ R) as A.
  apply (start_draining _ _ _ _ _ _ _ R (or_intror Drain));try reflexivity.
  - exact Drain.
  - now left.
  - apply fixed_self.
  - exact (site_hard _ _ _ (replica_log _ _ _ _ _ _ R)).
  - right;split;[exact Owed|exact Later].
  - apply follower_authority;[now left|exact (phase_window _ _ _ _ _ A)|exact (phase_mask _ _ _ _ _ A)|].
    exact (phase_idle _ _ _ _ _ A ltac:(rewrite F;discriminate)).
Qed.

Require Export Playback.
Require Import Contracts Threshold.
Local Opaque ids Quorum.

(* Concrete histories contain no election, log-author or commit witnesses.
   A site that has not yet joined can remain unscheduled indefinitely. *)
Record endpoint_state := endpoint_at {
  engine : core_t;
  backend : channel;
  retired : list ticket_t
}.
Record ensemble := replicas_at {
  machines : nat -> endpoint_state;
  network : list message_t
}.

Definition activated o r prior :=
  endpoint_at (src_core_core o r) (opened r) prior.
Definition initial_group (setup : nat -> options_t) :=
  replicas_at (fun n => activated (setup n) empty_recovery []) [].
Record group_options (setup : nat -> options_t) (group_id : nat) g : Prop := {
  shared_voters : quorum_ok (founding g);
  configured : forall n, node n -> options_ok (setup n);
  owns_id : forall n, node n -> opt_self (setup n) = n;
  shares_group : forall n, node n -> opt_group (setup n) = group_id;
  shares_voters : forall n, node n -> opt_initial (setup n) = g
}.

Definition new_site cluster n b pool :=
  replicas_at (update (machines cluster) n b) pool.
Definition issued_tickets v prior := ids_sent v ++ prior.
Definition fresh_generation o prior :=
  forall t, In t prior -> tkt_incarnation t <> opt_incarnation o.

(* Arbitrary old contents of the caller's reusable output object are
   included. In particular, the reset performed by step is not assumed. *)
Inductive occurrence :=
| run_core (n : nat) (choose : selection) (c : core_t) (e : event) (old : effects_t)
    (d : core_t) (q : effects_t) (status : nat)
| reach_device (n : nat) (v u : channel)
| reopen_volume (n : nat) (o : options_t) (r : recovery_t).

Definition output_labels action :=
  match action with
  | run_core n _ _ e _ d q status => at_site n (step_notices e d q status)
  | reach_device _ _ _ => []
  | reopen_volume n _ r => at_site n (recovery_notice (recov_base r))
  end.
Definition labels_of actions := flat_map output_labels actions.
Definition output_messages action :=
  match action with run_core _ _ _ _ _ _ q _ => out_sends q | _ => [] end.

(* Storage arrival is distinct from notification. A crash may occur with
   undelivered notifications and pending writes. The initial segment of
   completed writes must be exposed before invoking or reopening a core.
   A reboot drops its queues after fencing the previous owner and DMA. *)
Inductive takes (g : ensemble) : occurrence -> ensemble -> Prop :=
| invoke_core n c v prior choose e old d q status :
    node n -> machines g n = endpoint_at c v prior ->
    nth_element choose -> no_wrap choose c e old ->
    supplied c (network g) e -> settled v -> callback_allowed c v e ->
    step choose c e old = (d,q,status) ->
    takes g (run_core n choose c e old d q status)
      (new_site g n (endpoint_at d (delivered_io c v e q) prior) (stream (network g) q))
| arrive_at n c v prior u :
    node n -> machines g n = endpoint_at c v prior -> storage_event v u ->
    takes g (reach_device n v u) (new_site g n (endpoint_at c u prior) (network g))
| fenced_restart n c v prior o :
    node n -> machines g n = endpoint_at c v prior -> settled v ->
    options_ok o -> same_volume (c_opt c) o -> fresh_generation o (issued_tickets v prior) ->
    takes g (reopen_volume n o (current_image v))
      (new_site g n (activated o (current_image v) (issued_tickets v prior)) (network g)).

Inductive execution (setup : nat -> options_t) : list occurrence -> ensemble -> Prop :=
| begin_group : execution setup [] (initial_group setup)
| extend_group actions g event z :
    execution setup actions g -> takes g event z -> execution setup (actions ++ [event]) z.

Definition call_verified action :=
  match action with
  | run_core n choose c e old d q status =>
      here c = n /\ defined_step choose c e old /\ step choose c e old = (d,q,status) /\
      local_transition choose c e d q status /\ (stopped d = true -> q = empty_effects) /\
      c_opt d = c_opt c /\ cursors d /\ exists xs, displays d xs /\ application_step c d (completed_at e status) q xs
  | reach_device _ v u => storage_event v u
  | reopen_volume _ o r => defined_boot o r /\ c_applied (src_core_core o r) = cut (recov_base r)
  end.
Lemma next_labels actions action :
  labels_of (actions ++ [action]) = labels_of actions ++ output_labels action.
Proof. unfold labels_of. rewrite flat_map_app;cbn [flat_map];now rewrite app_nil_r. Qed.

(* A message may be lost, replayed, or delivered in any order. Its
   authentication witness is an actual earlier effect in this execution. *)
Theorem NetworkOrigin setup actions g m :
  execution setup actions g -> In m (network g) <->
    exists action, In action actions /\ In m (output_messages action).
Proof.
  intro Run. induction Run as [|actions g action z Earlier IH Step].
  - split;[contradiction|intros [a [A _]];contradiction].
  - assert (Pool : network z = output_messages action ++ network g) by (destruct Step;reflexivity).
    rewrite Pool,in_app_iff,IH. split.
    + intros [Here|[a [A M]]].
      * exists action;split;[apply in_or_app;right;now left|exact Here].
      * exists a;split;[apply in_or_app;now left|exact M].
    + intros [a [A M]]. apply in_app_iff in A as [Old|[<-|Bad]];[right;now exists a|now left|contradiction].
Qed.

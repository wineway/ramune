Require Export Execution.
Require Import Library.

(* A finite script is an executable way to build an ordinary execution.
   Message offsets refer to the actual send history, newest batch first.
   Device arrivals and callbacks are two different instructions. *)
Inductive instruction :=
| call (n : nat) (e : event)
| deliver (i : nat)
| persist (n : nat)
| complete (n : nat)
| restart (n : nat) (opts : options_t).

Definition at_core g n e :=
  let b := machines g n in let c := engine b in let v := backend b in
  let '(d,q,s) := step reference c e empty_effects in
  (run_core n reference c e empty_effects d q s,
   new_site g n (endpoint_at d (delivered_io c v e q) (retired b)) (stream (network g) q)).
Definition deliver_to g i := nth i (network g) empty_message.
Definition callback g n :=
  OnPersisted (mk_persisted (hd empty_ticket (reached (backend (machines g n)))) true).
Definition act g cmd :=
  match cmd with
  | call n e => at_core g n e
  | deliver i => let m := deliver_to g i in at_core g (msg_to m) (OnMessage m)
  | complete n => at_core g n (callback g n)
  | persist n =>
      let b := machines g n in let v := backend b in
      let u := expose v (hd empty_write (waiting v)) (tl (waiting v)) in
      (reach_device n v u,new_site g n (endpoint_at (engine b) u (retired b)) (network g))
  | restart n o =>
      let b := machines g n in let v := backend b in let r := current_image v in
      (reopen_volume n o r,new_site g n (activated o r (issued_tickets v (retired b))) (network g))
  end.

Definition ready_call g n e :=
  let b := machines g n in let c := engine b in let v := backend b in
  node n /\ settled v /\ no_wrap reference c e empty_effects /\ callback_allowed c v e.
Definition enabled g cmd :=
  match cmd with
  | call n e => ready_call g n e /\ HandlerProof.supplied (engine (machines g n)) (network g) e
  | deliver i =>
      let m := deliver_to g i in
      i < length (network g) /\ ready_call g (msg_to m) (OnMessage m)
  | complete n => ready_call g n (callback g n)
  | persist n => node n /\ waiting (backend (machines g n)) <> []
  | restart n o =>
      let b := machines g n in let v := backend b in
      node n /\ settled v /\ options_ok o /\ same_volume (c_opt (engine b)) o /\
        fresh_generation o (issued_tickets v (retired b))
  end.

Lemma call_valid g n e :
  ready_call g n e -> HandlerProof.supplied (engine (machines g n)) (network g) e ->
  takes g (fst (at_core g n e)) (snd (at_core g n e)).
Proof.
  unfold ready_call,at_core. destruct (machines g n) as [c v prior] eqn:Site;cbn [backend engine retired].
  destruct (step reference c e empty_effects) as [[d q] s] eqn:Invoke;cbn [fst snd].
  intros [N [Ready [Counter Allowed]]] Input.
  eapply invoke_core;[exact N|exact Site|exact SelectionRealizable|exact Counter|exact Input|exact Ready|exact Allowed|exact Invoke].
Qed.
Lemma valid g cmd : enabled g cmd -> takes g (fst (act g cmd)) (snd (act g cmd)).
Proof.
  destruct cmd as [n e|i|n|n|n o].
  - intros [H I]. exact (call_valid _ _ _ H I).
  - intros [Range Ready]. apply call_valid;[exact Ready|].
    intro. unfold deliver_to. apply nth_In;exact Range.
  - cbn [act enabled]. destruct (machines g n) as [c v prior] eqn:Site.
    intros [N Waiting]. apply (arrive_at _ _ _ _ _ _ N Site).
    cbn [backend] in *. destruct (waiting v) as [|w tail] eqn:E;[contradiction|].
    exact (store_next _ _ _ E).
  - intro H. apply call_valid;[exact H|exact I].
  - cbn [act enabled]. destruct (machines g n) as [c v prior] eqn:Site.
    intros [N [Ready [Options [Volume Fresh]]]].
    exact (fenced_restart _ _ _ _ _ _ N Site Ready Options Volume Fresh).
Qed.

Fixpoint run g script :=
  match script with
  | [] => ([],g)
  | cmd::more => let '(a,z) := act g cmd in let '(as_,final) := run z more in (a::as_,final)
  end.
Fixpoint executable g script :=
  match script with
  | [] => True
  | cmd::more => enabled g cmd /\ executable (snd (act g cmd)) more
  end.

Theorem ExecuteScript setup actions g script :
  execution setup actions g -> executable g script ->
  execution setup (actions ++ fst (run g script)) (snd (run g script)).
Proof.
  revert actions g. induction script as [|cmd more IH];intros actions g Prefix.
  - intro;rewrite app_nil_r;exact Prefix.
  - intros [H Rest]. pose proof (valid _ _ H) as Step.
    cbn [run]. destruct (act g cmd) as [a z] eqn:E.
    specialize (IH _ _ (extend_group _ _ _ _ _ Prefix Step) Rest).
    cbn [fst snd] in IH. destruct (run z more) as [as_ final]. rewrite <- app_assoc in IH. exact IH.
Qed.
Corollary Realizable setup script :
  executable (initial_group setup) script ->
  execution setup (fst (run (initial_group setup) script)) (snd (run (initial_group setup) script)).
Proof.
  intro Enabled. exact (ExecuteScript setup [] _ script (begin_group setup) Enabled).
Qed.

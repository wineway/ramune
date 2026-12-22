Require Export MediumImage.
Local Opaque ids Quorum.

(* Contract of a single writer's WAL. These transitions consume only the
   values handed to the driver. No message, author, leader identity or
   election history enters the construction of a recovery image. *)
Record channel := device {
  current_image : recovery_t;
  waiting : list write_t;
  submissions : list write_t;
  reached : list ticket_t;
  callbacks : list ticket_t
}.
Definition opened r := device r [] [] [] [].
Definition ids_sent v := map io_id (submissions v).
Definition next_disk r w :=
  let b := recov_base r in
  let xs := recov_suffix r in
  let f := io_state w in
  match io_type w with
  | 0 => mk_recovery f b xs
  | 1 | 2 => mk_recovery f b
       (firstn (tkt_first (io_id w) - 1 - cut b) xs ++ io_batch w)
  | _ => mk_recovery f (io_checkpoint w)
       (if io_retain_suffix w
        then skipn (cut (io_checkpoint w) - cut b) xs
        else [])
  end.
Definition enqueue v w :=
  device (current_image v) (waiting v ++ [w]) (w::submissions v) (reached v) (callbacks v).
Definition emit_io v o :=
  if truth (tkt_serial (io_id (out_io o))) then enqueue v (out_io o) else v.
Definition detached v w :=
  device (current_image v) (waiting v) (submissions v) (io_id w::reached v) (callbacks v).
Definition expose v w rest :=
  device (next_disk (current_image v) w) rest (submissions v)
    (io_id w::reached v) (callbacks v).
Definition notify v t :=
  device (current_image v) (waiting v) (submissions v) (reached v) (t::callbacks v).

(* If several descriptors become consecutive at once, connect the whole
   run before observing the WAL or reporting another success. *)
Definition settled v :=
  forall w tail, waiting v = w::tail -> ~ In (io_id w) (reached v).
Inductive storage_event : channel -> channel -> Prop :=
| store_later v w head rest : waiting v = head::rest -> In w rest ->
    storage_event v (detached v w)
| store_next v w rest : waiting v = w::rest -> storage_event v (expose v w rest).
Definition callback_allowed c v e :=
  match e with
  | OnPersisted done =>
    if done_success done then
      match classify c (done_id done) with
      | Stale => True
      | _ => In (done_id done) (reached v)
      end
    else True
  | _ => True
  end.
Definition receive_completion c v e :=
  match e with
  | OnPersisted done =>
    if done_success done then
      match classify c (done_id done) with
      | Stale => v
      | _ => notify v (done_id done)
      end
    else v
  | _ => v
  end.

Definition mount (s : scene) o v :=
  queue (as_disk (stable_hard s (opt_self o)) (recov_base (current_image v))
         (local_disk s (opt_self o))) (submissions v) (reached v) (callbacks v).

Record channel_bound o serial v : Prop := {
  unique_ticket : NoDup (ids_sent v);
  prior_issue : forall t, In t (ids_sent v) ->
    tkt_incarnation t = opt_incarnation o /\ 0 < tkt_serial t <= serial;
  pending_issue : incl (waiting v) (submissions v);
  stored_issue : incl (reached v) (ids_sent v);
  stored_callback : incl (callbacks v) (reached v)
}.
Lemma channel_clean o r : channel_bound o 0 (opened r).
Proof. constructor;[constructor| | | |];intros x I;contradiction. Qed.
Lemma channel_left o i j v : channel_bound o i v -> i <= j -> channel_bound o j v.
Proof.
  intros [U I W S C] L. constructor;try assumption.
  intros t H. destruct (I _ H) as [A B]. split;[exact A|lia].
Qed.
Lemma unused_tag o i v t :
  channel_bound o i v -> tkt_serial t > i -> ~ In t (ids_sent v).
Proof. intros V T I. pose proof (prior_issue _ _ _ V _ I);lia. Qed.

Theorem ChannelSubmission o i v w :
  channel_bound o i v -> tkt_incarnation (io_id w) = opt_incarnation o ->
  tkt_serial (io_id w) = S i ->
  channel_bound o (S i) (enqueue v w) /\
  ~In (io_id w) (ids_sent v) /\ ~In (io_id w) (reached v) /\ ~In (io_id w) (callbacks v).
Proof.
  intros V O Tag. pose proof (unused_tag _ _ _ (io_id w) V ltac:(lia)) as Fresh.
  assert (Unseen : ~ In (io_id w) (reached v)) by (intro H;apply Fresh;exact (stored_issue _ _ _ V _ H)).
  split.
  - constructor.
    + constructor;[exact Fresh|exact (unique_ticket _ _ _ V)].
    + intros t [<-|D];[split;[exact O|lia]|].
      destruct (prior_issue _ _ _ V _ D) as [Gen B]. split;[auto|lia].
    + intros a A. apply in_app_iff in A. destruct A as [A|[<-|A]];
        [right;exact (pending_issue _ _ _ V _ A)|now left|contradiction].
    + intros a A. right;exact (stored_issue _ _ _ V _ A).
    + exact (stored_callback _ _ _ V).
  - split;[exact Fresh|]. split;[exact Unseen|].
    intro H. exact (Unseen (stored_callback _ _ _ V _ H)).
Qed.

Lemma channel_notification o i v t :
  channel_bound o i v -> In t (reached v) -> channel_bound o i (notify v t).
Proof.
  intros [U I W S C] T. constructor;try assumption. intros k [<-|H];auto.
Qed.
Lemma reached_submission o i v w :
  channel_bound o i v -> In w (waiting v) -> In (io_id w) (ids_sent v).
Proof.
  intros V W. apply in_map. exact (pending_issue _ _ _ V _ W).
Qed.

Theorem ChannelArrival o i v u :
  channel_bound o i v -> storage_event v u -> channel_bound o i u.
Proof.
  intros V E. destruct E.
  - constructor;[exact (unique_ticket _ _ _ V)|exact (prior_issue _ _ _ V)|exact (pending_issue _ _ _ V)| |].
    + intros t [<-|T];[apply (reached_submission _ _ _ _ V);rewrite H;now right|exact (stored_issue _ _ _ V _ T)].
    + intros t T. right;exact (stored_callback _ _ _ V _ T).
  - constructor;[exact (unique_ticket _ _ _ V)|exact (prior_issue _ _ _ V)| | |].
    + intros a A. apply (pending_issue _ _ _ V). rewrite H. now right.
    + intros t [<-|T];[apply (reached_submission _ _ _ _ V);rewrite H;now left|exact (stored_issue _ _ _ V _ T)].
    + intros t T. right;exact (stored_callback _ _ _ V _ T).
Qed.

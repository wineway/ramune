Require Export World.
Local Opaque ids Quorum.

Definition source_key m := campaign_id (msg_term m) (msg_from m).
Definition target_key m := campaign_id (msg_term m) (msg_to m).
Definition offered_version m := log_version (msg_log_term m) (msg_index m).

Record append_packet (s : scene) m xs : Prop := {
  append_sender : anchored s (source_key m) xs;
  append_limit : length xs < log_limit;
  append_covered : covered s xs (msg_commit m);
  append_point : batch_end m <= length xs;
  append_previous : msg_log_term m = term_of xs (msg_index m);
  append_body : msg_batch m = interval xs (msg_index m) (batch_end m)
}.
Record image_packet (s : scene) m snap xs : Prop := {
  image_sender : anchored s (source_key m) xs;
  image_attached : msg_checkpoint m = Some snap;
  image_index : length xs = snap_index snap;
  image_configuration : latest (genesis_mask s) xs = (snap_config snap,snap_config_index snap);
  image_epoch : end_term xs = snap_term snap;
  image_coverage : covered s xs (snap_index snap)
}.

(* A reject or advisory packet need not carry evidence of a durable
   action. Dispatch decides which envelopes the recipient can use. *)
Definition certified (s : world) m :=
  match msg_type m with
  | 0 => candidacy s (source_key m) (offered_version m)
  | 1 => exists v, candidacy s (target_key m) v /\ ballot s (target_key m) v (msg_from m)
  | 2 => exists xs, append_packet s m xs
  | 3 => current_signature s (target_key m) (msg_index m) (msg_from m) /\
         In (target_key m) (elections s)
  | 5 => exists mark, used s (source_key m) (msg_seq m) mark
  | 6 => exists mark, used s (target_key m) (msg_seq m) mark /\ during s mark (msg_from m)
  | 7 => exists snap xs, image_packet s m snap xs
  | _ => True
  end.

Definition authentic s pool := Forall (certified s) pool.

Lemma lift_append (s z : scene) m xs : registry s -> growth s z ->
  append_packet s m xs -> append_packet z m xs.
Proof.
  intros R G [A L Cover Index Term Bytes].
  constructor;[exact (earlier_source _ _ _ _ G A)|exact L|exact (old_cover _ _ _ _ R G Cover)|
    exact Index|exact Term|exact Bytes].
Qed.
Lemma lift_image (s z : scene) m snap xs : registry s -> growth s z ->
  image_packet s m snap xs -> image_packet z m snap xs.
Proof.
  intros R G [A B L C T Index].
  constructor;[exact (earlier_source _ _ _ _ G A)|exact B|exact L|
    now rewrite (growth_genesis _ _ G)|exact T|exact (old_cover _ _ _ _ R G Index)].
Qed.

Theorem RetainPacket s z m :
  coherent s -> future s z -> certified s m -> certified z m.
Proof.
  intros C F. pose proof (archive_ok _ C) as R. pose proof (future_stage _ _ F) as P.
  pose proof (extended _ _ P) as G.
  unfold certified. destruct (msg_type m) as [|[|[|[|[|[|[|[|t]]]]]]]];try exact (fun x => x).
  - apply (campaign_later _ _ _ _ R P).
  - intros [v [A B]]. exists v. split;[exact (campaign_later _ _ _ _ R P A)|exact (older_ballot _ _ _ _ _ R P B)].
  - intros [xs A]. exists xs. exact (lift_append _ _ _ _ R G A).
  - intros [B A]. split;[exact (attest_later _ _ _ _ _ P A B)|exact (growth_elections _ _ G _ A)].
  - intros [m0 U]. exists m0. exact (prior_call _ _ _ _ _ F U).
  - intros [m0 [U V]]. exists m0. split;[exact (prior_call _ _ _ _ _ F U)|exact (already_confirmed _ _ _ _ P V)].
  - intros [snap [xs I]]. exists snap,xs. exact (lift_image _ _ _ _ _ R G I).
Qed.
Lemma retain_all s z pool : coherent s -> future s z -> authentic s pool -> authentic z pool.
Proof. intros C P H. exact (Forall_impl _ (fun m => RetainPacket _ _ m C P) H). Qed.
Lemma sent_packet s pool m : authentic s pool -> In m pool -> certified s m.
Proof. intros H InPool. exact (proj1 (Forall_forall _ _) H m InPool). Qed.
Lemma certify_append s m :
  certified s m -> msg_type m = rpc_append -> exists xs, append_packet s m xs.
Proof. unfold certified;intros C Kind;now rewrite Kind in C. Qed.

Theorem PacketRange s c pool m : authentic s pool -> (envelope m (c_opt c) -> In m pool) ->
  input_range c (OnMessage m).
Proof.
  intros A Sent Env TypeOf. destruct (certify_append _ _ (sent_packet _ _ _ A (Sent Env)) TypeOf) as [xs P].
  pose proof (append_point _ _ _ P). pose proof (append_limit _ _ _ P). lia.
Qed.
Lemma body_item s m xs i :
  append_packet s m xs -> msg_index m < i <= batch_end m ->
  incoming m i = bytes (occupied xs i).
Proof.
  intros P I. pose proof (interval_item _ _ _ _ (append_point _ _ _ P) I) as H.
  rewrite <-(append_body _ _ _ P) in H. apply nth_error_nth;exact H.
Qed.
Lemma transfer_packet (s : scene) c m snap :
  opt_initial (c_opt c) = genesis_mask s ->
  msg_checkpoint m = Some snap -> source_key m = leader_at c ->
  (exists b xs, image_packet s m b xs) -> exists xs, snapshot_copy s c snap xs.
Proof.
  intros G S Eq [b [xs [A Image L Config T Index]]].
  rewrite S in Image. injection Image as <-. rewrite Eq in A.
  exists xs. split;[exact L|]. split;[exact A|]. split;[|exact Index].
  unfold rooted,root_matches. cbn [cut cut_term at_cut]. rewrite <-L,firstn_all,erase_length.
  split;[reflexivity|]. split;[|exact T]. rewrite <-G in Config. exact Config.
Qed.

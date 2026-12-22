Require Export GroupRelation.
Local Opaque ids Quorum.

Definition actor action :=
  match action with
  | run_core n _ _ _ _ _ _ _
  | reach_device n _ _
  | reopen_volume n _ _ => n
  end.
Definition notices_of action :=
  match action with
  | run_core _ _ _ e _ d q status => step_notices e d q status
  | reach_device _ _ _ => []
  | reopen_volume _ _ r => recovery_notice (recov_base r)
  end.

Definition query_of action :=
  match action with
  | run_core _ _ c e _ _ _ status => source_query c e status
  | _ => None
  end.
Definition offer_of action :=
  match action with
  | run_core _ _ c e _ _ _ status => source_offer c e status
  | _ => None
  end.
Definition commit_of action :=
  match action with
  | run_core _ choose c e _ _ _ _ => source_commit choose c e
  | _ => None
  end.

Record projected_step gid s action z next : Prop := {
  verified_action : call_verified action;
  verified_owner : node (actor action);
  verified_change : changes_at (actor action) s z;
  verified_records : record_changes s z (query_of action) (commit_of action);
  verified_offers : records_data s z (offer_of action);
  verified_state : related_group gid z next;
  verified_labels : exists ys, Forall (observed_from z (actor action) ys) (notices_of action)
}.

Theorem ComposeStep gid s g action next :
  related_group gid s g -> takes g action next ->
  exists z, projected_step gid s action z next.
Proof.
  intros Group Step. pose proof (group_world _ _ _ Group) as C.
  pose proof (group_messages _ _ _ Group) as Sent.
  destruct Step as [n c v prior choose e old d q status N Site Law Room Origin Ready Allowed Call|
    n c v prior u N Site Device|n c v prior o N Site Ready Options Same Fresh].
  all: pose proof (group_sites _ _ _ Group n N) as Current;rewrite Site in Current;
    pose proof (present_tickets _ _ _ _ _ Current) as Unique;
    destruct Current as [Id G Past Generation [goals [xs R]]];
    cbn [engine backend retired] in Id,G,Past,Generation,R,Unique.
  - destruct (DefinedTransition _ _ _ _ _ _ _ old _ Law C Sent R Ready Allowed Origin Room)
      as [Def Post].
    rewrite Call in Post.
    destruct Post as [Transition [Failed [Opt [z [ys [Z [By [[Dec Data] [State [Net [Read App]]]]]]]]]]].
    rewrite Id in By.
    assert (Here : here d = n) by (unfold here;rewrite Opt;exact Id).
    exists z. constructor;try exact N;try exact Dec;try exact Data;try exact By.
    + split;[exact Id|]. split;[exact Def|]. split;[exact Call|]. split;[exact Transition|].
      split;[exact Failed|]. split;[exact Opt|].
      split;[exact (site_application _ _ _ (proj2 (proj2 (proj2 (resident_media _ _ _ _ _ _ State)))))|].
      exists ys.
      split;[exact (site_log _ _ _ (resident_log _ _ _ _ _ _ State))|exact App].
    + apply (replace_site _ _ _ _ _ _ _ Group Z By (stream_contains _ _) Net).
      constructor;cbn [engine retired backend].
      * exact Here.
      * now rewrite Opt.
      * exact Past.
      * now rewrite Opt.
      * exists (goals_after goals c e status),ys;exact State.
    + exists ys. cbn [actor notices_of]. rewrite <-Here.
      exact (StepNotices _ _ _ _ _ _ _ _ _ _ Z State Read App).
  - destruct (DeviceReplica _ _ _ _ _ _ _ C R Device) as [z [Z [By [[Dec [Inv Stable]] State]]]].
    rewrite Id in By.
    exists z;constructor;try exact Device;try exact N;try exact By.
    + split;[exact Dec|exact Inv].
    + exact (no_offers _ _ Stable).
    + apply (replace_site _ _ _ _ _ _ _ Group Z By (incl_refl _)
        (retain_all _ _ _ C (changed _ _ _ By) Sent)).
      constructor;[exact Id|exact G|exact Past|exact Generation|now exists goals,xs].
    + exists [];constructor.
  - destruct (resident_media _ _ _ _ _ _ R) as [Image [Wins [Genesis Pos]]].
    pose proof (open_again _ _ _ _ Same Image) as Open.
    assert (Origin : opt_initial o = genesis_mask s) by now rewrite (volume_initial _ _ Same).
    assert (History : earlier_wins s (opt_self o)) by (rewrite (volume_node _ _ Same);exact Wins).
    destruct (BootReplica _ (network g) goals _ _ C Options Origin Open History)
      as [Def [Boot [Opt [Resend Applied]]]].
    set (d := src_core_core o (current_image v)) in *.
    assert (Here : here d = n) by (unfold here;rewrite Opt,(volume_node _ _ Same);exact Id).
    pose proof (online _ _ _ _ _ _ Boot (fun _ => Resend)) as New.
    exists s;constructor;try exact N.
    + split;[now split|exact Applied].
    + apply change_self.
    + now split.
    + apply no_offers,no_data_change.
    + apply (replace_site _ _ _ _ _ _ _ Group C (change_self _ _) (incl_refl _) Sent).
      constructor;cbn [activated engine retired backend];fold d.
      * exact Here.
      * now rewrite Opt,(volume_group _ _ Same).
      * exact Unique.
      * now rewrite Opt.
      * exists goals,(local_disk s (opt_self o));exact New.
    + exists (local_disk s (opt_self o)).
      pose proof (proj1 (proj2 (MediaRestart _ _ _ (archive_ok _ C) Options Origin Open))) as Rest.
      assert (Base : c_base d = recov_base (current_image v)) by
        (unfold d;rewrite (restart_frame _ _ _ Rest);reflexivity).
      cbn [actor notices_of]. rewrite <-Here.
      destruct (recov_base (current_image v)) as [snap|];[|constructor].
      constructor;[exact (see_restore _ _ _ _ _ _ _ New Base)|constructor].
Qed.

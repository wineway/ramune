Require Export Agreement.
Local Opaque ids tip inherited who electorate.

(* Event positions order durable media changes independently of core calls.
   The storage witness records the sending leader even when the last slot
   was inherited by that leader from an earlier campaign. *)
Record point := medium_at { fixed_at : hard_state_t; writer : key; extent_at : nat }.
Definition point_term p := hard_term (fixed_at p).
Definition point_vote p := hard_vote (fixed_at p).
Definition sample_at h p :=
  log_version (if extent_at p =? 0 then 0 else period (who h (writer p) (extent_at p))) (extent_at p).
Definition media_log h p := firstn (extent_at p) (tapes h (writer p)).
Definition frame := nat -> point.
Definition timeline := nat -> frame.
Definition power_at (f : frame) xs ok :=
  durable_view (fun n => point_term (f n)) (fun n => writer (f n))
    (fun n => extent_at (f n)) xs ok.
Definition bare f := power_at f [] false.

Definition represents h p :=
  0 < extent_at p -> In (writer p) (elections h) /\ extent_at p <= tip h (writer p).
Definition on_media h p d :=
  In (writer p) (elections h) /\
  position d <= extent_at p <= tip h (writer p) /\
  TSame h (writer p) (custodian d) (position d).
Definition signed h p d := point_term p = TDT h d /\ on_media h p d.
Definition changes_disk h (p q : point) :=
  point_term p <= point_term q /\
  ((writer q,extent_at q) = (writer p,extent_at p) \/
   (In (writer q) (elections h) /\
    point_term p <= period (writer q) <= point_term q /\
    1 <= extent_at q <= tip h (writer q) /\
    (extent_at p <= extent_at q \/ ~ TSame h (writer q) (writer p) (extent_at q)))).

Theorem PhysicalProjection h f g before after old new n :
  changes_disk h (f n) (g n) <->
  TDiskStep h (power_at f before old) (power_at g after new) n.
Proof.
  unfold changes_disk,TDiskStep. cbn [media_period media_length media_origin power_at].
  unfold natural. intuition lia.
Qed.

Lemma media_prefix h p d : TEndpoints h -> In d (decisions h) -> on_media h p d ->
  THas h (custodian d) d -> THas h (writer p) d.
Proof.
  intros E D [_ [_ Copy]] Has. exact (inherit _ _ _ _ _ E D Copy (le_n _) Has).
Qed.

Lemma kept_prefix h p q d :
  origins h -> In d (decisions h) -> on_media h p d -> changes_disk h p q ->
  THas h (writer q) d -> on_media h q d.
Proof.
  intros O D [Prev [[A B] Agree]] [_ [Same|[Next [_ [[L T] Legal]]]]] Has.
  - unfold on_media. injection Same as -> ->. auto.
  - pose proof (common _ _ _ O Next D Has) as Copy.
    split;[exact Next|]. split;[split;[|exact T]|exact Copy].
    destruct (le_dec (position d) (extent_at q));[auto|].
    destruct Legal as [Longer|Conflict];[lia|].
    exfalso. apply Conflict. apply (same_down _ _ _ (position d));[|lia].
    exact (same_transitive _ _ _ _ _ Copy (same_sym _ _ _ _ Agree)).
Qed.

Lemma surviving_signature h p q d :
  origins h -> In d (decisions h) -> TDT h d <= point_term p ->
  on_media h p d -> changes_disk h p q ->
  on_media h q d \/
  (In (writer q) (elections h) /\ TDT h d <= period (writer q) <= point_term q /\
   0 < extent_at q /\ ~ THas h (writer q) d).
Proof.
  intros O D T P Step.
  destruct (le_dec (position d) (tip h (writer q))) as [Enough|Short],
    (key_eq_dec (who h (writer q) (position d)) (custodian d)) as [Match|Other].
  { left. exact (kept_prefix _ _ _ _ O D P Step (conj Enough Match)). }
  all: destruct Step as [_ [Unchanged|[W [Time [Limit Legal]]]]].
  all: try (left;unfold on_media;injection Unchanged as -> ->;exact P).
  all: right;split;[exact W|split;[lia|split;[lia|unfold THas;tauto]]].
Qed.

Lemma time_ordered h a i j :
  origins h -> In a (elections h) -> 1 <= i <= j -> j <= tip h a ->
  period (who h a i) <= period (who h a j).
Proof.
  intros O A I Tip.
  destruct (origin h a j O A ltac:(lia)) as [Writer [[_ [End Same]] _]].
  specialize (Same i I). rewrite Same.
  exact (proj2 (proj2 (proj2 (origin h _ i O Writer ltac:(lia))))).
Qed.

Lemma signed_version h p d : origins h -> In d (decisions h) -> on_media h p d ->
  Certificates_Fresh (v_term (sample_at h p)) (v_length (sample_at h p))
    (TDT h d) (position d) = true.
Proof.
  intros O D P. destruct (media_prefix _ _ _ (endpoints _ O) D P (owner_has _ _ O D)) as [Held Owner].
  destruct P as [A [[L T] _]]. pose proof (end_bound _ _ (endpoints _ O) D).
  pose proof (time_ordered h _ (position d) (extent_at p) O A ltac:(lia) T) as High.
  rewrite Owner in High. unfold sample_at,TDT. cbn [v_length v_term].
  rewrite fresh_spec. destruct (Nat.eqb_spec (extent_at p) 0);lia.
Qed.

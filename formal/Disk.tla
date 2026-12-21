-------------------------------- MODULE Disk --------------------------------
EXTENDS Naturals
\* One stream of WAL records. stable denotes verified complete records
\* for the current generation. Media writes can precede callbacks. A torn
\* unpublished record is absent from stable. No cross-generation DMA is
\* allowed after fencing the device. Stale callbacks can still arrive.
CONSTANTS Capacity, EpochLimit
VARIABLES epoch, tail, stable, done, durable, applied, image, committed
vars == <<epoch,tail,stable,done,durable,applied,image,committed>>
Init == /\ epoch = 1 /\ tail = 0 /\ stable = {} /\ done = {}
        /\ durable = 0 /\ applied = 0 /\ image = 0 /\ committed = 0
Issue == /\ tail < Capacity /\ tail' = tail + 1
         /\ UNCHANGED <<epoch,stable,done,durable,applied,image,committed>>
Media(n) == /\ n \in 1..tail /\ stable' = stable \cup {n}
            /\ UNCHANGED <<epoch,tail,done,durable,applied,image,committed>>
Complete(e,n) ==
    /\ e \in 1..epoch
    /\ IF e = epoch THEN /\ n \in stable /\ done' = done \cup {n}
                    ELSE done' = done
    /\ UNCHANGED <<epoch,tail,stable,durable,applied,image,committed>>
Advance(k) == /\ k \in (durable+1)..tail /\ (durable+1)..k \subseteq done
              /\ durable' = k
              /\ UNCHANGED <<epoch,tail,stable,done,applied,image,committed>>
\* Commit is supplied by the protocol. Local completion is not required.
Learn(k) == /\ k \in (committed+1)..tail /\ committed' = k
            /\ UNCHANGED <<epoch,tail,stable,done,durable,applied,image>>
Apply(k) == /\ k \in (applied+1)..committed /\ applied' = k
            /\ UNCHANGED <<epoch,tail,stable,done,durable,image,committed>>
Publish(k) == /\ k \in (image+1)..applied /\ k <= durable /\ image' = k
              /\ UNCHANGED <<epoch,tail,stable,done,durable,applied,committed>>
\* Truncate only at a drained barrier. On crash, the longest intact
\* prefix may contain records whose callback had never run.
Reset(k,crash) ==
    /\ epoch < EpochLimit /\ k \in 0..tail /\ 1..k \subseteq stable
    /\ IF crash THEN k >= durable /\ (k+1) \notin stable
                ELSE tail = durable /\ k >= committed
    /\ epoch' = epoch+1 /\ tail' = k /\ stable' = 1..k
    /\ done' = 1..k /\ durable' = k /\ image' = image
    /\ applied' = IF crash THEN image ELSE applied
    /\ committed' = IF crash THEN image ELSE committed
Next == \/ Issue
        \/ \E n \in 1..Capacity :
             \/ Media(n) \/ Advance(n) \/ Learn(n) \/ Apply(n) \/ Publish(n)
             \/ \E e \in 1..epoch : Complete(e,n)
        \/ \E k \in 0..tail : Reset(k,TRUE) \/ Reset(k,FALSE)
Spec == Init /\ [][Next]_vars
Inv == /\ tail \in Nat /\ durable \in Nat /\ epoch \in Nat
       /\ image \in Nat /\ applied \in Nat /\ committed \in Nat
       /\ 1..durable \subseteq done /\ done \subseteq stable
       /\ stable \subseteq 1..tail /\ durable <= tail
       /\ image <= durable /\ image <= applied
       /\ applied <= committed /\ committed <= tail
NoHole == \A n \in 1..durable : n \in stable
=============================================================================

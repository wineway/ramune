------------------------------ MODULE Pending ------------------------------
EXTENDS Naturals, FiniteSets
\* Project the ring onto one admitted batch. Each key is a (term,index)
\* pair. Unrelated requests can reuse detached slots before the owner resumes.
CONSTANTS Keys, Batch, Slot(_)
\* The TLC instance wraps a four-slot ring and allows two terms.
ExampleKeys == (1..2) \X (1..7)
ExampleBatch == { <<1,i>> : i \in 4..6 }
ExampleSlot(k) == (k[2]-1) % 4
Unique(s) == \A a,b \in s : Slot(a)=Slot(b) => a=b
Params == /\ IsFiniteSet(Batch) /\ Batch#{} /\ Batch \subseteq Keys
          /\ Unique(Batch)

VARIABLES registered, answered, remaining, signals, live
vars == <<registered,answered,remaining,signals,live>>
Owned == registered \cap Batch

Init ==
    /\ Params
    /\ registered=Batch /\ answered={} /\ remaining=Cardinality(Batch)
    /\ signals=0 /\ live=TRUE

\* Apply, timeout, cancellation, step-down and stop compete for one key.
\* The slot is unlinked before the task is made ready. A stale key stutters.
Resolve(k) ==
    /\ k \in Owned
    /\ registered'=registered \ {k}
    /\ answered'=answered \cup {k}
    /\ remaining'=remaining-1
    /\ signals'=IF remaining=1 THEN signals+1 ELSE signals
    /\ UNCHANGED live

Other(k) ==
    /\ k \notin Batch
    /\ \/ /\ \A a \in registered : Slot(a)#Slot(k)
          /\ registered'=registered \cup {k}
       \/ registered'=registered \ {k}
    /\ UNCHANGED <<answered,remaining,signals,live>>

\* Unwinding an unfinished scope detaches its remaining registrations.
\* Consuming a signalled result must already be safe without any cleanup.
Detach == /\ live /\ signals=0 /\ live'=FALSE
          /\ registered'=registered \ Batch /\ remaining'=0
          /\ UNCHANGED <<answered,signals>>
Consume == /\ live /\ signals=1 /\ live'=FALSE
           /\ UNCHANGED <<registered,answered,remaining,signals>>

Next == Detach \/ Consume \/ (\E k \in Keys : Resolve(k) \/ Other(k))
Spec == Init /\ [][Next]_vars

Safe ==
    /\ signals \in 0..1
    /\ (signals=1 => answered=Batch /\ Owned={})
    /\ (~live => Owned={})
    /\ (live /\ Owned={} => signals=1)
    /\ answered \cap Owned={}
    /\ Unique(registered)

Inv ==
    /\ Safe /\ live \in BOOLEAN
    /\ IsFiniteSet(Owned) /\ remaining=Cardinality(Owned)
    /\ answered \subseteq Batch
    /\ (live => answered \cup Owned=Batch)

=============================================================================

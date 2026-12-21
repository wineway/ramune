--------------------------- MODULE AbstractRSM ---------------------------
EXTENDS Naturals
\* Only positions through bound and cursor[s] are observable.
\* A restart can move a volatile view back to a published checkpoint.
CONSTANT Replicas
VARIABLES bound, history, cursor, views
vars == <<bound,history,cursor,views>>
SameAt(x,y,k) == \A i \in 1..k : x[i]=y[i]
Init == /\ bound=0 /\ \A s \in Replicas : cursor[s]=0
Commit == /\ bound' \in Nat /\ bound'>bound /\ SameAt(history,history',bound)
          /\ UNCHANGED <<cursor,views>>
Observe(s) == /\ cursor'[s] \in 0..bound /\ SameAt(views'[s],history,cursor'[s])
              /\ UNCHANGED <<bound,history>>
              /\ \A n \in Replicas \ {s} : cursor'[n]=cursor[n] /\ views'[n]=views[n]
Next == Commit \/ \E s \in Replicas : Observe(s)
Spec == Init /\ [][Next]_vars
Safety == /\ bound \in Nat
          /\ \A s \in Replicas : cursor[s] \in 0..bound /\ SameAt(views[s],history,cursor[s])
==============================================================================

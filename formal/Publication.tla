--------------------------- MODULE Publication ---------------------------
EXTENDS Naturals
\* One storage extent, after bootstrap. A root or a small descriptor fits
\* in one power-atomic block. Body copies can take arbitrarily many writes.
\* A hard-state update alternates the root without switching banks.
\* Generation identifies the entire image, including its suffix.
CONSTANTS SerialLimit, CutLimit
VARIABLES roots, banks, side, phase, pending, reported
vars == <<roots,banks,side,phase,pending,reported>>
Root(serial,bank,generation,cut) == <<serial,bank,generation,cut>>
Body(generation,cut) == <<generation,cut>>
cur == roots[side]
old == roots[1-side]
other == 1-cur[2]
cold == IF roots[0][1]>roots[1][1] THEN 0 ELSE 1
Sealed(r) == banks[r[2]]=Body(r[3],r[4])
Init ==
    /\ roots=[i \in 0..1 |-> Root(2-i,1,1,0)]
    /\ banks=[i \in 0..1 |-> IF i=1 THEN Body(1,0) ELSE Body(0,0)]
    /\ side=0 /\ phase=0 /\ pending=0 /\ reported=0
\* An unpublished body can be garbage. Its only safety requirement is
\* isolation from the selected root. Phase 2 requires every write durable.
Begin(k) ==
    /\ phase=0 /\ k>=cur[4]
    /\ banks'=[banks EXCEPT ![other]=Body(0,0)]
    /\ pending'=k /\ phase'=1 /\ UNCHANGED <<roots,side,reported>>
Finish ==
    /\ phase=1
    /\ banks'=[banks EXCEPT ![other]=Body(cur[1]+1,pending)]
    /\ phase'=2 /\ UNCHANGED <<roots,side,pending,reported>>
Flip(r) ==
    /\ roots'=[roots EXCEPT ![1-side]=r] /\ side'=1-side
    /\ phase'=0 /\ pending'=0 /\ UNCHANGED <<banks,reported>>
Publish == phase=2 /\ Flip(Root(cur[1]+1,other,cur[1]+1,pending))
Hard == phase=0 /\ Flip(Root(cur[1]+1,cur[2],cur[3],cur[4]))
Report == /\ phase=0 /\ reported'=cur[4]
          /\ UNCHANGED <<roots,banks,side,phase,pending>>
Crash == /\ side'=cold /\ phase'=0 /\ pending'=0
         /\ UNCHANGED <<roots,banks,reported>>
Next == \/ Crash \/ Report \/ Finish
        \/ cur[1]<SerialLimit /\
            (Hard \/ Publish \/ \E k \in 0..CutLimit : Begin(k))
Spec == Init /\ [][Next]_vars
Inv ==
    /\ DOMAIN roots=0..1 /\ DOMAIN banks=0..1
    /\ side \in 0..1 /\ phase \in 0..2 /\ reported \in Nat
    /\ cur[1] \in Nat /\ old[1] \in Nat /\ cur[1]=old[1]+1
    /\ cur[2] \in 0..1 /\ cur[3] \in 1..cur[1] /\ cur[4] \in Nat
    /\ Sealed(cur) /\ reported<=cur[4]
    /\ (phase#0 => pending \in Nat /\ pending>=cur[4])
    /\ (phase=2 => banks[other]=Body(cur[1]+1,pending))
Recoverable == /\ cold=side /\ Sealed(roots[cold])
               /\ reported<=roots[cold][4]
=============================================================================

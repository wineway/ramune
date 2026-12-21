------------------------------- MODULE Safety ----------------------------
EXTENDS Transfer, Application, ReadIndex, PowerLoss
\* Top-level safety statement at the election/commit history boundary.
\* The number of replicas, terms, commands and configuration changes is
\* unbounded. Every electorate in the history must be finite.
THEOREM ProtocolSafety ==
    ASSUME LocalRules
    PROVE /\ \A t \in Nat : Consensus(t)
          /\ \A d,f \in D :
                 Pos[d]<=Pos[f] => Same(Owner[d],Owner[f],Pos[d])
          /\ \A a,b \in E : \A k \in 1..Tip[a] :
                 k<=Tip[b] /\ Term[W[a][k]]=Term[W[b][k]] => Same(a,b,k)
          /\ \A a,b \in E : \A d,f \in D : \A k \in Nat :
                 Observe(a,k,d) /\ Observe(b,k,f) => Same(a,b,k)
          /\ (Spec => A!Spec /\ []A!Safety)
          /\ \A d \in D : (PowerSpec(d) => []PowerSafe(d))
          /\ (Timing /\ Ready /\ Confirmed =>
                \A d \in D : decided[d]<mark =>
                    Pos[d]<=applied /\ Same(Owner[d],reader,Pos[d]))
<1>1. Rules BY Projection
<1>2. \A t \in Nat : Consensus(t) BY <1>1,ElectionSafetyAndLeaderCompleteness
<1>3. \A d,f \in D : Pos[d]<=Pos[f] => Same(Owner[d],Owner[f],Pos[d])
    BY <1>1,CommittedPrefixes
<1>4. ASSUME NEW a \in E, NEW b \in E, NEW k \in 1..Tip[a],
           k<=Tip[b], Term[W[a][k]]=Term[W[b][k]]
       PROVE Same(a,b,k)
    <2>1. Shape BY <1>1 DEF Rules, Gate
    <2>2. k \in 1..Tip[b] BY <1>4, <2>1, SMT DEF Shape
    <2> QED BY <1>4, <1>1,<2>2,LogMatching
<1>5. \A a,b \in E : \A d,f \in D : \A k \in Nat :
       Observe(a,k,d) /\ Observe(b,k,f) => Same(a,b,k)
    BY <1>1,StateMachineSafety
<1>6. Spec => A!Spec BY <1>1,Refines
<1>7. Spec => A!Spec /\ []A!Safety BY <1>6,AbstractSafety,PTL
<1>8. Timing /\ Ready /\ Confirmed =>
          \A d \in D : decided[d]<mark =>
                    Pos[d]<=applied /\ Same(Owner[d],reader,Pos[d])
    BY <1>1,LinearizableBarrier
<1>9. \A d \in D : (PowerSpec(d) => []PowerSafe(d))
    BY <1>1,PowerLossSafety
<1> QED BY <1>2,<1>3,<1>4,<1>5,<1>7,<1>8,<1>9
=============================================================================

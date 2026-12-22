---------------------------- MODULE SourceSafety ----------------------------
EXTENDS ConfigurationHistoryProof, Safety

\* The source prover imports the resolved definitions of HistoryInputs,
\* Spec, PowerSpec and the three read predicates. This theorem connects
\* their conjunction to the original top-level theorem.
THEOREM SourceProjection ==
    ASSUME HistoryInputs
    PROVE LocalRules
BY HistoryProjection DEF HistoryInputs

THEOREM HistorySafety ==
    ASSUME HistoryInputs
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
<1>1. LocalRules BY SourceProjection
<1> QED BY <1>1, ProtocolSafety
=============================================================================

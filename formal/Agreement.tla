----------------------------- MODULE Agreement -------------------------------
EXTENDS Elections
\* W[c][k] identifies the immutable entry (author,index). The application
\* value at index k is thus Value[W[c][k]][k], with arbitrary application
\* data. Logical compacted slots retain this interpretation.
THEOREM LogMatching ==
    ASSUME Rules, NEW a \in E, NEW b \in E,
           NEW k \in 1..Tip[a], k \in 1..Tip[b],
           Term[W[a][k]]=Term[W[b][k]]
    PROVE  Same(a,b,k)
<1>1. Shape /\ Copied /\ Born BY DEF Rules, Gate
<1>2. /\ W[a][k] \in E /\ Same(a,W[a][k],k)
      /\ W[b][k] \in E /\ Same(b,W[b][k],k) BY <1>1, Origin
<1>3. \A t \in Nat : Consensus(t) BY ElectionSafetyAndLeaderCompleteness
<1>4. W[a][k]=W[b][k] BY <1>1,<1>2,<1>3, SMT DEF Consensus, Shape
<1> QED BY <1>2,<1>4, SMT DEF Same

THEOREM CommittedPrefixes ==
    ASSUME Rules, NEW d \in D, NEW f \in D, Pos[d]<=Pos[f]
    PROVE  Same(Owner[d],Owner[f],Pos[d])
<1>1. Shape /\ Born /\ Copied /\ Endpoints BY DEF Rules, Gate
<1>2. \A t \in Nat : Consensus(t) BY ElectionSafetyAndLeaderCompleteness
<1> DEFINE top == DT(d)+DT(f)+1
<1>3. top \in Nat /\ DT(d)<top /\ DT(f)<top /\ Owner[f] \in E
    BY <1>1, SMT DEF DT, Shape, Endpoints, top
<1>4. Prior(top) BY <1>2,<1>3, SMT DEF Prior
<1>5. Has(Owner[f],d) BY <1>1,<1>3,<1>4, Chain
<1>6. Same(Owner[f],Owner[d],Pos[d]) BY <1>1,<1>3,<1>5, Common
<1> QED BY <1>6, SMT DEF Same

\* Observe denotes the application of a committed prefix. This includes
\* replay and an install via a snapshot at any earlier committed position.
Observe(c,k,d) == k<=Pos[d] /\ Same(c,Owner[d],k)
THEOREM StateMachineSafety ==
    ASSUME Rules, NEW a \in E, NEW b \in E, NEW d \in D, NEW f \in D,
           NEW k \in Nat, Observe(a,k,d), Observe(b,k,f)
    PROVE  Same(a,b,k)
<1>1. Endpoints BY DEF Rules, Gate
<1>2. CASE Pos[d]<=Pos[f]
  <2>1. Same(Owner[d],Owner[f],Pos[d]) BY <1>2,CommittedPrefixes
  <2> QED BY <1>1,<2>1,SMT DEF Observe, Same, Endpoints
<1>3. CASE Pos[f]<=Pos[d]
  <2>1. Same(Owner[f],Owner[d],Pos[f]) BY <1>3,CommittedPrefixes
  <2> QED BY <1>1,<2>1,SMT DEF Observe, Same, Endpoints
<1> QED BY <1>1,<1>2,<1>3, SMT DEF Endpoints

THEOREM NoConflictingLeader ==
    ASSUME Rules, NEW d \in D, NEW w \in E, Term[w]>=DT(d)
    PROVE  Has(w,d)
<1>1. Shape /\ Born /\ Endpoints BY DEF Rules, Gate
<1>2. \A t \in Nat : Consensus(t) BY ElectionSafetyAndLeaderCompleteness
<1>3. Term[w] \in Nat /\ Owner[d] \in E /\ DT(d) \in Nat
    BY <1>1, SMT DEF Shape, Endpoints, DT
<1>4. Has(Owner[d],d) BY <1>1,End
<1>5. DT(d)=Term[w] => w=Owner[d] BY <1>2,<1>3, SMT DEF Consensus, DT
<1>6. DT(d)<Term[w] => Has(w,d) BY <1>2,<1>3, SMT DEF Consensus, InVote
<1> QED BY <1>3,<1>4,<1>5,<1>6, SMT
==============================================================================

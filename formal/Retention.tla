----------------------------- MODULE Retention ------------------------------
EXTENDS Agreement
\* Project one voter on an arbitrary earlier direct commit and a later
\* winning campaign. time is event order, not a protocol clock. This proof
\* uses only log provenance, not election safety or leader completeness.
CONSTANTS q, candidate, voter
Context == /\ Shape /\ Born /\ Copied /\ Endpoints
           /\ q \in D /\ candidate \in E /\ DT(q)<Term[candidate]
VARIABLES epoch, source, length, time, signed, granted
state == <<epoch,source,length,time,signed,granted>>
Present(w,k) == Pos[q]<=k /\ Has(w,q)
EndTerm(w,k) == IF k=0 THEN 0 ELSE Term[W[w][k]]
Broken(e,t) == \E w \in E :
    DT(q)<=Term[w] /\ Term[w]<=e /\ Order[w]<=t /\ ~Has(w,q)
Projection ==
    \/ Fresh(VT[candidate][voter],VI[candidate][voter],DT(q),Pos[q])
    \/ \E w \in E : DT(q)<=Term[w] /\ Before(w,candidate) /\ ~Has(w,q)
Init == /\ epoch=0 /\ time=0 /\ source=Owner[q] /\ length=0
        /\ ~signed /\ ~granted
Clock(e,t) == /\ e>=epoch /\ t>=time /\ epoch'=e /\ time'=t
Advance(e,t) == /\ Clock(e,t) /\ UNCHANGED <<source,length,signed,granted>>
Ack == /\ epoch=DT(q) /\ Present(source,length) /\ signed'=TRUE
       /\ UNCHANGED <<epoch,time,source,length,granted>>
Ballot == /\ epoch=Term[candidate] /\ time<Order[candidate]
          /\ VT[candidate][voter]=EndTerm(source,length) /\ VI[candidate][voter]=length
          /\ granted'=TRUE /\ UNCHANGED <<epoch,source,length,time,signed>>
\* Durable prefix replacement, including snapshot installation. A shorter
\* matching prefix never truncates the suffix. The guard is local and uses
\* only the two logs being compared. An unreported durable write can occur
\* before restart. Restart itself stutters on these durable/history fields.
Write(w,k) == /\ epoch=Term[w] /\ Order[w]<=time
              /\ k>=length \/ ~Same(w,source,k)
              /\ source'=w /\ length'=k /\ UNCHANGED <<epoch,time,signed,granted>>
Next == \/ Ack \/ Ballot
        \/ \E e,t \in Nat : Advance(e,t)
        \/ \E w \in E : \E k \in 1..Tip[w] : Write(w,k)
Spec == Init /\ [][Next]_state
Inv == /\ epoch \in Nat /\ time \in Nat /\ source \in E /\ length \in 0..Tip[source]
       /\ (granted => epoch>=Term[candidate])
       /\ (signed => epoch>=DT(q) /\ (Present(source,length) \/ Broken(epoch,time)))
       /\ (signed /\ granted => Projection)

THEOREM OrderedVersion ==
    ASSUME Context, NEW w \in E, NEW k \in 0..Tip[w], Present(w,k)
    PROVE Fresh(EndTerm(w,k),k,DT(q),Pos[q])
<1>1. Shape /\ Born /\ Copied /\ Endpoints /\ q \in D BY DEF Context
<1>2. k \in 1..Tip[w] /\ Pos[q] \in 1..k /\ W[w][Pos[q]]=Owner[q]
    BY <1>1, SMT DEF Shape, Endpoints, Present, Has
<1>3. W[w][k] \in E /\ Same(w,W[w][k],k) BY <1>1,<1>2,Origin
<1>4. Pos[q] \in 1..Tip[W[w][k]] /\ W[W[w][k]][Pos[q]]=Owner[q]
    BY <1>1,<1>2,<1>3, SMT DEF Same, Shape, Endpoints
<1>5. Term[W[W[w][k]][Pos[q]]]<=Term[W[w][k]] BY <1>1,<1>3,<1>4,Origin
<1> QED BY <1>1,<1>2,<1>3,<1>4,<1>5, SMT DEF EndTerm, DT, Fresh, Shape, Endpoints

THEOREM Keep ==
    ASSUME Context, Inv, NEW w \in E, NEW k \in 1..Tip[w], Write(w,k),
           Has(w,q), Present(source,length)
    PROVE Present(w,k)
<1>1. Shape /\ Born /\ Copied /\ Endpoints /\ q \in D BY DEF Context
<1>2. source \in E /\ Has(source,q) BY DEF Inv, Present
<1>3. Same(w,Owner[q],Pos[q]) /\ Same(source,Owner[q],Pos[q])
    BY <1>1,<1>2, Common
<1>4. k<Pos[q] => Same(w,source,k)
    BY <1>1,<1>2,<1>3, SMT DEF Shape, Inv, Endpoints, Same, Present
<1> QED BY <1>1,<1>4, SMT DEF Present, Inv, Write, Endpoints, Shape

THEOREM StableStep ==
    ASSUME Context, Inv, NEW w \in E, NEW k \in 1..Tip[w], Write(w,k)
    PROVE  Inv'
<1>1. Shape /\ Endpoints /\ q \in D BY DEF Context
<1>2. Has(w,q) /\ Present(source,length) => Present(w,k) BY Keep
<1>3. signed /\ ~Has(w,q) => Broken(epoch,time)
    BY <1>1, SMT DEF Inv, Write, Broken
<1> QED BY <1>1,<1>2,<1>3, SMT DEF Inv, Write, Shape

THEOREM VoteStep ==
    ASSUME Context, Inv, Ballot
    PROVE Inv'
<1>1. Shape /\ Endpoints /\ q \in D /\ candidate \in E BY DEF Context
<1>2. Present(source,length) => Fresh(EndTerm(source,length),length,DT(q),Pos[q])
    BY OrderedVersion DEF Inv
<1>3. Broken(epoch,time) => Projection
    BY <1>1, SMT DEF Broken, Before, Inv, Shape, Ballot, Projection
<1> QED BY <1>2,<1>3, SMT DEF Inv, Ballot, Projection, Context, Shape

THEOREM Preservation ==
    ASSUME Context, Inv, Next PROVE Inv'
<1>1. CASE Ack
    BY <1>1, SMT DEF Context, Ack, Inv, Endpoints, Shape, DT
<1>2. CASE Ballot BY <1>2, VoteStep
<1>3. CASE \E w \in E : \E k \in 1..Tip[w] : Write(w,k)
    <2>1. PICK w \in E : \E k \in 1..Tip[w] : Write(w,k) BY <1>3
    <2>2. PICK k \in 1..Tip[w] : Write(w,k) BY <2>1
    <2> QED BY <2>1,<2>2,StableStep
<1>4. CASE \E e,t \in Nat : Advance(e,t)
    <2>1. PICK e,t \in Nat : Advance(e,t) BY <1>4
    <2> QED BY <2>1, SMT DEF Inv, Context, Endpoints, Shape, DT, Advance, Clock, Broken
<1> QED BY <1>1,<1>2,<1>3,<1>4 DEF Next

THEOREM StorageInvariant ==
    ASSUME Context PROVE Spec => []Inv
<1>1. Init => Inv BY SMT DEF Context, Init, Inv, Endpoints, Shape
<1>2. Inv /\ [Next]_state => Inv' BY Preservation DEF Inv, state
<1> QED BY <1>1,<1>2,PTL DEF Spec

THEOREM BallotAfterAck ==
    ASSUME Context PROVE Spec => [](signed /\ granted => Projection)
<1>1. Spec => []Inv BY StorageInvariant
<1>2. Inv => (signed /\ granted => Projection) BY DEF Inv
<1> QED BY <1>1,<1>2,PTL

\* Only this corollary uses the global election result. No circular
\* dependency from the per-voter projection back to leader completeness.
THEOREM DurableAcrossPowerLoss ==
    ASSUME Context, Rules PROVE Spec => [](signed => Present(source,length))
<1>1. Spec => []Inv BY StorageInvariant
<1>2. q \in D BY DEF Context
<1>3. \A w \in E : Term[w]>=DT(q) => Has(w,q) BY <1>2,NoConflictingLeader
<1>4. ~Broken(epoch,time) BY <1>3, SMT DEF Broken, Context, Shape, DT, Endpoints
<1>5. Inv => (signed => Present(source,length)) BY <1>4 DEF Inv
<1> QED BY <1>1,<1>5,PTL
==============================================================================

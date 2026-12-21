----------------------------- MODULE PowerLoss -----------------------------
EXTENDS Agreement
\* Project the durable media of all voters counted in a direct commit d.
\* Receipts and the client response are history variables. They survive a
\* crash only in the specification. No successor election is required.
VARIABLES diskTerm, diskOwner, diskTail, receipts, responded
powerVars == <<diskTerm,diskOwner,diskTail,receipts,responded>>

OnDisk(d,n) ==
    /\ diskOwner[n] \in E /\ diskTail[n] \in Pos[d]..Tip[diskOwner[n]]
    /\ Same(diskOwner[n],Owner[d],Pos[d])
PowerInit == receipts={} /\ responded=FALSE

\* A signed prefix may be represented by a snapshot and a suffix. A
\* replacement can be shorter only if the incoming prefix conflicts.
\* Model any number of simultaneous changes to different media. The
\* physical completion may precede the delivery of its notification.
DiskStep(n) ==
    /\ diskTerm'[n] \in Nat /\ diskTerm'[n]>=diskTerm[n]
    /\ \/ UNCHANGED <<diskOwner[n],diskTail[n]>>
       \/ LET c == diskOwner'[n] IN
             /\ c \in E /\ Term[c]>=diskTerm[n] /\ Term[c]<=diskTerm'[n]
             /\ diskTail'[n] \in 1..Tip[c]
             /\ diskTail'[n]>=diskTail[n] \/ ~Same(c,diskOwner[n],diskTail'[n])

\* A signer can report the position only after its matching prefix
\* is durable in this term. The leader need not be among the signers.
PowerStep(d) ==
    /\ \A n \in Acks[d] : DiskStep(n)
    /\ receipts \subseteq receipts'
    /\ \A n \in Acks[d] : n \in receipts' \ receipts =>
            diskTerm[n]=DT(d) /\ OnDisk(d,n)
    /\ responded'=responded \/ (responded'=TRUE /\ Acks[d] \subseteq receipts')

\* Loss of all volatile state stutters on durable and history fields.
PowerSpec(d) == PowerInit /\ [][PowerStep(d)]_powerVars
PowerInv(d) ==
    /\ (responded => Acks[d] \subseteq receipts)
    /\ \A n \in Acks[d] : n \in receipts =>
           diskTerm[n] \in Nat /\ diskTerm[n]>=DT(d) /\ OnDisk(d,n)
PowerSafe(d) == responded =>
    /\ Quorum(CF(d),Acks[d])
    /\ \A n \in Acks[d] : OnDisk(d,n)

THEOREM RetainReceipt ==
    ASSUME Rules, NEW d \in D, NEW n \in Acks[d],
           diskTerm[n] \in Nat, diskTerm[n]>=DT(d), OnDisk(d,n), DiskStep(n)
    PROVE  diskTerm'[n] \in Nat /\ diskTerm'[n]>=DT(d) /\ OnDisk(d,n)'
<1>1. Shape /\ Endpoints /\ Born /\ Copied BY DEF Rules,Gate
<1>2. diskTerm'[n] \in Nat /\ diskTerm'[n]>=DT(d)
    BY <1>1,SMT DEF DiskStep, DT, Shape, Endpoints
<1>3. CASE UNCHANGED <<diskOwner[n],diskTail[n]>>
    BY <1>3,<1>2 DEF OnDisk
<1>4. CASE ~UNCHANGED <<diskOwner[n],diskTail[n]>>
    <2> DEFINE c == diskOwner'[n]
    <2>1. c \in E /\ Term[c]>=DT(d) /\ diskTail'[n] \in 1..Tip[c]
        BY <1>1,<1>4,SMT DEF c, DiskStep, DT, Shape, Endpoints
    <2>2. Has(c,d) BY <2>1,NoConflictingLeader
    <2>3. Same(c,Owner[d],Pos[d]) BY <1>1,<2>1,<2>2,Common
    <2>4. diskTail'[n]<Pos[d] => Same(c,diskOwner[n],diskTail'[n])
        BY <1>1,<2>1,<2>3,SMT DEF OnDisk,Same,Shape,Endpoints
    <2>5. diskTail'[n]>=Pos[d]
        BY <1>1,<1>4,<2>1,<2>4,SMT DEF c,DiskStep,OnDisk,Shape,Endpoints
    <2> QED BY <1>1,<1>2,<2>1,<2>3,<2>5,SMT DEF c,OnDisk,Shape,Endpoints
<1> QED BY <1>3,<1>4

THEOREM RetainAll ==
    ASSUME Rules, NEW d \in D, PowerInv(d), PowerStep(d)
    PROVE  PowerInv(d)'
<1>1. Shape /\ Endpoints BY DEF Rules,Gate
<1>2. responded' => Acks[d] \subseteq receipts'
    BY DEF PowerInv,PowerStep
<1>3. ASSUME NEW n \in Acks[d], n \in receipts'
       PROVE diskTerm'[n] \in Nat /\ diskTerm'[n]>=DT(d) /\ OnDisk(d,n)'
    <2>1. DiskStep(n) BY <1>3 DEF PowerStep
    <2>2. diskTerm[n] \in Nat /\ diskTerm[n]>=DT(d) /\ OnDisk(d,n)
        BY <1>1,<1>3,SMT DEF PowerInv,PowerStep,Shape,Endpoints,DT
    <2> QED BY <1>3,<2>1,<2>2,RetainReceipt
<1> QED BY <1>2,<1>3 DEF PowerInv

THEOREM PowerLossSafety ==
    ASSUME Rules, NEW d \in D
    PROVE  PowerSpec(d) => []PowerSafe(d)
<1>1. PowerInit => PowerInv(d) BY SMT DEF PowerInit,PowerInv
<1>2. PowerInv(d) /\ [PowerStep(d)]_powerVars => PowerInv(d)'
    BY RetainAll DEF powerVars,PowerInv,OnDisk
<1>3. PowerInv(d) => PowerSafe(d)
    BY DEF PowerInv,PowerSafe,Rules,Gate,DurableVotes
<1> QED BY <1>1,<1>2,<1>3,PTL DEF PowerSpec
=============================================================================

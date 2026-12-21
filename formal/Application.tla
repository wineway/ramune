------------------------------- MODULE Application -----------------------------
EXTENDS Agreement
CONSTANT Replicas
VARIABLES certificate, size, image, cursor, views
vars == <<certificate,size,image,cursor,views>>
A == INSTANCE AbstractRSM WITH Replicas<-Replicas, bound<-size, history<-image,
                               cursor<-cursor, views<-views
\* View contents beyond zero are initially unconstrained.
Init == /\ size=0 /\ DOMAIN cursor=Replicas /\ DOMAIN views=Replicas
        /\ \A n \in Replicas : cursor[n]=0
Advance(d) == /\ Pos[d]>size /\ certificate'=d /\ image'=W[Owner[d]]
              /\ size'=Pos[d] /\ UNCHANGED <<cursor,views>>
\* The current leader's local durable frontier is deliberately absent.
\* An applied prefix has a certificate and may be read from an equivalent
\* log, including a snapshot of a previous leader's prefix.
Apply(n,c,d,k) ==
    /\ k<=size /\ Observe(c,k,d)
    /\ cursor'=[cursor EXCEPT ![n]=k] /\ views'=[views EXCEPT ![n]=W[c]]
    /\ UNCHANGED <<certificate,size,image>>
Next == \/ \E d \in D : Advance(d)
        \/ \E n \in Replicas : \E c \in E : \E d \in D : \E k \in Nat : Apply(n,c,d,k)
Spec == Init /\ [][Next]_vars
Inv == /\ size \in Nat /\ DOMAIN cursor=Replicas /\ DOMAIN views=Replicas
       /\ (size=0 \/ (certificate \in D /\ size=Pos[certificate] /\ image=W[Owner[certificate]]))

THEOREM CommitRefines ==
    ASSUME Rules, Inv, NEW d \in D, Advance(d)
    PROVE  Inv' /\ A!Commit
<1>1. Endpoints BY DEF Rules, Gate
<1>2. Inv' BY <1>1, SMT DEF Inv, Advance, Endpoints
<1>3. size#0 => Same(Owner[certificate],Owner[d],Pos[certificate])
    <2>1. size#0 => certificate \in D /\ Pos[certificate]<=Pos[d]
        BY <1>1, SMT DEF Inv, Advance, Endpoints
    <2> QED BY <2>1, CommittedPrefixes
<1> QED BY <1>1,<1>2,<1>3, SMT DEF Inv, Same, Advance, A!Commit, A!SameAt, Endpoints

THEOREM ApplyRefines ==
    ASSUME Rules, Inv, NEW n \in Replicas, NEW c \in E,
           NEW d \in D, NEW k \in Nat, Apply(n,c,d,k)
    PROVE  Inv' /\ A!Observe(n)
<1>1. Inv' BY SMT DEF Inv, Apply
<1>2. Shape /\ Born /\ Endpoints BY DEF Rules, Gate
<1>3. size#0 => Same(c,Owner[certificate],k)
    <2> SUFFICES ASSUME size#0 PROVE Same(c,Owner[certificate],k) OBVIOUS
    <2>1. certificate \in D /\ Owner[certificate] \in E
        BY <1>2, SMT DEF Inv, Endpoints
    <2>2. Pos[certificate]<=Tip[Owner[certificate]] BY <1>2,<2>1,End
    <2>3. Observe(Owner[certificate],k,certificate) /\ Observe(c,k,d)
        BY <1>2,<2>1,<2>2, SMT DEF Apply, Observe, Same, Inv, Shape, Endpoints
    <2> QED BY <2>1,<2>3, StateMachineSafety
<1> QED BY <1>1,<1>3, SMT DEF Inv, Apply, A!Observe, A!SameAt, Same

THEOREM Refines ==
    ASSUME Rules
    PROVE  Spec => A!Spec
<1>1. Init => Inv /\ A!Init BY SMT DEF Inv, Init, A!Init
<1>2. Inv /\ Next => Inv' /\ A!Next
    <2> SUFFICES ASSUME Inv, Next PROVE Inv' /\ A!Next OBVIOUS
    <2>1. CASE \E d \in D : Advance(d)
        <3>1. PICK d \in D : Advance(d) BY <2>1
        <3> QED BY <3>1, CommitRefines DEF A!Next
    <2>2. CASE \E n \in Replicas : \E c \in E : \E d \in D : \E k \in Nat : Apply(n,c,d,k)
        <3>1. PICK n \in Replicas : \E c \in E : \E d \in D : \E k \in Nat : Apply(n,c,d,k) BY <2>2
        <3>2. PICK c \in E : \E d \in D : \E k \in Nat : Apply(n,c,d,k) BY <3>1
        <3>3. PICK d \in D : \E k \in Nat : Apply(n,c,d,k) BY <3>2
        <3>4. PICK k \in Nat : Apply(n,c,d,k) BY <3>3
        <3>5. Inv' /\ A!Observe(n) BY <3>1,<3>2,<3>3,<3>4, ApplyRefines
        <3> QED BY <3>1,<3>5 DEF A!Next
    <2> QED BY <2>1,<2>2 DEF Next
<1>3. Inv /\ [Next]_vars => Inv' /\ [A!Next]_A!vars
    BY <1>2 DEF Inv, vars, A!vars
<1> QED BY <1>1,<1>3, PTL DEF Spec, A!Spec

THEOREM AbstractSafety == A!Spec => []A!Safety
<1>1. A!Init => A!Safety BY SMT DEF A!Init, A!Safety, A!SameAt
<1>2. A!Safety /\ A!Commit => A!Safety'
    BY SMT DEF A!Safety, A!Commit, A!SameAt
<1>3. ASSUME NEW n \in Replicas, A!Safety, A!Observe(n) PROVE A!Safety'
    BY <1>3, SMT DEF A!Safety, A!Observe, A!SameAt
<1>4. A!Safety /\ [A!Next]_A!vars => A!Safety'
    BY <1>2,<1>3 DEF A!Next, A!vars, A!Safety, A!SameAt
<1> QED BY <1>1,<1>4,PTL DEF A!Spec

\* Fold may include the index for an application that needs it. No-op
\* and configuration commands have identity transitions. Initial data at
\* the cut must have survived the application's save/restore round-trip.
THEOREM CheckpointReplay ==
    ASSUME NEW cut \in Nat, NEW last \in Nat, cut<=last,
           NEW Fold, NEW original, NEW restored, NEW log,
           original[cut]=restored[cut],
           \A i \in (cut+1)..last :
             /\ original[i]=Fold[i][original[i-1]][log[i]]
             /\ restored[i]=Fold[i][restored[i-1]][log[i]]
    PROVE  \A i \in cut..last : original[i]=restored[i]
<1> DEFINE bad == {i \in cut..last : original[i]#restored[i]}
           ident == [i \in bad |-> i]
<1> SUFFICES ASSUME \E i \in bad : TRUE PROVE FALSE BY DEF bad
<1>1. PICK b \in bad : TRUE OBVIOUS
<1>2. \A i \in bad : ident[i] \in Nat BY SMT DEF bad, ident
<1>3. PICK i \in bad : \A j \in bad : ident[i]<=ident[j] BY <1>1,<1>2,First
<1>4. i \in (cut+1)..last /\ original[i-1]=restored[i-1] BY <1>3, SMT DEF bad, ident
<1> QED BY <1>3,<1>4, SMT DEF bad
==============================================================================

------------------------------ MODULE ReadIndex ------------------------------
EXTENDS Agreement, ReadContract
THEOREM OlderPosition ==
    ASSUME Rules, Ready, NEW d \in D, DT(d)<=epoch, decided[d]<mark
    PROVE  Pos[d]<=barrier
<1>1. \A t \in Nat : Consensus(t) BY ElectionSafetyAndLeaderCompleteness
<1>2. Shape /\ Endpoints /\ q \in D BY DEF Rules, Gate, Ready
<1>3. epoch \in Nat /\ DT(d) \in Nat /\ reader \in E /\ Owner[d] \in E
    BY <1>2, SMT DEF Shape, Endpoints, epoch, reader, DT
<1>4. DT(d)=epoch => Owner[d]=reader BY <1>1,<1>3, SMT DEF Consensus, DT, epoch, reader
<1>5. DT(d)<epoch => InVote(reader,d) BY <1>1,<1>3, SMT DEF Consensus, DT, epoch, reader
<1> QED BY <1>2,<1>3,<1>4,<1>5, SMT DEF Ready, InVote, Endpoints, Shape, reader, barrier

\* The first higher winner before invocation could not have inherited
\* a penultimate configuration from another higher winner.
THEOREM FirstHigher ==
    ASSUME Rules, Timing, Ready, NEW c \in E, Newer(c),
           \A w \in E : Newer(w) => Order[c]<=Order[w]
    PROVE Previous[c][Tail[c]]<=barrier
<1>1. Shape /\ Endpoints /\ Families /\ q \in D BY DEF Rules, Gate, Ready
<1>2. Previous[c][Tail[c]] \in 0..Tail[c] BY <1>1, SMT DEF Shape, Families
<1>3. CASE Previous[c][Tail[c]]>0
    <2>1. PICK d \in D : InVote(c,d) /\ DT(d)<Term[c] /\
           Previous[c][Tail[c]]<=Pos[d] /\ decided[d]<Order[c]
        BY <1>3 DEF Timing
    <2>2. Order[Owner[d]]<Order[c] /\ decided[d]<mark /\ Owner[d] \in E
        BY <1>1,<2>1, SMT DEF Shape, Endpoints, Timing, Newer, Early
    <2>3. DT(d)<=epoch BY <1>1,<2>1,<2>2, SMT DEF DT, Shape, Endpoints, Timing, Newer, Early, epoch
    <2>4. Pos[d]<=barrier BY <2>1,<2>2,<2>3,OlderPosition
    <2> QED BY <1>1,<1>2,<2>1,<2>4, SMT DEF Endpoints, barrier
<1> QED BY <1>1,<1>2,<1>3, SMT DEF Endpoints, barrier, Shape

THEOREM ReadOverlap ==
    ASSUME Rules, Ready, NEW c \in E, Newer(c), Previous[c][Tail[c]]<=barrier
    PROVE  \E s \in ReadFamily : s \in EF(c) /\ IsFiniteSet(s)
<1>1. Shape /\ Endpoints /\ Families /\ q \in D BY DEF Rules, Gate, Ready
<1>2. \A t \in Nat : Consensus(t) BY ElectionSafetyAndLeaderCompleteness
<1>3. InVote(c,q)
    BY <1>1,<1>2, SMT DEF Shape, Newer, epoch, Consensus
<1>10. Born BY DEF Rules, Gate
<1>11. Has(Owner[q],q) BY <1>1,<1>10,End
<1>4. Dest(reader,barrier)=Dest(c,barrier) /\ barrier<=Tail[c]
    BY <1>3,<1>11, SMT DEF reader, barrier, Dest, InVote, Has
<1>5. high \in 0..Tip[reader] /\ reader \in E /\ barrier \in Nat
    BY <1>1, SMT DEF Ready, Shape, Endpoints, reader, barrier
<1>6. Dest(reader,barrier) \in ReadFamily
    BY <1>1,<1>5, SMT DEF Shape, Families, Ready, ReadFamily
<1>7. Dest(c,barrier) \in EF(c) /\ IsFiniteSet(Dest(c,barrier))
    BY <1>1,<1>4,<1>5, SMT DEF Shape, Families, EF
<1> QED BY <1>4,<1>6,<1>7, SMT

THEOREM NoNewer ==
    ASSUME Rules, Timing, Ready, Confirmed
    PROVE  ~(\E c \in E : Newer(c))
<1> SUFFICES ASSUME \E c \in E : Newer(c) PROVE FALSE OBVIOUS
<1> DEFINE later == {c \in E : Newer(c)}
<1>1. Shape /\ Ballots BY DEF Rules, Gate
<1>2. PICK b \in later : TRUE BY DEF later
<1>3. \A c \in later : Order[c] \in Nat BY <1>1, SMT DEF Shape, later
<1>4. PICK c \in later : \A w \in later : Order[c]<=Order[w] BY <1>2,<1>3, First
<1>5. c \in E /\ Newer(c) /\ \A w \in E : Newer(w) => Order[c]<=Order[w]
    BY <1>4, SMT DEF later
<1>6. Previous[c][Tail[c]]<=barrier BY <1>5, FirstHigher
<1>7. PICK s \in ReadFamily : s \in EF(c) /\ IsFiniteSet(s) BY <1>5,<1>6,ReadOverlap
<1>8. Quorum(ReadFamily,replies) /\ Quorum(EF(c),Votes[c])
    BY <1>1,<1>5, SMT DEF Confirmed, Ballots
<1>9. \E n \in replies : n \in Votes[c] BY <1>7,<1>8,Adjacent
<1> QED BY <1>5,<1>9,SMT DEF Confirmed

THEOREM LinearizableBarrier ==
    ASSUME Rules, Timing, Ready, Confirmed, NEW d \in D, decided[d]<mark
    PROVE  Pos[d]<=applied /\ Same(Owner[d],reader,Pos[d])
<1>1. ~(\E c \in E : Newer(c)) BY NoNewer
<1>2. Shape /\ Endpoints /\ q \in D BY DEF Rules, Gate, Ready
<1>3. DT(d)<=epoch BY <1>1,<1>2, SMT DEF Timing, Early, Newer, Shape, Endpoints, DT, epoch
<1>4. Pos[d]<=Pos[q] BY <1>3, OlderPosition DEF barrier
<1>5. Same(Owner[d],Owner[q],Pos[d]) BY <1>2,<1>4, CommittedPrefixes
<1> QED BY <1>2,<1>4,<1>5, SMT DEF Confirmed, Endpoints, reader, barrier
==============================================================================

--------------------------- MODULE Configuration ----------------------------
EXTENDS History
\* In stable A the successor is A. Joint(A,B) has successor B. The two
\* actual transitions both cover the predecessor's successor and their own.
Sets(old,next) == IF next={} THEN {old} ELSE {old,next}
Successor(old,next) == IF next={} THEN old ELSE next
THEOREM Joint ==
    ASSUME NEW a, NEW b, b#{}
    PROVE /\ Successor(a,{}) \in Sets(a,b)
          /\ Successor(a,b) \in Sets(a,b)
          /\ Successor(a,b) \in Sets(b,{})
          /\ Successor(b,{}) \in Sets(b,{})
    BY SMT DEF Successor, Sets

VoteFloor(c,i) == \A d \in D : InVote(c,d) /\ DT(d)<Term[c] => Pos[d]<=i
CommitFloor(q,i) == \A d \in D : DT(d)<=DT(q) /\ Pos[d]<Pos[q] => Pos[d]<=i
THEOREM VoteFamily ==
    ASSUME Shape, Endpoints, Families, ElectionGate, NEW c \in E, NEW i \in 0..Tail[c],
           VoteFloor(c,i)
    PROVE  Dest(c,i) \in EF(c) /\ IsFiniteSet(Dest(c,i))
<1>1. Tail[c] \in 0..Tip[c] BY SMT DEF Shape
<1>2. Previous[c][Tail[c]] \in 0..Tail[c]
     BY <1>1, SMT DEF Families
<1>3. Previous[c][Tail[c]]<=i
     BY <1>2, SMT DEF Shape, Endpoints, ElectionGate, VoteFloor
<1>4. Dest(c,i) \in EF(c)
     BY <1>1,<1>2,<1>3, SMT DEF Shape, Families, EF
<1> QED BY <1>1,<1>4, SMT DEF Families, EF

THEOREM CommitFamily ==
    ASSUME Shape, Endpoints, Families, CommitGate, NEW q \in D,
           NEW i \in 0..Pos[q], CommitFloor(q,i)
    PROVE  Dest(Owner[q],i) \in CF(q)
<1>1. Cap[q] \in 0..Tip[Owner[q]] /\ Owner[q] \in E
     BY SMT DEF Shape, Endpoints
<1>2. Previous[Owner[q]][Cap[q]] \in 0..Cap[q]
     BY <1>1, SMT DEF Families
<1>3. Previous[Owner[q]][Cap[q]]<=i
     BY <1>2, SMT DEF Shape, Endpoints, CommitGate, CommitFloor
<1> QED BY <1>1,<1>2,<1>3, SMT DEF Shape, Endpoints, Families, CF

\* Before an election in t, choose a cut immediately after the last
\* direct certificate below n, or genesis. No clock ordering is required.
Cut(t,n,i) ==
   /\ i \in 0..n
   /\ (i=0 \/ \E d \in D : DT(d)<t /\ Pos[d]=i)
   /\ \A d \in D : DT(d)<t /\ Pos[d]<=n => Pos[d]<=i
THEOREM HasCut ==
    ASSUME Endpoints, NEW t, NEW n \in Nat
    PROVE  \E i \in 0..n : Cut(t,n,i)
<1> DEFINE S == {j \in 0..n : j=0 \/ \E d \in D : DT(d)<t /\ Pos[d]=j}
<1>1. S \subseteq 0..n /\ 0 \in S BY SMT DEF S
<1>2. \E i \in S : \A j \in S : j<=i BY <1>1, Latest
<1>3. PICK i \in S : \A j \in S : j<=i BY <1>2
<1>4. i \in 0..n /\ Cut(t,n,i) BY <1>3, SMT DEF S, Endpoints, Cut
<1> QED BY <1>4

Complete(c) == \A d \in D : DT(d)<Term[c] => InVote(c,d)

THEOREM SameElectorate ==
    ASSUME Shape, Families, ElectionGate, Endpoints, NEW a \in E, NEW b \in E,
           Term[a]=Term[b], Complete(a), Complete(b)
    PROVE  \E s \in EF(a) : s \in EF(b) /\ IsFiniteSet(s)
<1>1. Tail[a] \in Nat BY SMT DEF Shape
<1>2. PICK i \in 0..Tail[a] : Cut(Term[a],Tail[a],i) BY <1>1,HasCut
<1>3. VoteFloor(a,i) /\ VoteFloor(b,i)
     BY <1>2, SMT DEF Cut, Endpoints, Shape, VoteFloor, InVote, Complete
<1>4. i \in 0..Tail[b] /\ Dest(a,i)=Dest(b,i)
    <2>1. CASE i=0 BY <2>1, SMT DEF Shape, Dest
    <2>2. CASE i#0
       <3>1. PICK d \in D : DT(d)<Term[a] /\ Pos[d]=i BY <1>2,<2>2 DEF Cut
       <3>2. InVote(a,d) /\ InVote(b,d) BY <3>1, SMT DEF Complete
       <3> QED BY <3>1,<3>2, SMT DEF InVote, Has, Dest, Endpoints, Shape
    <2> QED BY <2>1,<2>2
<1>5. Dest(a,i) \in EF(a) /\ IsFiniteSet(Dest(a,i)) BY <1>2,<1>3, VoteFamily
<1>6. Dest(b,i) \in EF(b) BY <1>3,<1>4, VoteFamily
<1> QED BY <1>4,<1>5,<1>6, SMT

THEOREM SingleWinner ==
    ASSUME Shape, Families, ElectionGate, Endpoints, Ballots, NEW a \in E, NEW b \in E,
           Term[a]=Term[b], Complete(a), Complete(b)
    PROVE  a=b
<1>1. PICK s \in EF(a) : s \in EF(b) /\ IsFiniteSet(s) BY SameElectorate
<1>2. Quorum(EF(a),Votes[a]) /\ Quorum(EF(b),Votes[b]) BY SMT DEF Ballots
<1>3. \E n \in Votes[a] : n \in Votes[b] BY <1>1,<1>2,Adjacent
<1> QED BY <1>3, SMT DEF Ballots

\* The earliest missing certificate and the candidate necessarily use a
\* common voter set. Configurations arbitrarily far apart need not intersect.
FirstGap(c,q) == /\ DT(q)<Term[c] /\ ~InVote(c,q)
                 /\ \A d \in D : DT(d)<Term[c] /\ Pos[d]<Pos[q] => InVote(c,d)
THEOREM GapFloor ==
    ASSUME Shape, Born, Copied, Endpoints, NEW c \in E, NEW q \in D,
           Prior(Term[c]), FirstGap(c,q)
    PROVE  \A d \in D : DT(d)<Term[c] /\ InVote(c,d) => Pos[d]<Pos[q]
<1>1. Term[c] \in Nat /\ DT(q)<Term[c] /\ ~InVote(c,q) BY SMT DEF Shape, FirstGap
<1>2. ASSUME NEW d \in D, DT(d)<Term[c], InVote(c,d) PROVE Pos[d]<Pos[q]
    <2>1. Pos[q]<=Pos[d] => InVote(c,q) BY <1>1, <1>2, EarlierIncluded, SMT
    <2> QED BY <1>1,<2>1, SMT DEF Endpoints
<1> QED BY <1>2

THEOREM GapElectorate ==
    ASSUME Shape, Born, Copied, Families, ElectionGate, CommitGate, Endpoints,
           NEW c \in E, NEW q \in D, Prior(Term[c]), FirstGap(c,q)
    PROVE  \E s \in EF(c) : s \in CF(q) /\ IsFiniteSet(s)
<1>1. Term[c] \in Nat /\ DT(q)<Term[c] /\ DT(q) \in Nat /\ Owner[q] \in E
    BY SMT DEF FirstGap, Shape, Endpoints, DT
<1>2. Pos[q]-1 \in Nat /\ Pos[q] \in Nat BY SMT DEF Endpoints, Shape
<1>3. PICK i \in 0..(Pos[q]-1) : Cut(Term[c],Pos[q]-1,i) BY <1>2,HasCut
<1>4. \A d \in D : DT(d)<Term[c] /\ InVote(c,d) => Pos[d]<Pos[q] BY GapFloor
<1>5. VoteFloor(c,i) BY <1>2,<1>3,<1>4, SMT DEF VoteFloor, Cut, Endpoints
<1>6. CommitFloor(q,i) /\ i \in 0..Pos[q]
     BY <1>1,<1>2,<1>3, SMT DEF CommitFloor, Cut, Endpoints, Shape, DT
<1>7. i \in 0..Tail[c] /\ Dest(c,i)=Dest(Owner[q],i)
   <2>1. CASE i=0 BY <2>1, SMT DEF Shape, Dest
   <2>2. CASE i#0
       <3>1. PICK d \in D : DT(d)<Term[c] /\ Pos[d]=i BY <1>3,<2>2 DEF Cut
       <3>2. Pos[d]<Pos[q] /\ Pos[d]<=Pos[q] BY <1>2,<1>3,<3>1, SMT
       <3>3. InVote(c,d) BY <3>1,<3>2, SMT DEF FirstGap
       <3>4. Has(Owner[q],d) BY <3>1,<3>2,<1>1, Chain
       <3> QED BY <3>1,<3>3,<3>4, SMT DEF InVote, Has, Dest, Shape, Endpoints
   <2> QED BY <2>1,<2>2
<1>8. Dest(c,i) \in EF(c) /\ IsFiniteSet(Dest(c,i)) BY <1>5,<1>7,VoteFamily
<1>9. Dest(Owner[q],i) \in CF(q) BY <1>6, CommitFamily
<1> QED BY <1>7,<1>8,<1>9, SMT
==============================================================================

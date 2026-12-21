------------------------------- MODULE History -------------------------------
EXTENDS Certificates, Quorums, NaturalsInduction

THEOREM First ==
    ASSUME NEW S, NEW f, NEW b \in S, \A x \in S : f[x] \in Nat
    PROVE  \E x \in S : \A y \in S : f[x]<=f[y]
<1> DEFINE Seen(k) == \E x \in S : f[x]=k
<1>1. f[b] \in Nat /\ Seen(f[b]) BY SMT DEF Seen
<1> HIDE DEF Seen
<1>2. \E k \in Nat : Seen(k) /\ \A j \in 0..k-1 : ~Seen(j)
    BY ONLY <1>1, SmallestNatural, Isa
<1>3. PICK k \in Nat : Seen(k) /\ \A j \in 0..k-1 : ~Seen(j) BY <1>2
<1>4. PICK x \in S : f[x]=k BY <1>3 DEF Seen
<1>5. \A y \in S : f[x]<=f[y] BY <1>3,<1>4,SMT DEF Seen
<1> QED BY <1>5

THEOREM Latest ==
    ASSUME NEW S, NEW n \in Nat, S \subseteq 0..n, 0 \in S
    PROVE  \E i \in S : \A j \in S : j<=i
<1> DEFINE rev == [i \in S |-> n-i]
<1>1. \A i \in S : rev[i] \in Nat BY SMT DEF rev
<1>2. \E i \in S : \A j \in S : rev[i]<=rev[j] BY <1>1, First
<1>3. PICK i \in S : \A j \in S : rev[i]<=rev[j] BY <1>2
<1>4. \A j \in S : j<=i BY <1>3, SMT DEF rev
<1> QED BY <1>4

THEOREM Origin ==
    ASSUME Shape, Born, Copied, NEW c \in E, NEW k \in 1..Tip[c]
    PROVE  /\ W[c][k] \in E /\ Same(c,W[c][k],k)
           /\ Tail[W[c][k]]<k /\ Term[W[c][k]]<=Term[c]
<1>1. CASE k<=Tail[c]
  BY <1>1, SMT DEF Shape, Copied
<1>2. CASE k>Tail[c]
  <2>1. W[c][k]=c BY <1>2, SMT DEF Shape, Born
  <2> QED BY <2>1, <1>2, SMT DEF Shape, Same
<1> QED BY <1>1,<1>2, SMT DEF Shape

THEOREM End ==
    ASSUME Shape, Born, Endpoints, NEW d \in D
    PROVE  /\ DT(d) \in Nat /\ Pos[d]>0 /\ Has(Owner[d],d)
           /\ Pos[d]<=Tip[Owner[d]]
    BY SMT DEF Shape, Born, Endpoints, DT, Has

THEOREM Common ==
    ASSUME Shape, Born, Copied, Endpoints, NEW d \in D, NEW c \in E, Has(c,d)
    PROVE  Same(c,Owner[d],Pos[d])
<1>1. Pos[d]>0 BY End
<1>2. Pos[d] \in 1..Tip[c] BY <1>1, SMT DEF Has, Endpoints, Shape
<1>3. Same(c,W[c][Pos[d]],Pos[d]) BY <1>2, Origin
<1> QED BY <1>3, SMT DEF Has

THEOREM Inherit ==
    ASSUME Shape, Born, Copied, Endpoints,
           NEW a \in E, NEW b \in E, NEW d \in D, NEW k \in Nat,
           Same(a,b,k), Pos[d]<=k, Has(b,d)
    PROVE  Has(a,d)
    BY SMT DEF Same, Has, Endpoints, Shape

THEOREM Chain ==
    ASSUME Shape, Born, Copied, Endpoints, NEW t \in Nat, Prior(t),
           NEW a \in D, NEW b \in D, DT(a)<t, DT(b)<t, Pos[a]<=Pos[b]
    PROVE  Has(Owner[b],a)
<1>1. /\ DT(a) \in 0..(t-1) /\ DT(b) \in 0..(t-1)
      /\ Owner[a] \in E /\ Owner[b] \in E
    BY SMT DEF Shape, DT, Endpoints
<1>2. Consensus(DT(a)) /\ Consensus(DT(b)) BY <1>1 DEF Prior
<1>3. DT(b)<DT(a) => Pos[b]<=Tail[Owner[a]]
    BY <1>1,<1>2, SMT DEF Consensus, DT, InVote
<1>4. DT(a)<=DT(b) BY <1>3, SMT DEF DT, Endpoints, Shape
<1>5. CASE DT(a)=DT(b)
    <2>1. Owner[a]=Owner[b] BY <1>1,<1>2,<1>5, SMT DEF DT, Consensus
    <2>2. Has(Owner[a],a) BY End
    <2> QED BY <2>1, <2>2
<1>6. CASE DT(a)<DT(b)
    BY <1>1,<1>2,<1>6, SMT DEF DT, Consensus, InVote
<1> QED BY <1>4,<1>5,<1>6, SMT DEF DT, Shape, Endpoints

THEOREM EarlierIncluded ==
    ASSUME Shape, Born, Copied, Endpoints, NEW t \in Nat, Prior(t),
           NEW a \in D, NEW b \in D, DT(a)<t, DT(b)<t, Pos[a]<=Pos[b],
           NEW c \in E, InVote(c,b)
    PROVE  InVote(c,a)
<1>1. Has(Owner[b],a) BY Chain
<1>2. Has(c,b) BY DEF InVote
<1>3. Same(c,Owner[b],Pos[b]) BY <1>2, Common
<1>4. Owner[b] \in E /\ Pos[b] \in Nat BY SMT DEF Endpoints
<1>5. Has(c,a) BY <1>1,<1>3,<1>4,Inherit
<1> QED BY <1>5, SMT DEF InVote, Endpoints, Shape
==============================================================================

--------------------- MODULE ConfigurationHistoryProof ---------------------
EXTENDS ConfigurationHistory, Transfer
\* A configuration affects the family immediately. Data after it preserves
\* the last two configuration indices and the successor at each position.
Segment(c,k) ==
    LET i == CfgIndex[c][k]
        j == Previous[c][k]
    IN /\ i \in 0..k /\ j \in 0..i
       /\ (i>0 => CfgIndex[c][i]=i /\ Previous[c][i]=j)
       /\ \A n \in i..k : Dest(c,n)=Dest(c,k)
       /\ \A n \in j..k : Dest(c,n) \in Family[c][k]
       /\ \A s \in Family[c][k] : IsFiniteSet(s)
THEOREM Segments ==
    ASSUME Shape, Recorded, NEW c \in E
    PROVE \A k \in 0..Tip[c] : Segment(c,k)
<1> DEFINE Good(k) == k<=Tip[c] => Segment(c,k)
<1>1. InitialFamily(c) /\ IsFiniteSet(Genesis) BY DEF Recorded
<1>2. Good(0) BY <1>1, SMT DEF Good, Segment, InitialFamily, Dest
<1>3. ASSUME NEW k \in Nat, Good(k) PROVE Good(k+1)
    <2> SUFFICES ASSUME k+1<=Tip[c] PROVE Segment(c,k+1) BY DEF Good
    <2>1. Record(c,k+1) /\ Segment(c,k) BY <1>3, SMT DEF Recorded, Good, Shape
    <2>2. CASE CfgIndex[c][k+1]=k+1
        BY <1>3,<2>1,<2>2, SMT DEF Segment, Record
    <2>3. CASE CfgIndex[c][k+1]#k+1
        BY <1>3,<2>1,<2>3, SMT DEF Segment, Record
    <2> QED BY <2>2,<2>3
<1>4. \A k \in Nat : Good(k) BY ONLY <1>2,<1>3,NatInduction,Isa
<1> QED BY <1>4, SMT DEF Good, Shape

THEOREM RecordedFamilies ==
    ASSUME Shape, Recorded PROVE Families
<1>1. \A c \in E : \A k \in 0..Tip[c] : Segment(c,k) BY Segments
<1> QED BY <1>1, SMT DEF Families, Segment, Shape

Evidence(c,k,d) ==
    LET i == CfgIndex[c][k]
    IN /\ i \in 1..k /\ Has(c,d) /\ Previous[c][k]<=Pos[d] /\ Pos[d]<i /\ Cap[d]<i
       /\ IF i<=Tail[c] THEN DT(d)<Term[c] ELSE Owner[d]=c

THEOREM AuthorWrite ==
    ASSUME Shape, NEW c \in E, NEW k \in 1..Tip[c], Tail[c]<k,
           Record(c,k), CfgIndex[c][k]=k
    PROVE \E d \in D : Owner[d]=c /\ Cap[d]<k /\ Previous[c][k]<=Pos[d] /\ Pos[d]<k
<1>1. k>Tail[c] BY SMT DEF Shape
<1>2. PICK d \in D : PublishedAt(c,k,d) BY <1>1 DEF Record
<1> QED BY <1>2 DEF PublishedAt, Published

\* Pull the certificate back along the common prefix at the configuration
\* entry. It predates that entry even when ordinary data separated them.
THEOREM AuthorCertificate ==
    ASSUME Shape, Born, Copied, Endpoints, Recorded, NEW c \in E,
           NEW k \in 0..Tip[c], Previous[c][k]>0
    PROVE \E d \in D : Evidence(c,k,d)
<1> DEFINE i == CfgIndex[c][k]
           a == W[c][i]
<1>1. Segment(c,k) BY Segments
<1>2. i \in 1..Tip[c] /\ i<=k /\ CfgIndex[c][i]=i /\ Previous[c][i]=Previous[c][k]
    BY <1>1, SMT DEF Segment, Shape, i
<1>3. a \in E /\ Same(c,a,i) /\ Tail[a]<i BY <1>2, Origin DEF a
<1>4. i \in 1..Tip[a] BY <1>2,<1>3, SMT DEF Same, Shape
<1>5. Record(c,i) /\ Record(a,i) BY <1>2,<1>3,<1>4 DEF Recorded
<1>6. CfgIndex[a][i]=i /\ Previous[a][i]=Previous[c][k]
    <2>1. CASE i>Tail[c]
        <3>1. a=c BY <1>2,<2>1, SMT DEF Born, a, Shape
        <3> QED BY <1>2,<3>1
    <2>2. CASE ~(i>Tail[c])
        BY <1>2,<1>5,<2>2 DEF Record, a
    <2> QED BY <2>1,<2>2
<1>7. PICK d \in D : Owner[d]=a /\ Cap[d]<i /\ Previous[a][i]<=Pos[d] /\ Pos[d]<i
    BY <1>3,<1>4,<1>5,<1>6, AuthorWrite DEF a,i
<1>8. Owner[d]=a /\ Cap[d]<i /\ Previous[c][k]<=Pos[d] /\ Pos[d]<i
    BY <1>6,<1>7 DEF a,i
<1>9. Has(a,d) /\ Pos[d]<=i /\ i \in Nat BY <1>2,<1>8, End, SMT DEF Shape, Endpoints
<1>10. Has(c,d) BY <1>3,<1>7,<1>9, Inherit
<1>11. Evidence(c,k,d)
    BY <1>2,<1>7,<1>8,<1>10, SMT DEF Evidence, i, a, DT, Copied, Born, Shape
<1> QED BY <1>7,<1>11

THEOREM RecordedElectionGate ==
    ASSUME Shape, Born, Copied, Endpoints, Recorded PROVE ElectionGate
<1>1. ASSUME NEW c \in E, Previous[c][Tail[c]]>0
       PROVE \E d \in D : InVote(c,d) /\ DT(d)<Term[c] /\ Previous[c][Tail[c]]<=Pos[d]
    <2>1. Tail[c] \in 0..Tip[c] BY <1>1, SMT DEF Shape
    <2>2. PICK d \in D : Evidence(c,Tail[c],d) BY <1>1,<2>1, AuthorCertificate
    <2>3. InVote(c,d) /\ DT(d)<Term[c] /\ Previous[c][Tail[c]]<=Pos[d]
        BY <1>1,<2>2, SMT DEF Evidence, InVote, Endpoints, Shape, DT
    <2> QED BY <2>2,<2>3
<1> QED BY <1>1 DEF ElectionGate

THEOREM RecordedCommitGate ==
    ASSUME Shape, Born, Copied, Endpoints, Recorded PROVE CommitGate
<1>1. ASSUME NEW q \in D, Previous[Owner[q]][Cap[q]]>0
       PROVE \E d \in D : Has(Owner[q],d) /\ DT(d)<=DT(q) /\
                     Pos[d]<Pos[q] /\ Previous[Owner[q]][Cap[q]]<=Pos[d]
    <2>1. Owner[q] \in E /\ Cap[q] \in 0..Tip[Owner[q]] BY <1>1, SMT DEF Endpoints
    <2>2. PICK d \in D : Evidence(Owner[q],Cap[q],d) BY <1>1,<2>1, AuthorCertificate
    <2>3. Owner[d]=Owner[q] /\ Cap[d]<Cap[q] => Pos[d]<Pos[q]
        BY <1>1,<2>2 DEF Recorded, Increasing
    <2>4. Has(Owner[q],d) /\ DT(d)<=DT(q) /\ Pos[d]<Pos[q] /\
            Previous[Owner[q]][Cap[q]]<=Pos[d]
        BY <1>1,<2>1,<2>2,<2>3, SMT DEF Evidence, DT, Endpoints, Shape
    <2> QED BY <2>2,<2>4
<1> QED BY <1>1 DEF CommitGate

THEOREM HistoryProjection ==
    ASSUME Shape, Born, Endpoints, Received, Recorded, Ballots, DurableVotes, Media
    PROVE LocalRules
<1>1. Copied BY Provenance
<1>2. Families /\ ElectionGate /\ CommitGate
    BY <1>1, RecordedFamilies, RecordedElectionGate, RecordedCommitGate
<1> QED BY <1>2 DEF LocalRules, Gate
============================================================================

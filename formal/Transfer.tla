----------------------------- MODULE Transfer -----------------------------
EXTENDS Agreement
\* From one inherited prefix per election to all entry origins. This
\* induction uses neither uniqueness of winners nor log matching.
Origins(c) == \A i \in 1..Tail[c] :
    LET a == W[c][i] IN /\ a \in E /\ Term[a]<Term[c] /\ Tail[a]<i /\ Same(c,a,i)
THEOREM Extend ==
    ASSUME Shape, Born, NEW a \in E, NEW c \in E, Origins(a), Term[a]<Term[c],
           Same(c,a,Tail[c])
    PROVE Origins(c)
<1>1. ASSUME NEW i \in 1..Tail[c]
       PROVE LET x == W[c][i] IN
                /\ x \in E /\ Term[x]<Term[c] /\ Tail[x]<i /\ Same(c,x,i)
    <2>1. i<=Tip[a] /\ W[c][i]=W[a][i] /\ Same(c,a,i)
        BY <1>1, SMT DEF Shape, Same
    <2>2. CASE i>Tail[a]
        BY <1>1,<2>1,<2>2,SMT DEF Shape, Born
    <2>3. CASE i<=Tail[a]
        <3>1. W[a][i] \in E /\ Term[W[a][i]]<Term[a] /\ Tail[W[a][i]]<i /\
              Same(a,W[a][i],i)
            BY <1>1,<2>3,SMT DEF Origins, Shape
        <3> QED BY <1>1,<2>1,<3>1,SMT DEF Shape, Same
    <2> QED BY <1>1,<2>2,<2>3, SMT DEF Shape
<1> QED BY <1>1 DEF Origins

THEOREM Provenance ==
    ASSUME Shape, Born, Received PROVE Copied
<1> DEFINE bad == {c \in E : ~Origins(c)}
<1> SUFFICES ASSUME \E c \in bad : TRUE PROVE FALSE BY DEF bad, Origins, Copied
<1>1. PICK b \in bad : TRUE OBVIOUS
<1>2. \A c \in bad : Term[c] \in Nat BY DEF bad, Shape
<1>3. PICK c \in bad : \A d \in bad : Term[c]<=Term[d] BY <1>1,<1>2,First
<1>4. c \in E /\ Tail[c]>0 BY <1>3, SMT DEF bad, Origins, Shape
<1>5. PICK a \in E : Term[a]<Term[c] /\ Same(c,a,Tail[c]) BY <1>4 DEF Received
<1>6. Origins(a) BY <1>3,<1>4,<1>5, SMT DEF Shape, bad
<1>7. Origins(c) BY <1>4,<1>5,<1>6, Extend
<1> QED BY <1>3,<1>7 DEF bad

THEOREM Projection == LocalRules => Rules
    BY Provenance DEF LocalRules, Rules, Gate

\* Extend a valid history of winners. A local image needs only one source
\* for its entire retained prefix. Accepting an RPC checks term at p, not
\* the full prefix. A conflicting suffix is overwritten only after p.
Stored(s,k,a) == /\ k<=Tip[a] /\ \A j \in 1..k : s[j]=W[a][j]
Match(s,p,c) == p=0 \/ Term[s[p]]=Term[W[c][p]]
Merge(s,t,p,k,c) ==
    /\ \A i \in 1..p : t[i]=s[i]
    /\ \A i \in (p+1)..k : t[i]=W[c][i]
THEOREM MatchingBase ==
    ASSUME LocalRules, NEW s, NEW a \in E, NEW c \in E, NEW n \in Nat,
           Stored(s,n,a), NEW p \in 0..n, p<=Tip[c], Match(s,p,c)
    PROVE Stored(s,p,c)
<1>1. Rules /\ Shape BY Projection DEF LocalRules, Gate
<1>2. CASE p=0 BY <1>2,SMT DEF Stored
<1>3. CASE p>0
    <2>1. p \in 1..Tip[a] /\ p \in 1..Tip[c] /\ Term[W[a][p]]=Term[W[c][p]]
        BY <1>1,<1>3, SMT DEF Match, Stored, Shape
    <2>2. Same(a,c,p) BY <1>1,<2>1,LogMatching
    <2> QED BY <1>1,<2>2, SMT DEF Shape, Same, Stored
<1> QED BY <1>2,<1>3, SMT

THEOREM AppendPreserves ==
    ASSUME LocalRules, NEW s, NEW t, NEW a \in E, NEW c \in E, NEW n \in Nat,
           Stored(s,n,a), NEW p \in 0..n, NEW k \in p..Tip[c],
           Match(s,p,c), Merge(s,t,p,k,c)
    PROVE Stored(t,k,c)
<1>1. Shape BY DEF LocalRules, Gate
<1>2. p<=Tip[c] BY <1>1,SMT DEF Shape
<1>3. Stored(s,p,c) BY <1>2,MatchingBase
<1> QED BY <1>1,<1>3, SMT DEF Shape, Merge, Stored

\* An overlapping packet that matches through its end cannot erase a
\* longer suffix. An ACK may be capped below that durable suffix.
THEOREM CappedAck ==
    ASSUME LocalRules, NEW s, NEW a \in E, NEW c \in E, NEW n \in Nat,
           Stored(s,n,a), NEW end \in 0..n, end<=Tip[c], Match(s,end,c),
           NEW durable \in 0..n, NEW ack \in 0..end, ack<=durable
    PROVE Stored(s,n,a) /\ Stored(s,ack,c) /\ ack<=durable
<1>1. Stored(s,end,c) BY MatchingBase
<1>2. Shape BY DEF LocalRules, Gate
<1> QED BY <1>1,<1>2,SMT DEF Stored, Shape

\* Equal boundary term permits preserving a suffix at installation.
THEOREM InstallPreserves ==
    ASSUME LocalRules, NEW s, NEW a \in E, NEW c \in E, NEW n \in Nat,
           Stored(s,n,a), NEW cut \in 0..n, cut<=Tip[c], Match(s,cut,c),
           NEW t, \A i \in 1..cut : t[i]=W[c][i],
           \A i \in (cut+1)..n : t[i]=s[i]
    PROVE Stored(t,n,a)
<1>1. Stored(s,cut,c) BY MatchingBase
<1> QED BY <1>1, SMT DEF Stored
=============================================================================

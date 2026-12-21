---------------------------- MODULE Certificates ----------------------------
EXTENDS Voters
\* History projection. E is the set of successful campaigns, keyed by
\* (term,candidate). It can include distinct candidates in the same term.
\* Tail is the end of the campaign log. Tip includes all entries the winner
\* subsequently authored. W identifies the author of a logical entry,
\* including entries compacted into a checkpoint.
\*
\* D records every *direct* commit advance, not every indirect prefix.
\* Owner[d], Pos[d] identify its current-term endpoint. Cap[d] is the
\* latest log position when counting ACKs. In particular Cap can exceed Pos.
CONSTANTS E, D, Term, Order, Tail, Tip, W, Owner, Pos, Cap,
          Genesis, After, Family, Previous, Votes, Grant, Acks, VT, VI
DT(d) == Term[Owner[d]]
Last(c) == IF Tail[c]=0 THEN 0 ELSE Term[W[c][Tail[c]]]
Fresh(t,k,u,j) == t>u \/ (t=u /\ k>=j)
Before(x,y) == Term[x]<Term[y] \/ (Term[x]=Term[y] /\ Order[x]<Order[y])
Same(x,y,k) == /\ k<=Tip[x] /\ k<=Tip[y]
               /\ \A i \in 1..k : W[x][i]=W[y][i]
Has(c,d) == Pos[d]<=Tip[c] /\ W[c][Pos[d]]=Owner[d]
InVote(c,d) == Pos[d]<=Tail[c] /\ Has(c,d)
Dest(c,k) == IF k=0 THEN Genesis ELSE After[W[c][k]][k]
EF(c) == Family[c][Tail[c]]
CF(d) == Family[Owner[d]][Cap[d]]

\* Local provenance of a winning log. An inherited entry is a copy from a
\* prior term with its entire prefix. Each proposal appends a fresh slot.
Shape == \A c \in E :
    /\ Term[c] \in Nat /\ Term[c]>0 /\ Order[c] \in Nat
    /\ Tail[c] \in Nat /\ Tip[c] \in Nat /\ Tail[c]<=Tip[c]
Born == \A c \in E : \A i \in (Tail[c]+1)..Tip[c] : W[c][i]=c
Copied == \A c \in E : \A i \in 1..Tail[c] :
    LET a == W[c][i] IN /\ a \in E /\ Term[a]<Term[c] /\ Tail[a]<i /\ Same(c,a,i)
Endpoints == \A d \in D :
    /\ Owner[d] \in E /\ Pos[d] \in Nat /\ Cap[d] \in Nat
    /\ Tail[Owner[d]] < Pos[d] /\ Pos[d] <= Cap[d] /\ Cap[d] <= Tip[Owner[d]]

\* Previous is the index of the penultimate configuration entry at k
\* (zero for genesis). The latest family includes the successor voter set
\* of both the most recent configuration and its immediate predecessor.
\* See Configuration.tla for the two actual transition forms.
Families == \A c \in E : \A k \in 0..Tip[c] :
    /\ Previous[c][k] \in 0..k
    /\ \A i \in Previous[c][k]..k : Dest(c,i) \in Family[c][k]
    /\ \A s \in Family[c][k] : IsFiniteSet(s)
\* Only one outstanding configuration entry. At a campaign, the previous
\* configuration was already covered by a direct commit in the inherited
\* prefix. At an advance to Pos the previous configuration was committed
\* strictly before Pos (old commit < Pos). No bound on number of changes.
ElectionGate == \A c \in E :
    Previous[c][Tail[c]] > 0 =>
        \E d \in D : InVote(c,d) /\ DT(d)<Term[c] /\ Previous[c][Tail[c]]<=Pos[d]
CommitGate == \A q \in D :
    Previous[Owner[q]][Cap[q]] > 0 =>
        \E d \in D : Has(Owner[q],d) /\ DT(d)<=DT(q) /\
                      Pos[d]<Pos[q] /\ Previous[Owner[q]][Cap[q]]<=Pos[d]

\* Grant is the immutable ballot ledger (one vote per durable term).
Ballots == \A c \in E :
    /\ Quorum(EF(c),Votes[c])
    /\ \A n \in Votes[c] :
          /\ Grant[Term[c]][n]=c
          /\ VT[c][n] \in Nat /\ VI[c][n] \in Nat
          /\ Fresh(Last(c),Tail[c],VT[c][n],VI[c][n])
DurableVotes == \A d \in D : Quorum(CF(d),Acks[d])
\* Per-voter storage contract. An earlier durable ACK cannot disappear
\* before a higher ballot except through a conflicting leader's write.
\* The conflicting leader may itself be in the ballot's term, but it must
\* have won before the ballot. See Retention.tla for this projection.
Media == \A d \in D : \A c \in E : \A n \in Votes[c] \cap Acks[d] :
    DT(d)<Term[c] =>
      \/ Fresh(VT[c][n],VI[c][n],DT(d),Pos[d])
      \/ \E w \in E : DT(d)<=Term[w] /\ Before(w,c) /\ ~Has(w,d)

Gate == /\ Shape /\ Born /\ Endpoints /\ Families
        /\ ElectionGate /\ CommitGate /\ Ballots /\ DurableVotes /\ Media
\* A real campaign need only inherit one locally stored prefix. No
\* individual origin or ancestry proof is supplied by a candidate.
Received == \A c \in E :
    Tail[c]>0 => \E a \in E : Term[a]<Term[c] /\ Same(c,a,Tail[c])
Rules == Gate /\ Copied
LocalRules == Gate /\ Received
Consensus(t) ==
    /\ \A c \in E : Term[c]=t => \A d \in D : DT(d)<t => InVote(c,d)
    /\ \A a,b \in E : Term[a]=t /\ Term[b]=t => a=b
Prior(t) == \A s \in 0..(t-1) : Consensus(s)
Covers(t,k) == \A d \in D : DT(d)<t => Pos[d]<=k
==============================================================================

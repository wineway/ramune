-------------------------------- MODULE Audit --------------------------------
EXTENDS Voters, Json
S == INSTANCE Sequences
\* The same definitions checked by TLAPS are executable on C++ histories.
\* Group membership in these fixtures is limited to the simulator's 5 IDs.
data == JsonDeserialize("audit.json")
ids == 1..5
mask(v) == {i \in ids : (v \div (2^(i-1))) % 2 = 1}
wins == data.elections
cert == data.advances
cs == DOMAIN wins
ds == DOMAIN cert
terms == [c \in cs |-> wins[c].term]
events == [c \in cs |-> wins[c].time]
tips == [c \in cs |-> S!Len(wins[c].log)]
tails == [c \in cs |-> wins[c].tail]
writer(c,i) == CHOOSE a \in cs : terms[a]=wins[c].log[i][1]
authors == [c \in cs |-> [i \in 1..tips[c] |-> writer(c,i)]]
last(c,k) ==
    LET s == {i \in 1..k : wins[c].log[i][2] \in {2,3}} \cup {0}
    IN CHOOSE i \in s : \A j \in s : i>=j
latest == [c \in cs |-> [k \in 0..tips[c] |-> last(c,k)]]
prev == [c \in cs |-> [k \in 0..tips[c] |->
           IF last(c,k)=0 THEN 0 ELSE last(c,last(c,k)-1)]]
sets(c,k) ==
    IF last(c,k)=0 THEN {mask(7)}
    ELSE LET cfg == wins[c].log[last(c,k)]
         IN IF cfg[4]=0 THEN {mask(cfg[3])} ELSE {mask(cfg[3]),mask(cfg[4])}
families == [c \in cs |-> [k \in 0..tips[c] |-> sets(c,k)]]
after(c,k) ==
    IF last(c,k)=0 THEN mask(7)
    ELSE LET cfg == wins[c].log[last(c,k)]
         IN mask(IF cfg[4]=0 THEN cfg[3] ELSE cfg[4])
dest == [c \in cs |-> [k \in 1..tips[c] |-> after(c,k)]]
owners == [d \in ds |-> cert[d].owner]
positions == [d \in ds |-> cert[d].pos]
caps == [d \in ds |-> cert[d].cap]
times == [d \in ds |-> cert[d].time]
acks == [d \in ds |-> mask(cert[d].acks)]
votes == [c \in cs |-> mask(wins[c].votes)]
ledger == [t \in {terms[c] : c \in cs} |-> [n \in ids |->
             CHOOSE c \in cs : terms[c]=t /\ n \in votes[c]]]
vt == [c \in cs |-> [n \in ids |-> wins[c].vt[n]]]
vi == [c \in cs |-> [n \in ids |-> wins[c].vi[n]]]
Rows == data.reads
\* Tuple indexes in captured logs start at one. The symbol for a slot
\* must always denote the same data as the originating leader's slot.
LogContents == \A c \in cs : \A i \in 1..tips[c] :
                  wins[c].log[i]=wins[authors[c][i]].log[i]
C == INSTANCE ConfigurationHistory WITH E<-cs, D<-ds, Term<-terms, Order<-events,
      Tail<-tails, Tip<-tips, W<-authors, Owner<-owners, Pos<-positions,
      Cap<-caps, Genesis<-mask(7), After<-dest, Family<-families,
      Previous<-prev, Votes<-votes, Grant<-ledger, Acks<-acks, VT<-vt, VI<-vi,
      CfgIndex<-latest
R(r) == INSTANCE ReadContract WITH E<-cs, D<-ds, Term<-terms, Order<-events,
      Tail<-tails, Tip<-tips, W<-authors, Owner<-owners, Pos<-positions,
      Cap<-caps, Genesis<-mask(7), After<-dest, Family<-families,
      Previous<-prev, Votes<-votes, Grant<-ledger, Acks<-acks, VT<-vt, VI<-vi,
      q<-r.q, decided<-times, mark<-r.mark, high<-r.high,
      replies<-mask(r.replies), applied<-r.applied
ConfigurationEvidence == C!Recorded
Audit == /\ LogContents /\ C!LocalRules /\ C!Rules
         /\ \A i \in DOMAIN Rows :
              LET r == Rows[i] IN R(r)!Timing /\ R(r)!Ready /\ R(r)!Confirmed
VARIABLE done
Init == done=FALSE
Next == done'=TRUE
==============================================================================

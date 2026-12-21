--------------------------- MODULE ElectionTrace ---------------------------
EXTENDS TraceValues
R == INSTANCE Dispatch
\* Reconstruct both vote sets from delivered replies. A pre-candidate is
\* externally a follower, so role alone does not identify the RPC column.
Column(p) == IF p.pre THEN R!PreCandidate ELSE IF p.role=0 THEN R!Follower ELSE p.role+1
Action(p,r) ==
    IF r.op="M" /\ ~p.blocked THEN R!Route(Column(p),r.input[3],p.term,r.input[4])
    ELSE "none"
Grant(p,r) ==
    LET m == r.input
    IN Action(p,r)="offerVote" /\ UpToDate(p,m)
       /\ (m[4]>p.term \/ p.vote=0 \/ p.vote=m[1])
Changed(p,r) == r.op#"X" /\ (r.term>p.term \/ (Grant(p,r) /\ p.vote=0))
HardVote(p,r) == IF Grant(p,r) THEN r.input[1] ELSE IF r.role=1 THEN r.id ELSE 0

NoElection == [round |-> 0, votes |-> {}]
NewPre(r) == r.op="V" /\ r.status=0
PreReply(p,r,e) ==
    LET m == r.input
    IN Action(p,r)="recordPreVote" /\ m[4]=p.term+1 /\ m[5]=e.round /\ m[8]=p.epoch
Starts(p,r,e) ==
    LET m == r.input
    IN \/ r.op="E" /\ r.status=0
       \/ NewPre(r) /\ Quorum(p,{r.id})
       \/ r.op="M" /\ ~p.blocked /\
          R!Campaign(Column(p),m[3],p.term,m[4],m[5],e.round,m[8],p.epoch,
                     Quorum(p,e.votes \cup {m[1]}))
\* A self-vote counts at the matching successful hard-state callback.
Votes(p,r,e) ==
    IF p.role=1 /\ p.blocked /\ r.op="P" /\ r.status=0 /\ r.completion[3]=0 THEN {r.id}
    ELSE IF Action(p,r)="recordVote" THEN e.votes \cup {r.input[1]}
    ELSE e.votes
Election(p,r,e) ==
    IF r.pre THEN
       IF NewPre(r) THEN [round |-> r.sent[1][5], votes |-> {r.id}]
       ELSE IF PreReply(p,r,e) THEN [e EXCEPT !.votes=@ \cup {r.input[1]}] ELSE e
    ELSE IF r.role=1 /\ ~Starts(p,r,e) THEN [round |-> 0, votes |-> Votes(p,r,e)]
    ELSE NoElection

Routing(p,r,e) ==
    LET a == Action(p,r)
        m == r.input
        t == IF r.op="M" /\ ~p.blocked THEN R!Term(m[3],p.term,m[4]) ELSE p.term
        campaign == Starts(p,r,e)
        follow == t>p.term \/ (a="follow" /\ r.status=0) \/ Grant(p,r)
        pre == IF NewPre(r) THEN TRUE ELSE p.pre /\ ~follow
        win == p.role=1 /\ ~follow /\ Quorum(p,Votes(p,r,e))
    IN /\ (r.pre => r.role=0)
       /\ IF r.op="X" THEN ~r.pre
          ELSE /\ r.term=(IF campaign THEN p.term+1 ELSE t)
               /\ r.pre=(pre /\ ~campaign)
               /\ IF campaign THEN r.role=1 /\ r.blocked
                  ELSE IF follow \/ NewPre(r) THEN r.role=0
                  ELSE IF p.role=1 THEN r.role=(IF win THEN 2 ELSE 1)
                  ELSE IF p.role=0 THEN r.role=0
                  ELSE r.role=2 \/ (r.role=0 /\ r.commit>p.commit /\
                              r.id \notin Mask(p.voters) \cup Mask(p.joint))
       /\ (a="invalid" => r.status=3)
       /\ (a="busy" => r.status=2)
       /\ (a="reject" => \E j \in Sent(r,4) : r.sent[j][2]=m[1])
       /\ (NewPre(r) /\ r.pre => Sent(r,8)#{} /\ r.sent[1][3]=8)
       /\ \A i \in Sent(r,8) :
             /\ r.pre /\ r.sent[i][4]=r.term+1 /\ r.sent[i][8]=r.epoch
             /\ r.sent[i][5]=Election(p,r,e).round
       /\ \A i \in Sent(r,9) :
             /\ a="offerPreVote" /\ m[4]>p.term /\ UpToDate(p,m)
             /\ p.durable=Len(p.log) /\ r.sent[i][2]=m[1]
             /\ r.sent[i][4]=m[4] /\ r.sent[i][5]=m[5] /\ r.sent[i][8]=m[8]
============================================================================

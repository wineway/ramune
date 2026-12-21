----------------------------- MODULE WriteTrace ----------------------------
EXTENDS ElectionTrace
G == INSTANCE WriteGate
\* Pending writes retain only metadata. A disk event produces an exact
\* receipt. Restart drops volatile requests but not late notifications.
EmptyDevice ==
    [pending |-> {}, stored |-> {}, serial |-> 0, gate |-> G!Open,
     active |-> NoTicket, vote |-> 0, reply |-> <<>>]
Exclusive(r) ==
    Issued(r) /\ (r.io.kind#1 \/ r.configIndex \in
                  r.io.key[3]..(r.io.key[3]+r.io.length-1))
Remaining(d,r) ==
    IF r.op="P" THEN {w \in d.pending : w.key#r.completion} ELSE d.pending
Release(d,r) == r.op="P" /\ G!Matches(d.gate,d.active,r.completion)
BeforeSubmit(d,p,r) ==
    IF Release(d,r) THEN G!Open ELSE IF Changed(p,r) THEN G!Draining ELSE d.gate
\* Track the single deferred packet by type, destination, sequence and index.
Packet(m) == <<m[3],m[2],m[5],m[6]>>
Response(p,r) ==
    LET m == r.input
    IN CASE Grant(p,r) -> <<1,m[1],0,0>>
         [] Action(p,r)="follow" /\ m[3]=5 -> <<6,m[1],m[5],0>>
         [] Action(p,r)="follow" /\ m[4]>p.term -> <<4,m[1],m[5],Len(p.log)+1>>
         [] Issued(r) /\ r.io.kind=4 -> <<3,m[1],m[5],m[6]>>
         [] OTHER -> <<>>
Device(d,p,r) ==
    IF r.op="X" THEN [EmptyDevice EXCEPT !.vote=r.vote, !.stored=d.stored]
    ELSE LET gate == IF Exclusive(r) THEN G!Submitted ELSE BeforeSubmit(d,p,r)
         IN [pending |-> Remaining(d,r) \cup (IF Issued(r) THEN {r.io} ELSE {}),
             stored |-> CASE r.op="D" -> d.stored \cup {r.completion}
                          [] r.op="P" -> d.stored \ {r.completion}
                          [] OTHER -> d.stored,
             serial |-> IF Issued(r) THEN r.io.key[2] ELSE d.serial,
             gate |-> gate,
             active |-> IF Exclusive(r) THEN r.io.key
                        ELSE IF Release(d,r) THEN NoTicket ELSE d.active,
             vote |-> IF Changed(p,r) THEN HardVote(p,r) ELSE d.vote,
             reply |-> IF gate=G!Open THEN <<>>
                       ELSE IF p.blocked THEN d.reply ELSE Response(p,r)]

Submission(d,p,r,next) ==
    LET w == r.io
        state == BeforeSubmit(d,p,r)
        count == Cardinality(Remaining(d,r))
    IN /\ (Issued(r) /\ w.kind=0 <=> state=G!Draining /\ count=0)
       /\ IF Issued(r) THEN
             /\ r.op \notin {"X","D"} /\ w.key[1]=p.epoch /\ w.key[2]>d.serial
             /\ w.kind \in 0..4 /\ w.term=r.term /\ w.vote=next.vote
             /\ (w.kind=0 <=> w.key[3]=0)
             /\ (w.kind \in {1,2} <=> w.length>0)
             /\ (w.length>0 => w.key[3]+w.length=Len(r.log)+1)
             /\ IF Exclusive(r) THEN G!MaySubmit(state,count) ELSE state=G!Open
          ELSE w.length=0

\* Only the contiguous prefix can become durable on an ordinary callback,
\* including when later appends have already completed out of order.
Through(p,remaining) ==
    IF remaining={} THEN Len(p.log)
    ELSE (CHOOSE w \in remaining : \A v \in remaining : w.key[3]<=v.key[3]).key[3]-1
Receipt(d,p,r) ==
    LET key == r.completion
    IN CASE r.op="D" ->
               /\ key \notin d.stored
               /\ \E w \in d.pending :
                    /\ w.key=key /\ w.term=r.hard /\ w.vote=r.vote
                    /\ (w.kind=0 => r.media=p.media)
                    /\ (w.kind \in {1,2} => Prefix(r.media,p.log))
                    /\ (w.kind=1 => Prefix(p.media,r.media))
                    /\ (w.kind \in {3,4} => r.base=key[3])
         [] r.op="P" ->
               /\ key \in d.stored
               /\ IF key[1]#p.epoch THEN r.status=3 /\ r.durable=p.durable
                  ELSE /\ r.status=0
                       /\ \E w \in d.pending :
                           /\ w.key=key
                           /\ (w.kind#4 => r.durable=Through(p,Remaining(d,r)))
         [] OTHER -> key=NoTicket

Replies(d,p,r) ==
    LET due == IF Release(d,r) THEN d.reply
               ELSE IF Changed(p,r) \/ Exclusive(r) THEN <<>> ELSE Response(p,r)
    IN /\ (due# <<>> => \E i \in DOMAIN r.sent : Packet(r.sent[i])=due)
       /\ \A i \in Sent(r,1) \cup Sent(r,6) : Packet(r.sent[i])=due
       /\ (Changed(p,r) => r.sent= <<>>)
       /\ (p.blocked /\ ~Release(d,r) /\ r.op#"X" =>
              r.sent= <<>> /\ r.commit=p.commit /\ r.log=p.log /\ r.dispatch= <<0,0>>)

WriteStep(d,p,r,next) ==
    /\ r.epoch=(IF r.op="X" THEN p.epoch+1 ELSE p.epoch)
    /\ (p.blocked /\ r.op \notin {"D","P","X","A","Z"} => r.status=2)
    /\ r.blocked=(next.gate#G!Open)
    /\ (~r.blocked => r.hard=r.term /\ r.vote=next.vote)
    /\ Submission(d,p,r,next) /\ Receipt(d,p,r) /\ Replies(d,p,r)
============================================================================

------------------------------ MODULE Trace ------------------------------
EXTENDS WriteTrace, ChangeTrace, AppendTrace, Json
\* Replay the C++ simulator projection. Reconstruct the voting certificates,
\* durable quorums, read invocation floors and abstract history from raw data.
\* The simulator retains compacted entries for comparison with the oracle.
Rows == ndJsonDeserialize("trace.jsonl")

VARIABLES pc, nodes, history, leaders, ballots, reads, running, retained,
          elections, devices, goals, violations
vars == <<pc,nodes,history,leaders,ballots,reads,running,retained,
          elections,devices,goals,violations>>
Empty == [role |-> 0, term |-> 0, durable |-> 0, commit |-> 0, applied |-> 0,
          snap |-> 0, voters |-> 7, joint |-> 0, hard |-> 0, vote |-> 0,
          base |-> 0, round |-> 0, log |-> <<>>, media |-> <<>>,
          epoch |-> 1, pre |-> FALSE, blocked |-> FALSE, configIndex |-> 0,
          target |-> 0, matches |-> [n \in Nodes |-> 0]]
NoRead == [seq |-> 0, floor |-> 0, barrier |-> 0, replies |-> {}]
Init == /\ pc=0 /\ nodes=[i \in Nodes |-> Empty] /\ history = <<>>
        /\ leaders={} /\ ballots={} /\ reads=[i \in Nodes |-> NoRead]
        /\ running=[i \in Nodes |-> 0]
        /\ retained=[i \in Nodes |-> 0]
        /\ elections=[i \in Nodes |-> NoElection]
        /\ devices=[i \in Nodes |-> EmptyDevice]
        /\ goals=[i \in Nodes |-> 0]
        /\ violations={}

Local(p,r) ==
    /\ r.step=pc+1 /\ r.role \in 0..2
    /\ Prefix(Pref(history,retained[r.id]),r.media)
    /\ r.applied <= r.commit /\ r.commit <= Len(r.log)
    /\ r.snap <= Min(r.durable,r.applied) /\ r.snap <= r.base
    /\ r.durable <= Min(Len(r.media),Len(r.log))
    /\ Pref(r.log,r.durable) = Pref(r.media,r.durable)
    /\ Config(r.log) = <<r.voters,r.joint>>
    /\ \A i \in DOMAIN r.log :
          r.log[i][1] \in 1..r.term /\ At(r.log,i-1)<=At(r.log,i)
    /\ r.hard \in p.hard..r.term
    /\ (r.hard=p.hard /\ p.vote#0 => r.vote=p.vote)
    /\ (r.op#"D" => <<r.hard,r.vote,r.media,r.base>> = <<p.hard,p.vote,p.media,p.base>>)
    /\ (r.op="D" => <<r.log,r.durable,r.applied,r.commit>> = <<p.log,p.durable,p.applied,p.commit>>)
    /\ IF r.op="X"
          THEN /\ r.role=0 /\ r.term=r.hard /\ r.log=r.media
               /\ r.durable=Len(r.log) /\ r.snap=r.base
               /\ r.commit=r.snap /\ r.applied=r.snap
          ELSE /\ r.term>=p.term /\ r.commit>=p.commit /\ r.applied>=p.applied
               /\ r.snap>=p.snap /\ Prefix(Pref(p.log,p.commit),r.log)
    /\ (r.applied>p.applied => r.op \in {"A","X","P"})
    /\ (r.op="A" => r.applied>p.applied /\ r.applied<=p.commit)

Proposal(p,r) ==
    IF r.op="W" THEN
       /\ r.accepted=(r.status=0)
       /\ IF r.accepted THEN /\ p.role=2 /\ r.role=2 /\ p.term=r.term
                             /\ Len(r.commands)>0 /\ r.io.kind=1
                             /\ r.io.key[3]=Len(p.log)+1
                             /\ r.log=p.log \o [i \in DOMAIN r.commands |->
                                     <<p.term,0,0,0,r.commands[i]>>]
          ELSE r.log=p.log
    ELSE ~r.accepted /\ r.commands= <<>>

\* At most one ordered application span may be outstanding per replica.
\* A reset discards the old callback. A restore cannot race the callback.
Delivery(r) ==
    LET prior == running[r.id]
    IN /\ (r.op="A" => prior=r.applied /\ prior>0)
       /\ (r.op="P" /\ r.snap>nodes[r.id].snap /\ r.applied>nodes[r.id].applied
           => prior=0)
       /\ (r.dispatch# <<0,0>> =>
              /\ (prior=0 \/ r.op="A")
              /\ r.dispatch[1]=r.applied+1
              /\ r.dispatch[2] \in r.dispatch[1]..r.commit)
       /\ (r.op \in {"D","X"} => r.dispatch= <<0,0>>)
Dispatched(r) == IF r.dispatch[2]#0 THEN r.dispatch[2]
                 ELSE IF r.op \in {"A","X"} THEN 0 ELSE running[r.id]

\* Every durable ACK and read confirmation must refer to an RPC actually
\* delivered to this peer, not merely a tag or a matching term.
Reply(m) ==
   \E j \in 1..(pc+1) :
      LET recv == Rows[j]
          req == recv.input
      IN /\ recv.op="M" /\ recv.id=m[1]
         /\ req[1]=m[2] /\ req[4]=m[4] /\ req[5]=m[5] /\ m[5]#0
         /\ IF m[3]=3
            THEN /\ req[3] \in {2,7} /\ req[6]+Len(req[9])=m[6]
                 /\ Pref(Rows[recv.origin].log,m[6])=Pref(Rows[pc+1].media,m[6])
            ELSE req[3]=5

Wire(r) ==
    /\ IF r.op="M"
          THEN /\ r.origin \in 1..pc /\ r.input[2]=r.id
               /\ \E i \in DOMAIN Rows[r.origin].sent : Rows[r.origin].sent[i]=r.input
          ELSE r.origin=0
    /\ \A i \in DOMAIN r.sent :
        LET m == r.sent[i] IN
        /\ m[1]=r.id
        /\ IF m[3] \in {8,9} THEN m[4]>r.hard /\ m[5]#0
                             ELSE m[4]=r.hard /\ m[4]=r.term
        /\ (m[3]=0 => r.vote=r.id /\ m[6]=Len(r.media) /\ m[7]=At(r.media,m[6]))
        /\ (m[3]=1 => r.vote=m[2])
        /\ (m[3]=2 => r.role=2 /\ m[6]+Len(m[9])<=Len(r.log)
                          /\ At(r.log,m[6])=m[7]
                          /\ m[9]=SubSeq(r.log,m[6]+1,m[6]+Len(m[9])))
        /\ (m[3]=3 => m[6]<=r.durable)
        /\ (m[3] \in {3,6} => Reply(m))
        /\ (m[3]=7 => m[6]=r.snap /\ m[7]=At(r.log,r.snap))

Leader(p,r) ==
    /\ (r.role=2 => /\ r.vote=r.id /\ r.term=r.hard
                    /\ \A l \in leaders : l[1]=r.term => l[2]=r.id
                    /\ \A i \in DOMAIN history :
                        history[i][1]<r.term => Prefix(Pref(history,i),r.log))
    /\ (r.role=2 /\ p.role#2 =>
        Quorum(r,{i \in Nodes : <<i,r.term,r.id>> \in ballots}))

Direct(p,r) == r.commit>p.commit /\ (p.role=2 \/ r.role=2)
\* At each direct commit, protect every actual copy of the committed
\* prefix. Even a replica that never learned the commit must keep it
\* through writes, publication and any number of whole-group crashes.
Carriers(r) ==
    {i \in Nodes : Prefix(Pref(r.log,r.commit),IF i=r.id THEN r.media ELSE nodes[i].media)}
Protect(p,r) ==
    IF Direct(p,r)
    THEN [n \in Nodes |-> IF n \in Carriers(r) /\ retained[n]<r.commit
                           THEN r.commit ELSE retained[n]]
    ELSE retained
Commit(p,r,h) ==
    LET value == Pref(r.log,r.commit)
        copy == Carriers(r)
        config == IF p.role=2 THEN p ELSE r
    IN /\ Prefix(history,h) /\ Prefix(value,h)
       /\ IF Direct(p,r)
             THEN /\ At(r.log,r.commit)=r.term
                  /\ Quorum(config,copy)
                  \* A removed leader clears match positions on step-down.
                  \* Audit reconstructs its signers from received messages.
                  /\ (r.role=2 => Quorum(config,{n \in copy : r.matches[n]>=r.commit}))
             ELSE h=history

Confirm(p,r,b) ==
    IF Action(p,r)="confirm" /\ r.input[5]=b.seq
    THEN [b EXCEPT !.replies=@ \cup {r.input[1]}] ELSE b
Read(p,r,b) ==
    IF r.op="R" /\ p.round=0 /\ r.round#0
    THEN [seq |-> r.round, floor |-> Len(history), barrier |-> p.commit, replies |-> {r.id}]
    ELSE Confirm(p,r,b)
ReadSafe(p,r,b) ==
    /\ (r.round#0 => /\ b.seq=r.round /\ r.role=2
                     /\ <<p.term,p.voters,p.joint>> = <<r.term,r.voters,r.joint>>)
    /\ (r.success#0 =>
           /\ r.role=2 /\ b.seq=r.success /\ b.barrier=r.read
           /\ r.read>=b.floor /\ r.applied>=r.read /\ Quorum(p,b.replies)
           /\ <<p.term,p.voters,p.joint>> = <<r.term,r.voters,r.joint>>)

Next ==
    /\ pc<Len(Rows)
    /\ LET r == Rows[pc+1]
           p == nodes[r.id]
           h == IF r.commit>Len(history) THEN Pref(r.log,r.commit) ELSE history
           b == Read(p,r,reads[r.id])
           d == devices[r.id]
           next == Device(d,p,r)
           checks == [replica |-> Local(p,r), proposal |-> Proposal(p,r),
                      application |-> Delivery(r), wire |-> Wire(r), leader |-> Leader(p,r),
                      commit |-> Commit(p,r,h), read |-> ReadSafe(p,r,b),
                      election |-> Routing(p,r,elections[r.id]),
                      barrier |-> WriteStep(d,p,r,next), membership |-> ChangeStep(p,r,goals[r.id]),
                      append |-> AppendStep(p,r)]
       IN /\ violations'={name \in DOMAIN checks : ~checks[name]}
          /\ goals'=[goals EXCEPT ![r.id]=IF r.target=0 THEN 0 ELSE Goal(p,r,@)]
          /\ devices'=[devices EXCEPT ![r.id]=next]
          /\ elections'=[elections EXCEPT ![r.id]=Election(p,r,@)]
          /\ retained'=Protect(p,r)
          /\ running'=[running EXCEPT ![r.id]=Dispatched(r)]
          /\ pc'=pc+1
          /\ history'=h
          /\ leaders'=IF r.role=2 THEN leaders \cup {<<r.term,r.id>>} ELSE leaders
          /\ ballots'=IF r.vote#0 THEN ballots \cup {<<r.id,r.hard,r.vote>>} ELSE ballots
          /\ nodes'=[nodes EXCEPT ![r.id]=r]
          /\ reads'=[reads EXCEPT ![r.id]=IF r.round=0 THEN NoRead ELSE b]

Spec == Init /\ [][Next]_vars
Conforms == violations={}
============================================================================

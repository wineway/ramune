----------------------------- MODULE AsyncRaft ----------------------------
EXTENDS Naturals, Sequences, FiniteSets
CONSTANTS Nodes, Initial, Target, Values, MaxTerm, MaxIndex, Features
ASSUME /\ Initial \subseteq Nodes /\ Target \subseteq Nodes
       /\ Initial # {} /\ Target # {} /\ 0 \notin Nodes
       /\ Values \cap {"joint", "final"} = {}
\* The channel is abstracted at successful delivery. A grant or durable
\* reply may be retained at the sender across the receiver's restart.
\* The device is refined separately in Disk.tla.
VARIABLES term, vote, role, log, disk, votes, matched, commit, applied, snap,
          elected, history, read
vars == <<term, vote, role, log, disk, votes, matched, commit, applied, snap,
          elected, history, read>>
Zeros == [i \in Nodes |-> 0]
Idle == [owner |-> 0, barrier |-> 0, floor |-> 0, replies |-> {}]
Min(a,b) == IF a < b THEN a ELSE b
Max(a,b) == IF a > b THEN a ELSE b
Pref(s,n) == SubSeq(s,1,n)
Prefix(s,t) == Len(s) <= Len(t) /\ s = Pref(t,Len(s))
Last(s) == IF s = <<>> THEN 0 ELSE s[Len(s)].term
Fresh(s,t) == Last(s) > Last(t) \/ (Last(s) = Last(t) /\ Len(s) >= Len(t))
Has(s,x) == \E k \in DOMAIN s : s[k].value = x
Config(s) == IF Has(s,"final") THEN {Target}
             ELSE IF Has(s,"joint") THEN {Initial, Target} ELSE {Initial}
Quorum(s, group) == \A c \in Config(s) :
                       2 * Cardinality(c \cap group) > Cardinality(c)
Voter(i) == i \in UNION Config(log[i])
PendingFinal(i) == /\ i \in Initial /\ Has(log[i],"final")
                   /\ ~Has(Pref(log[i],commit[i]),"final")
Ready(i) == commit[i] > 0 /\ log[i][commit[i]].term = term[i]
Init == /\ term = Zeros /\ vote = Zeros /\ commit = Zeros
        /\ role = [i \in Nodes |-> "f"]
        /\ log = [i \in Nodes |-> <<>>] /\ disk = Zeros
        /\ votes = [i \in Nodes |-> {}]
        /\ matched = [i \in Nodes |-> Zeros]
        /\ applied = Zeros /\ snap = Zeros /\ elected = {}
        /\ history = <<>> /\ read = Idle

\* A cut after a common, committed entry and before the first change.
\* The later election can race either configuration entry and any crash.
Seed ==
    LET first == <<[term |-> 1, value |-> "x"]>>
    IN /\ term = [i \in Nodes |-> 1] /\ vote = [i \in Nodes |-> 1]
       /\ role = [i \in Nodes |-> IF i=1 THEN "l" ELSE "f"]
       /\ log = [i \in Nodes |-> first] /\ disk = [i \in Nodes |-> 1]
       /\ votes = [i \in Nodes |-> {}]
       /\ matched = [i \in Nodes |-> Zeros]
       /\ applied = Zeros /\ snap = Zeros /\ elected = {<<1,1>>}
       /\ commit = [i \in Nodes |-> 1]
       /\ history = first /\ read = Idle

\* A removed author holds the only final entry after a power failure.
\* The new members' logs contain the committed joint entry.
Retire ==
    LET both == <<[term |-> 1, value |-> "x"],[term |-> 1, value |-> "joint"]>>
        full == Append(both,[term |-> 1, value |-> "final"])
    IN /\ term = [i \in Nodes |-> 1] /\ vote = [i \in Nodes |-> 1]
       /\ role = [i \in Nodes |-> "f"]
       /\ log = [i \in Nodes |-> IF i=1 THEN full ELSE both]
       /\ disk = [i \in Nodes |-> Len(log[i])]
       /\ votes = [i \in Nodes |-> {}]
       /\ matched = [i \in Nodes |-> Zeros]
       /\ applied = Zeros /\ snap = Zeros /\ elected = {<<1,1>>}
       /\ commit = Zeros /\ history = both /\ read = Idle

\* Election and vote actions include the hard-state persistence barrier.
Campaign(i) ==
    /\ (Voter(i) \/ PendingFinal(i)) /\ role[i] # "l" /\ term[i] < MaxTerm
    /\ disk[i] = Len(log[i])
    /\ term' = [term EXCEPT ![i] = @+1]
    /\ vote' = [vote EXCEPT ![i] = i]
    /\ votes' = [votes EXCEPT ![i] = {i}]
    /\ role' = [role EXCEPT ![i] = "c"]
    /\ UNCHANGED <<log,disk,matched,commit,applied,snap,elected,history,read>>

Advance(i,j) ==
    /\ term[i] > term[j] /\ disk[j] = Len(log[j])
    /\ term' = [term EXCEPT ![j] = term[i]]
    /\ vote' = [vote EXCEPT ![j] = 0]
    /\ votes' = [votes EXCEPT ![j] = {}]
    /\ role' = [role EXCEPT ![j] = "f"]
    /\ matched' = [matched EXCEPT ![j] = Zeros]
    /\ read' = IF read.owner = j THEN Idle ELSE read
    /\ UNCHANGED <<log,disk,commit,applied,snap,elected,history>>

Vote(i,j) ==
    /\ role[i] = "c" /\ term[i] = term[j] /\ vote[j] \in {0,i}
    /\ j \in UNION Config(log[i]) /\ Fresh(log[i],log[j])
    /\ disk[j] = Len(log[j])
    /\ vote' = [vote EXCEPT ![j] = i]
    /\ votes' = [votes EXCEPT ![i] = @ \cup {j}]
    /\ UNCHANGED <<term,role,log,disk,matched,commit,applied,snap,elected,history,read>>

Win(i) ==
    /\ role[i] = "c" /\ Quorum(log[i],votes[i])
    /\ role' = [role EXCEPT ![i] = "l"]
    /\ votes' = [votes EXCEPT ![i] = {}]
    /\ elected' = elected \cup {<<term[i],i>>}
    /\ UNCHANGED <<term,vote,log,disk,matched,commit,applied,snap,history,read>>

Propose(i,v) ==
    /\ role[i] = "l" /\ Len(log[i]) < MaxIndex
    \* Values includes the abstract entry for a winner's no-op.
    /\ (Voter(i) \/ (PendingFinal(i) /\ Last(log[i]) < term[i] /\ v \in Values))
    /\ \/ v \in Values
       \* Only the preceding configuration must be committed. Later
       \* ordinary entries must be durable but can still lack a quorum.
       \/ /\ "members" \in Features /\ Ready(i)
          /\ disk[i] = Len(log[i])
          /\ \/ v = "joint" /\ ~Has(log[i],"joint")
             \/ v = "final" /\ Has(Pref(log[i],commit[i]),"joint")
                            /\ ~Has(log[i],"final")
    /\ log' = [log EXCEPT ![i] = Append(@,[term |-> term[i],value |-> v])]
    /\ read' = IF v \notin Values /\ read.owner = i THEN Idle ELSE read
    /\ UNCHANGED <<term,vote,role,disk,votes,matched,commit,applied,snap,elected,history>>

\* Message loss and failed probes stutter. Install a prefix, retaining any
\* matching suffix. Conflict truncation must preserve the committed prefix.
Replicate(i,j,k) ==
    LET x == Pref(log[i],k)
        same == {p \in 0..Min(k,Len(log[j])) : Pref(x,p) = Pref(log[j],p)}
        common == CHOOSE p \in same : \A q \in same : p >= q
    IN /\ role[i] = "l" /\ role[j] # "l" /\ term[i] = term[j]
       /\ k \in 1..Len(log[i]) /\ ~Prefix(x,log[j]) /\ common >= commit[j]
       /\ log' = [log EXCEPT ![j] = x]
       /\ disk' = [disk EXCEPT ![j] = Min(@,common)]
       /\ role' = [role EXCEPT ![j] = "f"]
       /\ votes' = [votes EXCEPT ![j] = {}]
       /\ UNCHANGED <<term,vote,matched,commit,applied,snap,elected,history,read>>

Persist(i) ==
    /\ disk[i] < Len(log[i])
    /\ disk' = [disk EXCEPT ![i] = @+1]
    /\ UNCHANGED <<term,vote,role,log,votes,matched,commit,applied,snap,elected,history,read>>

Ack(i,j) ==
    /\ role[i] = "l" /\ term[i] = term[j]
    /\ \E k \in (matched[i][j]+1)..Min(disk[j],Len(log[i])) :
        /\ Pref(log[i],k) = Pref(log[j],k)
        /\ matched' = [matched EXCEPT ![i][j] = k]
    /\ UNCHANGED <<term,vote,role,log,disk,votes,commit,applied,snap,elected,history,read>>

Durable(i,k) == {j \in Nodes : (IF i = j THEN disk[i] ELSE matched[i][j]) >= k}
Commit(i,k) ==
    /\ role[i] = "l" /\ k > commit[i] /\ log[i][k].term = term[i]
    /\ Quorum(log[i],Durable(i,k))
    /\ commit' = [commit EXCEPT ![i] = k]
    /\ history' = IF k > Len(history) THEN Pref(log[i], k) ELSE history
    /\ role' = IF Voter(i) THEN role ELSE [role EXCEPT ![i] = "f"]
    /\ UNCHANGED <<term,vote,log,disk,votes,matched,applied,snap,elected,read>>

Learn(i,j) ==
    LET k == Min(commit[i],disk[j])
    IN /\ role[i] = "l" /\ term[i] = term[j] /\ k > commit[j]
       /\ Pref(log[i],k) = Pref(log[j],k)
       /\ commit' = [commit EXCEPT ![j] = k]
       /\ UNCHANGED <<term,vote,role,log,disk,votes,matched,applied,snap,elected,history,read>>

Apply(i) ==
    /\ applied[i] < commit[i] /\ applied' = [applied EXCEPT ![i] = commit[i]]
    /\ UNCHANGED <<term,vote,role,log,disk,votes,matched,commit,snap,elected,history,read>>

Checkpoint(i) ==
    /\ snap[i] < Min(disk[i],applied[i])
    /\ snap' = [snap EXCEPT ![i] = Min(disk[i],applied[i])]
    /\ UNCHANGED <<term,vote,role,log,disk,votes,matched,commit,applied,elected,history,read>>

Restart(crashed) ==
    /\ log' = [i \in Nodes |-> IF i \in crashed THEN Pref(log[i],disk[i]) ELSE log[i]]
    /\ role' = [i \in Nodes |-> IF i \in crashed THEN "f" ELSE role[i]]
    /\ votes' = [i \in Nodes |-> IF i \in crashed THEN {} ELSE votes[i]]
    /\ matched' = [i \in Nodes |-> IF i \in crashed THEN Zeros ELSE matched[i]]
    /\ commit' = [i \in Nodes |-> IF i \in crashed THEN snap[i] ELSE commit[i]]
    /\ applied' = [i \in Nodes |-> IF i \in crashed THEN snap[i] ELSE applied[i]]
    /\ read' = IF read.owner \in crashed THEN Idle ELSE read
    /\ UNCHANGED <<term,vote,disk,snap,elected,history>>

Read(i) ==
    /\ role[i] = "l" /\ Ready(i) /\ Voter(i) /\ read = Idle
    /\ read' = [owner |-> i, barrier |-> commit[i], floor |-> Len(history), replies |-> {i}]
    /\ UNCHANGED <<term,vote,role,log,disk,votes,matched,commit,applied,snap,elected,history>>

ReadAck(j) ==
    /\ read.owner # 0 /\ term[read.owner] = term[j]
    /\ read' = [read EXCEPT !.replies = @ \cup {j}]
    /\ UNCHANGED <<term,vote,role,log,disk,votes,matched,commit,applied,snap,elected,history>>

ReadDone ==
    /\ read.owner # 0 /\ Quorum(log[read.owner],read.replies)
    /\ applied[read.owner] >= read.barrier
    /\ read' = Idle
    /\ UNCHANGED <<term,vote,role,log,disk,votes,matched,commit,applied,snap,elected,history>>

Next == \/ Restart(Nodes)
        \/ "read" \in Features /\ ReadDone
        \/ \E i \in Nodes :
             \/ Campaign(i) \/ Win(i) \/ Persist(i) \/ Restart({i})
             \/ "apply" \in Features /\ Apply(i)
             \/ "snap" \in Features /\ Checkpoint(i)
             \/ "read" \in Features /\ (Read(i) \/ ReadAck(i))
             \/ \E v \in Values \cup {"joint","final"} : Propose(i,v)
             \/ \E k \in 1..Len(log[i]) : Commit(i,k)
             \/ \E j \in Nodes \ {i} :
                 \/ Advance(i,j) \/ Vote(i,j) \/ Ack(i,j)
                 \/ "learn" \in Features /\ Learn(i,j)
                 \/ \E k \in 1..Len(log[i]) : Replicate(i,j,k)
Spec == Init /\ [][Next]_vars
ElectionSafety == \A a,b \in elected : a[1] = b[1] => a[2] = b[2]
LogMatching == \A i,j \in Nodes : \A k \in 1..Min(Len(log[i]),Len(log[j])) :
    log[i][k].term = log[j][k].term => Pref(log[i],k) = Pref(log[j],k)
Safety == \A i \in Nodes :
    /\ snap[i] <= Min(disk[i],applied[i]) /\ applied[i] <= commit[i]
    /\ commit[i] <= Len(log[i]) /\ disk[i] <= Len(log[i])
    /\ Prefix(Pref(log[i],commit[i]),history)
    /\ (role[i] = "l" => \A k \in DOMAIN history :
        history[k].term < term[i] => Prefix(Pref(history,k),log[i]))
ReadSafety == read.owner = 0 \/
    (Quorum(log[read.owner],read.replies) /\ applied[read.owner] >= read.barrier
      => /\ read.barrier >= read.floor
         /\ Prefix(Pref(history,read.floor),Pref(log[read.owner],applied[read.owner])))
\* Check the configuration of the committed prefix, even while a newer
\* configuration is being proposed or a simultaneous power loss occurs.
Recoverable == Quorum(history, {i \in Nodes :
    Len(history) <= disk[i] /\ Prefix(history,log[i])})
=============================================================================

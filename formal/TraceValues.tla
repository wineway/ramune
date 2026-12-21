---------------------------- MODULE TraceValues ----------------------------
EXTENDS Naturals, Sequences, FiniteSets
Nodes == 1..5
Mask(v) == {i \in Nodes : (v \div (2^(i-1))) % 2 = 1}
Majority(v,S) == 2*Cardinality(Mask(v) \cap S) > Cardinality(Mask(v))
Quorum(p,S) == Majority(p.voters,S) /\ (p.joint=0 \/ Majority(p.joint,S))
Pref(s,k) == SubSeq(s,1,k)
Prefix(s,t) == Len(s)<=Len(t) /\ s=Pref(t,Len(s))
Min(a,b) == IF a<b THEN a ELSE b
At(s,k) == IF k=0 THEN 0 ELSE s[k][1]
\* Entry positions are term, kind, voters, next voters and payload.
\* RPC positions are from, to, type, term, sequence, index, previous term,
\* leader commit and the append batch.
ConfigIndex(log) ==
    LET cfg == {i \in DOMAIN log : log[i][2] \in {2,3}}
        k == CHOOSE i \in cfg : \A j \in cfg : i>=j
    IN IF cfg={} THEN 0 ELSE k
Config(log) ==
    LET k == ConfigIndex(log)
    IN IF k=0 THEN <<7,0>> ELSE <<log[k][3],log[k][4]>>
NoTicket == <<0,0,0>>
Issued(r) == r.io.key#NoTicket
Sent(r,k) == {j \in DOMAIN r.sent : r.sent[j][3]=k}
UpToDate(p,m) ==
    LET t == At(p.log,Len(p.log))
    IN m[7]>t \/ (m[7]=t /\ m[6]>=Len(p.log))
============================================================================

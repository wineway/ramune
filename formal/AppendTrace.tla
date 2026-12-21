---------------------------- MODULE AppendTrace ----------------------------
EXTENDS ElectionTrace
P == INSTANCE AppendPlan
\* Full log entries let the checker locate the mismatch without trusting
\* the reported write offset. A matching term with different bytes rejects.
First(p,m) ==
    LET bad == {j \in DOMAIN m[9] :
                   m[6]+j>Len(p.log) \/ p.log[m[6]+j]#m[9][j]}
    IN m[6]+(IF bad={} THEN Len(m[9])+1 ELSE CHOOSE j \in bad : \A k \in bad : j<=k)
Writable(p,r,m,first,last) ==
    LET conflict == first<=Len(p.log)
        config == \E j \in DOMAIN m[9] : m[6]+j>=first /\ m[9][j][2] \in {2,3}
    IN /\ (conflict => p.log[first][1]#m[9][first-m[6]][1])
       /\ last<=p.snap+r.capacity /\ last<=Min(p.durable,first-1)+r.window
       /\ (conflict \/ config => p.durable=Len(p.log))
Hint(p,m,a,first) ==
    IF a="compacted" THEN p.snap+1
    ELSE IF m[6]>Len(p.log) THEN Len(p.log)+1
    ELSE IF At(p.log,m[6])=m[7] THEN first
    ELSE IF m[6]<=p.snap THEN m[6]
    ELSE LET run == {i \in (p.snap+1)..m[6] :
                       \A j \in i..m[6] : At(p.log,j)=At(p.log,m[6])}
         IN CHOOSE i \in run : \A j \in run : i<=j
Reject(p,r,m,a,first) ==
    /\ ~Issued(r) /\ r.log=p.log /\ r.durable=p.durable
    /\ IF m[5]=0 THEN r.sent= <<>>
       ELSE /\ Len(r.sent)=1 /\ r.sent[1][2]=m[1] /\ r.sent[1][3]=4
            /\ r.sent[1][5]=m[5] /\ r.sent[1][6]=Hint(p,m,a,first)
            /\ r.sent[1][7]=(IF a="compacted" THEN At(p.log,p.snap) ELSE 0)
ApplyPlan(p,r,m,a,first,last) ==
    /\ Len(r.log)=P!Size(a,Len(p.log),last)
    /\ r.durable=P!Cut(a,first,p.durable)
    /\ IF a="duplicate" THEN r.log=p.log /\ ~Issued(r)
       ELSE /\ r.io.kind=(IF a="replace" THEN 2 ELSE 1)
            /\ r.io.key[3]=first /\ r.io.length=last-first+1
            /\ r.log=Pref(p.log,m[6]) \o m[9]
    /\ IF m[5]#0 /\ last<=r.durable
       THEN /\ Len(r.sent)=1 /\ r.sent[1][2]=m[1] /\ r.sent[1][3]=3
            /\ r.sent[1][5]=m[5] /\ r.sent[1][6]=last
       ELSE r.sent= <<>>

AppendStep(p,r) ==
    LET m == r.input
        receive == Action(p,r)="follow" /\ m[3]=2 /\ m[4]=p.term /\ r.status=0
    IN /\ (Issued(r) /\ r.io.kind \in {1,2} =>
             receive \/ r.accepted \/ (r.role=2 /\ (p.role#2 \/ r.configIndex>p.configIndex)))
       /\ (r.role=2 /\ p.role#2 =>
             r.log=Append(p.log,<<r.term,1,0,0,"">>) /\ r.io.kind=1 /\ r.io.length=1)
       /\ IF ~receive THEN TRUE
          ELSE LET n == Len(p.log)
                   matched == m[6]<=n /\ At(p.log,m[6])=m[7]
                   last == m[6]+Len(m[9])
                   first == First(p,m)
                   ok == first<=last /\ Writable(p,r,m,first,last)
                   a == P!Plan(p.snap,n,m[6],matched,last,first,p.commit,ok)
               IN IF P!Accepted(a) THEN ApplyPlan(p,r,m,a,first,last)
                  ELSE Reject(p,r,m,a,first)
============================================================================

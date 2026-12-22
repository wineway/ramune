---------------------------- MODULE Replication ---------------------------
EXTENDS Naturals, TLAPS
\* One peer and current leadership term T. sequence tags are unique
\* within T. Through binds a tag to the last index of its RPC. Model
\* arbitrary packet loss, retry, cancellation and cumulative responses.
CONSTANTS T, Through
VARIABLES active, sent, replies, matched, evidence
vars == <<active,sent,replies,matched,evidence>>
Init == /\ active={} /\ sent={} /\ replies={} /\ matched=0 /\ evidence={}
Issue(s) == /\ s \notin sent /\ Through[s] \in Nat
            /\ sent'=sent \cup {s} /\ active'=active \cup {s}
            /\ UNCHANGED <<replies,matched,evidence>>
Cancel(x) == /\ active'=active \ x /\ UNCHANGED <<sent,replies,matched,evidence>>
\* The follower has matched the requested prefix. It may have later
\* durable entries which this message must not acknowledge.
Ack(s,durable) == /\ s \in sent /\ Through[s]<=durable
                  /\ replies'=replies \cup {s}
                  /\ evidence'=evidence \cup {k \in 0..durable : k=Through[s]}
                  /\ UNCHANGED <<active,sent,matched>>
Correlated(t,current,live,endpoint,k) == t=current /\ live /\ endpoint=k
AfterAck(old,k) == IF k>old THEN k ELSE old
Outstanding(endpoint,k) == endpoint>k
Receive(t,s,k) ==
    /\ (t=T => s \in replies)
    /\ IF Correlated(t,T,s \in active,Through[s],k)
        THEN /\ matched'=AfterAck(matched,k)
             /\ active'={x \in active : Outstanding(Through[x],k)}
        ELSE UNCHANGED <<matched,active>>
    /\ UNCHANGED <<sent,replies,evidence>>
Next == \/ \E s \in Nat : Issue(s)
        \/ \E x \in SUBSET active : Cancel(x)
        \/ \E s,d \in Nat : Ack(s,d)
        \/ \E t,s,k \in Nat : Receive(t,s,k)
Spec == Init /\ [][Next]_vars
Evidence(k) == k \in evidence
Inv == /\ matched \in Nat /\ (matched=0 \/ Evidence(matched))
       /\ active \subseteq sent /\ sent \subseteq Nat
       /\ \A s \in sent : Through[s] \in Nat
       /\ \A s \in replies : s \in sent /\ Through[s] \in evidence

THEOREM Step ==
    ASSUME Inv, Next PROVE Inv'
<1>1. CASE \E s \in Nat : Issue(s)
    <2>1. PICK s \in Nat : Issue(s) BY <1>1
    <2> QED BY <2>1, SMT DEF Inv, Issue, Evidence
<1>2. CASE \E x \in SUBSET active : Cancel(x)
    <2>1. PICK x \in SUBSET active : Cancel(x) BY <1>2
    <2> QED BY <2>1, SMT DEF Inv, Cancel, Evidence
<1>3. CASE \E s,d \in Nat : Ack(s,d)
    <2>1. PICK s,d \in Nat : Ack(s,d) BY <1>3
    <2> QED BY <2>1, SMT DEF Inv, Ack, Evidence
<1>4. CASE \E t,s,k \in Nat : Receive(t,s,k)
    <2>1. PICK t,s,k \in Nat : Receive(t,s,k) BY <1>4
    <2>2. t=T /\ k=Through[s] => Evidence(k) BY <2>1, SMT DEF Inv, Receive, Evidence
    <2>3. active' \subseteq active BY <2>1, SMT DEF Receive
    <2>4. matched'=matched \/ (matched'=k /\ Evidence(k))
        BY <2>1,<2>2, SMT DEF Receive, Correlated, AfterAck
    <2>5. UNCHANGED <<sent,replies,evidence>> BY <2>1 DEF Receive
    <2> QED BY <2>1,<2>3,<2>4,<2>5, SMT DEF Inv, Evidence
<1> QED BY <1>1,<1>2,<1>3,<1>4 DEF Next

THEOREM CumulativeMatch ==
    Spec => [](matched=0 \/ Evidence(matched))
<1>1. Init => Inv BY SMT DEF Init, Inv
<1>2. Inv /\ [Next]_vars => Inv' BY Step DEF vars, Inv, Evidence
<1>3. Inv => matched=0 \/ Evidence(matched) BY DEF Inv
<1> QED BY <1>1,<1>2,<1>3,PTL DEF Spec

\* This is the three-voter branch of core::advance_commit. a is the
\* leader's contiguous durable index. b and c are follower ACK frontiers.
Min(a,b) == IF a<b THEN a ELSE b
Max(a,b) == IF a>b THEN a ELSE b
Median(a,b,c) == Max(Min(a,b),Min(Max(a,b),c))
Two(a,b,c,k) == (a>=k /\ b>=k) \/ (a>=k /\ c>=k) \/ (b>=k /\ c>=k)
THEOREM Threshold ==
    ASSUME NEW a \in Nat, NEW b \in Nat, NEW c \in Nat, NEW k \in Nat
    PROVE  Median(a,b,c)>=k <=> Two(a,b,c,k)
    BY SMT DEF Min, Max, Median, Two
THEOREM RemoteOnly ==
    ASSUME NEW a \in Nat, NEW b \in Nat, NEW c \in Nat, NEW k \in Nat, a<k
    PROVE  Median(a,b,c)>=k <=> (b>=k /\ c>=k)
    BY Threshold, SMT DEF Two
THEOREM JointThreshold ==
    ASSUME NEW old \in Nat, NEW next \in Nat, NEW k \in Nat
    PROVE  Min(old,next)>=k <=> (old>=k /\ next>=k)
    BY SMT DEF Min
==============================================================================

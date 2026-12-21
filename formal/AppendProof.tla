---------------------------- MODULE AppendProof ----------------------------
EXTENDS Transfer
P == INSTANCE AppendPlan

\* Before any mutation the plan must preserve both the committed prefix
\* and the durable prefix outside a conflicting suffix. Replacement runs
\* exclusively, so the entire old image must already be durable.
THEOREM PlanBounds ==
    ASSUME NEW n \in Nat, NEW base \in 0..n, NEW p \in Nat, NEW matched \in BOOLEAN,
           NEW last \in Nat, NEW first \in (p+1)..(n+1), first<=last+1,
           NEW commit \in 0..n, NEW durable \in 0..n, NEW writable \in BOOLEAN,
           first<=n /\ writable => durable=n,
           NEW a, a=P!Plan(base,n,p,matched,last,first,commit,writable), P!Accepted(a)
    PROVE /\ base<=p /\ p<=n /\ matched
          /\ P!Size(a,n,last)>=commit
          /\ P!Cut(a,first,durable) \in 0..durable
          /\ (a="duplicate" => first=last+1 /\ last<=n /\ P!Size(a,n,last)=n)
          /\ (a="extend" => first=n+1 /\ first<=last /\ writable)
          /\ (a="replace" => commit<first /\ first<=n /\ first<=last /\
                                P!Cut(a,first,durable)=first-1 /\ writable)
    BY SMT DEF P!Plan, P!Cut, P!Size, P!Accepted

\* The scan compares only the overlap after the previous index. Its
\* successes imply a common origin for the entire prefix up to first-1.
Scanned(s,c,p,first) ==
    /\ Match(s,p,c)
    /\ \A j \in (p+1)..(first-1) : Term[s[j]]=Term[W[c][j]]
AppliedPlan(s,t,c,first,last) ==
    IF first>last THEN t=s
    ELSE /\ \A i \in 1..(first-1) : t[i]=s[i]
         /\ \A i \in first..last : t[i]=W[c][i]

THEOREM ApplyPreserves ==
    ASSUME LocalRules, NEW a \in E, NEW c \in E, NEW s, NEW t, NEW n \in Nat,
           Stored(s,n,a), NEW p \in 0..n, NEW last \in p..Tip[c],
           NEW first \in (p+1)..(n+1), first<=last+1, Scanned(s,c,p,first),
           NEW commit \in 0..n, NEW base \in 0..n, NEW writable \in BOOLEAN,
           P!Accepted(P!Plan(base,n,p,TRUE,last,first,commit,writable)),
           AppliedPlan(s,t,c,first,last)
    PROVE /\ Stored(t,last,c)
          /\ \A j \in 1..commit : t[j]=s[j]
          /\ (first>last => Stored(t,n,a))
<1>1. Shape BY DEF LocalRules, Gate
<1>2. first-1 \in 0..n /\ first-1<=Tip[c] /\ Match(s,first-1,c)
    BY <1>1, SMT DEF Shape, Match, Scanned
<1>3. Stored(s,first-1,c) BY <1>2, MatchingBase
<1>4. Merge(s,t,p,last,c)
    BY <1>1,<1>3, SMT DEF Shape, Stored, Merge, AppliedPlan
<1>5. Stored(t,last,c) BY <1>4, AppendPreserves DEF Scanned
<1>6. first>last \/ first>commit BY SMT DEF P!Accepted, P!Plan
<1> QED BY <1>5,<1>6, SMT DEF AppliedPlan, Stored
============================================================================

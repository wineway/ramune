------------------------------- MODULE Round --------------------------------
EXTENDS Naturals, TLAPS
\* One voter, one arbitrary higher ballot term H and one fresh read key
\* (T,K). Persist can occur before a crash with no callback. emit requires
\* the persisted fields. A cancelled key cannot be allocated again.
CONSTANTS T, H, K
Params == T \in Nat /\ H \in Nat /\ H>T /\ K \in Nat /\ K>0
VARIABLES stable, choice, pending, proposed, grants, phase, opposed, sent, counted
vars == <<stable,choice,pending,proposed,grants,phase,opposed,sent,counted>>
Init == /\ stable=0 /\ choice=0 /\ pending=0 /\ proposed=0
        /\ grants={} /\ phase=0 /\ opposed=FALSE /\ sent=FALSE /\ counted=FALSE
        /\ sent \in BOOLEAN /\ opposed \in BOOLEAN /\ counted \in BOOLEAN
Prepare(t,v) == /\ t>stable \/ (t=stable /\ (choice=0 \/ choice=v))
                /\ pending'=t /\ proposed'=v
                /\ UNCHANGED <<stable,choice,grants,phase,opposed,sent,counted>>
Persist == /\ stable'=pending /\ choice'=proposed
           /\ UNCHANGED <<pending,proposed,grants,phase,opposed,sent,counted>>
Crash == /\ pending'=stable /\ proposed'=choice
         /\ UNCHANGED <<stable,choice,grants,phase,opposed,sent,counted>>
Emit == /\ stable=H /\ choice#0 /\ grants'=grants \cup {choice}
        /\ UNCHANGED <<stable,choice,pending,proposed,phase,opposed,sent,counted>>
Begin == /\ phase=0 /\ phase'=1 /\ opposed'=(grants#{})
         /\ UNCHANGED <<stable,choice,pending,proposed,grants,sent,counted>>
Answer(t,k) ==
    /\ stable=t /\ (t=T /\ k=K => phase#0)
    /\ sent'=(sent \/ (t=T /\ k=K))
    /\ UNCHANGED <<stable,choice,pending,proposed,grants,phase,opposed,counted>>
\* Delayed responses can arrive in any order. Only a matching term and
\* round count, and only if the peer actually answered a probe for the key.
Counts(live,epoch,key,t,k) == live /\ t=epoch /\ k=key
Receive(t,k) ==
    /\ (t=T /\ k=K => sent)
    /\ counted'=(counted \/ Counts(phase=1,T,K,t,k))
    /\ UNCHANGED <<stable,choice,pending,proposed,grants,phase,opposed,sent>>
Invalidate == /\ phase=1 /\ phase'=2 /\ counted'=FALSE /\ counted' \in BOOLEAN
              /\ UNCHANGED <<stable,choice,pending,proposed,grants,opposed,sent>>
Next == \/ Emit \/ Persist \/ Crash \/ Begin \/ Invalidate
        \/ \E t,k \in Nat : Prepare(t,k) \/ Answer(t,k) \/ Receive(t,k)
Spec == Init /\ [][Next]_vars
OneVote == \A a,b \in grants : a=b
FreshReply == counted => ~opposed /\ sent /\ phase=1
Inv == /\ OneVote /\ FreshReply
       /\ phase \in 0..2 /\ sent \in BOOLEAN /\ opposed \in BOOLEAN /\ counted \in BOOLEAN
       /\ stable \in Nat /\ pending \in Nat /\ stable<=pending
       /\ (stable=pending /\ choice#0 => proposed=choice)
       /\ (grants#{} => stable>=H /\ (stable=H => choice#0 /\ grants={choice}))
       /\ (opposed => stable>=H) /\ (sent => phase#0 /\ ~opposed)

THEOREM LedgerStep ==
    ASSUME Params, Inv, Next PROVE Inv'
<1>1. CASE Emit BY <1>1, SMT DEF Emit, Inv, OneVote, FreshReply, Params
<1>2. CASE Persist BY <1>2, SMT DEF Persist, Inv, OneVote, FreshReply, Params
<1>3. CASE Crash BY <1>3, SMT DEF Crash, Inv, OneVote, FreshReply, Params
<1>4. CASE Begin BY <1>4, SMT DEF Begin, Inv, OneVote, FreshReply, Params
<1>5. CASE Invalidate BY <1>5, SMT DEF Invalidate, Inv, OneVote, FreshReply, Params
<1>6. CASE \E t,k \in Nat : Prepare(t,k) \/ Answer(t,k) \/ Receive(t,k)
    <2>1. PICK t,k \in Nat : Prepare(t,k) \/ Answer(t,k) \/ Receive(t,k) BY <1>6
    <2>2. CASE Prepare(t,k) BY <2>1,<2>2, SMT DEF Prepare, Inv, OneVote, FreshReply, Params
    <2>3. CASE Answer(t,k) BY <2>1,<2>3, SMT DEF Answer, Inv, OneVote, FreshReply, Params
    <2>4. CASE Receive(t,k) BY <2>1,<2>4, SMT DEF Receive, Counts, Inv, OneVote, FreshReply, Params
    <2> QED BY <2>1,<2>2,<2>3,<2>4
<1> QED BY <1>1,<1>2,<1>3,<1>4,<1>5,<1>6 DEF Next

THEOREM BallotAndProbeSafety ==
    ASSUME Params PROVE Spec => [](OneVote /\ FreshReply)
<1>1. Init => Inv BY SMT DEF Init, Inv, OneVote, FreshReply
<1>2. Inv /\ [Next]_vars => Inv' BY LedgerStep DEF Inv, vars, OneVote, FreshReply
<1>3. Inv => OneVote /\ FreshReply BY DEF Inv
<1> QED BY <1>1,<1>2,<1>3, PTL DEF Spec
==============================================================================

---------------------------- MODULE BarrierProof ----------------------------
EXTENDS Barrier, TLAPS
\* Hide queue length, tickets, deferred reply and the failure fence.
\* The read key K is only tested for equality in Round. Name the watched
\* key 1. Unrelated confirmations and grants in other terms stutter.
R == INSTANCE Round WITH K <- 1

THEOREM TicketDiscipline ==
    ASSUME Inv, NEW id, NEW ok \in BOOLEAN, Complete(id,ok)
    PROVE /\ (mode#Submitted \/ id#serial => UNCHANGED vars)
          /\ (mode=Submitted /\ id=serial /\ ~ok => failed' /\ UNCHANGED observer)
          /\ (mode=Submitted /\ mode'=Open =>
                ok /\ id=serial /\ id=saved /\ busy=0 /\
                pending=stable /\ proposed=choice /\ owed'=Quiet)
    BY SMT DEF Inv, Complete, Matches, Release, Fence, vars, device, hard, observer, Record,
               Open, Submitted, Quiet

THEOREM Response ==
    ASSUME Params, sent \in BOOLEAN, NEW r, Record(r), UNCHANGED hard, pending=stable, proposed=choice,
           r=Grant => proposed#0, r=Confirm => pending=T /\ phase#0
    PROVE [R!Next]_R!vars
<1>1. CASE r=Grant /\ pending=H
    <2>1. R!Emit BY <1>1, SMT DEF R!Emit, Record, hard, Grant, Confirm
    <2> QED BY <2>1 DEF R!Next
<1>2. CASE r=Confirm
    <2>1. R!Answer(T,1) BY <1>2, SMT DEF R!Answer, Record, hard, Grant, Confirm
    <2>2. T \in Nat => R!Next BY <2>1 DEF R!Next
    <2> QED BY <2>2 DEF Params
<1>3. CASE ~(r=Grant /\ pending=H) /\ r#Confirm
    <2>1. UNCHANGED R!vars BY <1>3, SMT DEF R!vars, Record, hard
    <2> QED BY <2>1
<1> QED BY <1>1,<1>2,<1>3

THEOREM Callback ==
    ASSUME Params, Inv, NEW id, NEW ok \in BOOLEAN, Complete(id,ok)
    PROVE Inv' /\ [R!Next]_R!vars
<1>1. CASE mode#Submitted \/ id#serial
    <2>1. UNCHANGED vars BY <1>1, TicketDiscipline
    <2> QED BY <2>1 DEF vars, Inv, device, hard, observer, R!vars
<1>2. CASE mode=Submitted /\ id=serial /\ ~ok
    <2>1. Fence BY <1>2 DEF Complete, Matches
    <2>2. Inv' /\ UNCHANGED R!vars BY <2>1, SMT DEF Inv, Fence, hard, observer, R!vars
    <2> QED BY <2>2
<1>3. CASE mode=Submitted /\ id=serial /\ ok
    <2>1. Release /\ saved=serial BY <1>3, SMT DEF Complete, Matches, Inv, Submitted
    <2>2. Inv' BY <1>3,<2>1, SMT DEF Inv, Release, Record, hard, Open, Quiet,
                                       Grant, Ack, Confirm, Submitted
    <2>3. [R!Next]_R!vars BY <2>1,<1>3, Response DEF Release, Inv
    <2> QED BY <2>2,<2>3
<1> QED BY <1>1,<1>2,<1>3

THEOREM Step ==
    ASSUME Params, Inv, Next PROVE Inv' /\ [R!Next]_R!vars
<1>1. CASE Append \/ Notify \/ Submit \/ Fence
    <2>1. Inv' BY <1>1, SMT DEF Inv, Append, Notify, Submit, MaySubmit, Fence, hard, observer,
                                 Open, Draining, Submitted, Quiet, Grant, Confirm, Ack
    <2>2. UNCHANGED R!vars BY <1>1 DEF R!vars, Append, Notify, Submit, MaySubmit, Fence, hard, observer
    <2> QED BY <2>1,<2>2
<1>2. CASE Media
    <2>1. Inv' /\ R!Persist BY <1>2, SMT DEF Media, R!Persist, Inv, observer
    <2> QED BY <2>1 DEF R!Next
<1>3. CASE Restart
    <2>1. Inv' /\ R!Crash BY <1>3, SMT DEF Restart, R!Crash, Inv, observer,
                                          Open, Submitted, Quiet, Grant, Confirm, Ack
    <2> QED BY <2>1 DEF R!Next
<1>4. CASE Begin \/ Cancel \/ Receive
    <2>1. Inv' BY <1>4, SMT DEF Begin, Cancel, Receive, Inv, device, hard
    <2>2. R!Begin \/ R!Invalidate \/ R!Receive(T,1)
          BY <1>4, SMT DEF Begin, Cancel, Receive, R!Begin, R!Invalidate, R!Receive, hard, Inv
    <2>3. T \in Nat BY DEF Params
    <2> QED BY <2>1,<2>2,<2>3 DEF R!Next
<1>5. CASE \E r \in Quiet..Retry : Immediate(r)
    <2>1. PICK r \in Quiet..Retry : Immediate(r) BY <1>5
    <2>2. Inv' BY <2>1, SMT DEF Immediate, Record, Inv, device, hard
    <2>3. [R!Next]_R!vars BY <2>1, Response DEF Immediate, Allowed, Inv, Grant, Confirm, Quiet, Retry
    <2> QED BY <2>2,<2>3
<1>6. CASE \E r \in Quiet..Retry : \E t \in 1..MaxTerm : \E v \in Candidates \cup {0} :
              Change(t,v,r)
    <2>1. PICK r \in Quiet..Retry : \E t \in 1..MaxTerm : \E v \in Candidates \cup {0} :
              Change(t,v,r) BY <1>6
    <2>2. PICK t \in 1..MaxTerm : \E v \in Candidates \cup {0} : Change(t,v,r) BY <2>1
    <2>3. PICK v \in Candidates \cup {0} : Change(t,v,r) BY <2>2
    <2>4. Inv' /\ R!Prepare(t,v) BY <2>2,<2>3, SMT DEF Params, Change, Inv, R!Prepare,
             Allowed, observer, Open, Draining, Submitted, Quiet, Grant, Confirm, Retry, Ack
    <2>5. t \in Nat /\ v \in Nat BY <2>2,<2>3, SMT DEF Params
    <2> QED BY <2>4,<2>5 DEF R!Next
<1>7. CASE \E id \in 1..serial : \E ok \in BOOLEAN : Complete(id,ok)
    <2>1. PICK id \in 1..serial : \E ok \in BOOLEAN : Complete(id,ok) BY <1>7
    <2>2. PICK ok \in BOOLEAN : Complete(id,ok) BY <2>1
    <2> QED BY <2>2, Callback
<1> QED BY <1>1,<1>2,<1>3,<1>4,<1>5,<1>6,<1>7 DEF Next

THEOREM RefinesRound == Spec => R!Spec /\ []Inv
<1>1. Init => Inv /\ R!Init
    BY SMT DEF Params, Types, Init, Inv, R!Init, Open, Submitted, Quiet, Grant, Confirm, Ack
<1>2. Inv /\ [Next]_vars => Inv' /\ [R!Next]_R!vars
    BY Step DEF Inv, vars, device, hard, observer, R!vars
<1> QED BY <1>1,<1>2, PTL DEF Spec, R!Spec

THEOREM BarrierSafety == Spec => []Safe
<1>1. Init => R!Params BY SMT DEF Init, Params, R!Params
<1>2. R!Params /\ R!Spec => [](R!OneVote /\ R!FreshReply) BY R!BallotAndProbeSafety
<1>3. Inv /\ R!OneVote /\ R!FreshReply => Safe BY DEF Inv, R!OneVote, R!FreshReply, Safe
<1> QED BY <1>1,<1>2,<1>3, RefinesRound, PTL DEF Spec
=============================================================================

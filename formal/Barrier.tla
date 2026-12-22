------------------------------ MODULE Barrier ------------------------------
EXTENDS WriteGate
\* A single replica. The counter identifies successive exclusive writes,
\* including across restarts. It abstracts the entire (incarnation,serial,first)
\* ticket. Ordinary appends contribute to the outstanding count until notified.
CONSTANTS MaxTicket, MaxTerm, Window, Candidates, T, H
Quiet == 0
Grant == 1
Confirm == 2
Retry == 3
Ack == 4

VARIABLES mode, busy, serial, saved, owed, failed,
          stable, choice, pending, proposed, grants, phase, opposed, sent, counted
device == <<mode,busy,serial,saved,owed,failed>>
hard == <<stable,choice,pending,proposed>>
observer == <<grants,phase,opposed,sent,counted>>
vars == <<device,hard,observer>>

\* The observer follows one arbitrary ballot H and one fresh read key in
\* the earlier term T. Its history is external to the crashing voter.
Params == /\ T \in Nat /\ H \in Nat /\ 0<T /\ T<H
          /\ MaxTicket \in Nat /\ MaxTerm \in Nat /\ Window \in Nat
          /\ Candidates \subseteq Nat /\ 0 \notin Candidates
Types == /\ failed \in BOOLEAN /\ opposed \in BOOLEAN /\ sent \in BOOLEAN /\ counted \in BOOLEAN
Init == /\ Params
        /\ mode=Open /\ busy=0 /\ serial=0 /\ saved=0 /\ owed=Quiet
        /\ stable=0 /\ choice=0 /\ pending=0 /\ proposed=0
        /\ grants={} /\ phase=0
        /\ failed=FALSE /\ opposed=FALSE /\ sent=FALSE /\ counted=FALSE /\ Types

\* A pre-vote that does not start a campaign leaves this projection unchanged.
\* An actual campaign counts its self-vote only when the write completes.
Allowed(r,t,v) ==
    \/ r=Quiet \/ r=Retry
    \/ r=Grant /\ v#0
    \/ r=Confirm /\ t=T /\ phase#0
Change(t,v,r) ==
    /\ ~failed /\ mode=Open /\ Allowed(r,t,v)
    /\ (t>pending \/ (t=pending /\ proposed=0 /\ v#0))
    /\ pending'=t /\ proposed'=v /\ owed'=r /\ mode'=Draining
    /\ UNCHANGED <<stable,choice,busy,serial,saved,failed,observer>>
Append == /\ ~failed /\ mode=Open /\ busy<Window
          /\ busy'=busy+1
          /\ UNCHANGED <<mode,serial,saved,owed,failed,hard,observer>>
Notify == /\ ~failed /\ busy>0 /\ busy'=busy-1
          /\ UNCHANGED <<mode,serial,saved,owed,failed,hard,observer>>

\* A log replacement, configuration append, install or publication can start
\* at Open only on a drained log. Only the hard-state path waits in Draining.
Submit ==
    /\ ~failed /\ MaySubmit(mode,busy) /\ serial<MaxTicket
    /\ mode'=Submitted /\ serial'=serial+1
    /\ IF mode=Draining THEN owed'=owed ELSE owed' \in {Quiet,Ack}
    /\ UNCHANGED <<busy,saved,failed,hard,observer>>
Media ==
    /\ mode=Submitted /\ saved<serial
    /\ saved'=serial /\ stable'=pending /\ choice'=proposed
    /\ UNCHANGED <<mode,busy,serial,owed,failed,pending,proposed,observer>>

Record(r) ==
    /\ grants'=IF r=Grant /\ pending=H THEN grants \cup {proposed} ELSE grants
    /\ sent'=(sent \/ r=Confirm)
    /\ UNCHANGED <<phase,opposed,counted>>
Immediate(r) ==
    /\ ~failed /\ mode=Open /\ Allowed(r,pending,proposed)
    /\ Record(r) /\ UNCHANGED <<device,hard>>
Release ==
    /\ mode'=Open /\ owed'=Quiet /\ Record(owed)
    /\ UNCHANGED <<busy,serial,saved,failed,hard>>
Fence == /\ failed'=TRUE /\ failed' \in BOOLEAN
         /\ UNCHANGED <<mode,busy,serial,saved,owed,hard,observer>>
\* Require evidence of media completion only for a matching success.
\* Ignore both old successes and old errors regardless of the media cursor.
Complete(id,ok) ==
    /\ ~failed
    /\ IF Matches(mode,serial,id)
          THEN /\ (ok => id=saved)
               /\ IF ok THEN Release ELSE Fence
          ELSE UNCHANGED vars

\* Shared postcondition for the barrier substep of a completion. The
\* enclosing handler may subsequently start another write or election.
TicketOutcome(id,ok) ==
    /\ (mode#Submitted \/ id#serial => UNCHANGED vars)
    /\ (mode=Submitted /\ id=serial /\ ~ok => failed' /\ UNCHANGED observer)
    /\ (mode=Submitted /\ mode'=Open =>
          ok /\ id=serial /\ id=saved /\ busy=0 /\
          pending=stable /\ proposed=choice /\ owed'=Quiet)

Restart ==
    /\ mode'=Open /\ busy'=0 /\ owed'=Quiet /\ failed'=FALSE /\ failed' \in BOOLEAN
    /\ pending'=stable /\ proposed'=choice
    /\ UNCHANGED <<serial,saved,stable,choice,observer>>

\* Begin, cancellation, and delayed delivery occur at the remote reader.
Begin == /\ phase=0 /\ phase'=1 /\ opposed'=(grants#{}) /\ opposed' \in BOOLEAN
         /\ UNCHANGED <<device,hard,grants,sent,counted>>
Cancel == /\ phase=1 /\ phase'=2 /\ counted'=FALSE /\ counted' \in BOOLEAN
          /\ UNCHANGED <<device,hard,grants,opposed,sent>>
Receive == /\ sent /\ counted'=(counted \/ phase=1) /\ counted' \in BOOLEAN
           /\ UNCHANGED <<device,hard,grants,phase,opposed,sent>>

Next ==
    \/ Append \/ Notify \/ Submit \/ Media \/ Restart
    \/ ~failed /\ busy>0 /\ Fence
    \/ Begin \/ Cancel \/ Receive
    \/ \E r \in Quiet..Retry :
          \/ Immediate(r)
          \/ \E t \in 1..MaxTerm : \E v \in Candidates \cup {0} : Change(t,v,r)
    \/ \E id \in 1..serial : \E ok \in BOOLEAN : Complete(id,ok)
Spec == Init /\ [][Next]_vars

Inv ==
    /\ Params
    /\ mode \in {Open,Draining,Submitted} /\ failed \in BOOLEAN
    /\ busy \in Nat /\ serial \in Nat /\ saved \in 0..serial
    /\ stable \in Nat /\ pending \in Nat /\ stable<=pending
    /\ (pending=stable /\ choice#0 => proposed=choice)
    /\ (mode=Open => owed=Quiet)
    /\ (mode=Submitted => busy=0 /\ serial>0)
    /\ (mode=Open \/ (mode=Submitted /\ saved=serial)
         => pending=stable /\ proposed=choice)
    /\ (owed=Grant => proposed#0)
    /\ (owed=Confirm => pending=T /\ phase#0)
    /\ (owed=Ack => mode=Submitted)
    /\ phase \in 0..2 /\ sent \in BOOLEAN /\ counted \in BOOLEAN /\ opposed \in BOOLEAN

Safe == /\ \A a,b \in grants : a=b
        /\ (counted => ~opposed /\ sent /\ phase=1)
        /\ (mode=Open => pending=stable /\ proposed=choice)
        /\ (mode=Submitted => busy=0)
=============================================================================

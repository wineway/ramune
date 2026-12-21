-------------------------------- MODULE Driver -------------------------------
EXTENDS Pending
\* One owner, one admitted batch and one close observer. A poll with a
\* budget is a sequence of completion steps. A failure halfway through
\* changes the handling of all subsequent completions in that same poll.
CONSTANT MaxWrites
DriverKeys == (1..2) \X (1..3)
DriverBatch == {<<1,2>>, <<1,3>>}
DriverSlot(k) == k[2] % 2
Serving == 0
Failed == 1
Draining == 2
DrainingFailed == 3

VARIABLES mode, queued, issued, driven, waiting, closed, results
control == <<mode,queued,issued,driven,waiting,closed>>
state == <<control,results,vars>>
Stopping == mode \in {Draining,DrainingFailed}
Fenced == mode \in {Failed,DrainingFailed}
S == INSTANCE Service WITH stopped <- Stopping, failed <- Fenced
StartDriver ==
    /\ Init /\ MaxWrites \in Nat
    /\ mode=Serving /\ queued=0 /\ issued=0 /\ driven=0
    /\ waiting=FALSE /\ closed=FALSE /\ results={}

Submit ==
    /\ mode=Serving /\ issued<MaxWrites
    /\ queued'=queued+1 /\ issued'=issued+1
    /\ UNCHANGED <<mode,driven,waiting,closed,results,vars>>
Poll(ok) ==
    /\ queued>0 /\ queued'=queued-1
    /\ IF mode=Serving
          THEN /\ driven'=driven+1 /\ mode'=IF ok THEN Serving ELSE Failed
          ELSE UNCHANGED <<mode,driven>>
    /\ UNCHANGED <<issued,waiting,closed,results,vars>>
Fault ==
    /\ mode'=IF Stopping THEN DrainingFailed ELSE Failed
    /\ UNCHANGED <<queued,issued,driven,waiting,closed,results,vars>>
Stop ==
    /\ ~Stopping /\ mode'=IF Fenced THEN DrainingFailed ELSE Draining
    /\ UNCHANGED <<queued,issued,driven,waiting,closed,results,vars>>
WatchClose ==
    /\ Stopping /\ ~waiting /\ ~closed /\ waiting'=TRUE
    /\ UNCHANGED <<mode,queued,issued,driven,closed,results,vars>>
FinishClose ==
    /\ Stopping /\ waiting /\ queued=0 /\ registered={}
    /\ waiting'=FALSE /\ closed'=TRUE
    /\ UNCHANGED <<mode,queued,issued,driven,results,vars>>

\* ok requires an application result from the serving protocol. Cancellation,
\* timeout, leadership loss and shutdown publish unknown. Resolve a stop
\* sweep one slot at a time. No successful reply can appear during the sweep.
FinishSlot(k,ok) ==
    /\ k \in registered /\ k \in Batch /\ (ok => mode=Serving)
    /\ registered'=registered \ {k} /\ answered'=answered \cup {k}
    /\ remaining'=remaining-1
    /\ signals'=IF remaining'=0 THEN signals+1 ELSE signals
    /\ results'=IF ok THEN results \cup {k} ELSE results
    /\ UNCHANGED <<control,live>>
ReuseSlot(k) ==
    /\ Other(k) /\ (mode=Serving \/ k \in registered)
    /\ UNCHANGED <<control,results>>
Unwind ==
    /\ (Consume \/ (mode=Serving /\ Detach))
    /\ UNCHANGED <<control,results>>
DriverNext ==
    \/ Submit \/ Fault \/ Stop \/ WatchClose \/ FinishClose \/ Unwind
    \/ \E ok \in BOOLEAN : Poll(ok)
    \/ \E k \in Keys : ReuseSlot(k) \/ \E ok \in BOOLEAN : FinishSlot(k,ok)
Run == StartDriver /\ [][DriverNext]_state

ControlInv ==
    /\ mode \in {Serving,Failed,Draining,DrainingFailed}
    /\ issued \in 0..MaxWrites /\ MaxWrites \in Nat
    /\ queued \in 0..issued /\ driven \in 0..(issued-queued)
    /\ (waiting => Stopping /\ ~closed)
    /\ (closed => Stopping /\ queued=0 /\ registered={})
    /\ results \subseteq answered
DriverSafe ==
    /\ Safe
    /\ (closed => Stopping /\ queued=0 /\ Owned={} /\ (live => signals=1))
    /\ (mode#Serving => Stopping \/ Fenced)
    /\ results \subseteq answered
Sticky ==
    /\ (Fenced => Fenced') /\ (Stopping => Stopping')
    /\ (closed => closed')
    /\ (mode#Serving => UNCHANGED <<issued,driven,results>>)
    /\ (mode#Serving => queued'<=queued)
NoResurrection == [][Sticky]_state
=============================================================================

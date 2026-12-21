------------------------------- MODULE Service ------------------------------
EXTENDS Naturals
\* Abstract driver interface. Stop and failure are independent irreversible
\* observations. Only completion events before either one reach the protocol.
VARIABLES stopped, failed, queued, driven, closed
vars == <<stopped,failed,queued,driven,closed>>
Init == /\ ~stopped /\ ~failed /\ ~closed /\ queued=0 /\ driven=0
Submit == /\ ~stopped /\ ~failed /\ queued'=queued+1
          /\ UNCHANGED <<stopped,failed,driven,closed>>
Drive == /\ ~stopped /\ ~failed /\ queued>0
         /\ queued'=queued-1 /\ driven'=driven+1
         /\ failed' \in BOOLEAN
         /\ UNCHANGED <<stopped,closed>>
Discard == /\ (stopped \/ failed) /\ queued>0 /\ queued'=queued-1
           /\ UNCHANGED <<stopped,failed,driven,closed>>
Fault == /\ failed' /\ UNCHANGED <<stopped,queued,driven,closed>>
Stop == /\ stopped' /\ UNCHANGED <<failed,queued,driven,closed>>
Finish == /\ stopped /\ queued=0 /\ closed'
          /\ UNCHANGED <<stopped,failed,queued,driven>>
Next == Submit \/ Drive \/ Discard \/ Fault \/ Stop \/ Finish
Spec == Init /\ [][Next]_vars
=============================================================================

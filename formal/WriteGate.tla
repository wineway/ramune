----------------------------- MODULE WriteGate -----------------------------
EXTENDS Naturals
\* Barrier compares abstract fresh IDs. The trace compares full tickets.
Open == 0
Draining == 1
Submitted == 2
MaySubmit(state,outstanding) == state \in {Open,Draining} /\ outstanding=0
Matches(state,active,id) == state=Submitted /\ id=active
============================================================================

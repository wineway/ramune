-------------------------- MODULE ConfigurationLog --------------------------
EXTENDS Voters
\* Projection of a retained log onto configuration entries and direct
\* commits. The two successor sets give the family in Certificates.tla.
\* A new position may skip intervening, still uncommitted data entries.
CONSTANTS Nodes, Initial, Sufficient(_,_)
VARIABLES family, priorSet, successor, position, priorPos, certified
vars == <<family,priorSet,successor,position,priorPos,certified>>
Init == /\ family={Initial} /\ priorSet=Initial /\ successor=Initial
        /\ position=0 /\ priorPos=0 /\ certified=0
Change(i,s) ==
    /\ Published(position,i,successor,s,certified,family')
    /\ priorPos'=position /\ position'=i
    /\ priorSet'=successor /\ successor'=s
    /\ UNCHANGED certified
Advance(i,signers) ==
    /\ i>certified /\ Sufficient(family,signers)
    /\ certified'=i
    /\ UNCHANGED <<family,priorSet,successor,position,priorPos>>
Next == \E i \in Nat : \E s \in SUBSET Nodes : Change(i,s) \/ Advance(i,s)
Spec == Init /\ [][Next]_vars
Safe == /\ priorPos \in 0..position /\ priorPos<=certified
        /\ successor \in family /\ priorSet \in family /\ {} \notin family
=============================================================================

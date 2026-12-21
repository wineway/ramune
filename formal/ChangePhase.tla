---------------------------- MODULE ChangePhase ----------------------------
EXTENDS Naturals
\* n is the next voter set in the log, t the requested target and k
\* the remaining catch-up goal. Zero means the learners have caught up.
Stable == 0
CatchingUp == 1
Draining == 2
JointPending == 3
JointCommitted == 4
FinalPending == 5
Stage(n,i,c,t,k) ==
    IF t#{} THEN IF k>0 THEN CatchingUp ELSE Draining
    ELSE IF n#{} THEN IF i>c THEN JointPending ELSE JointCommitted
    ELSE IF i>c THEN FinalPending ELSE Stable
Admit(s) == s \notin {Draining,JointCommitted}
============================================================================

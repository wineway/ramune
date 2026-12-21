------------------------------ MODULE Voters ------------------------------
EXTENDS Naturals, FiniteSets
\* A stable configuration is a singleton family. A joint one has two
\* members. Restrict the set of responders separately for each family.
Majority(c, s) == Cardinality(c \cap s) * 2 > Cardinality(c)
Quorum(cs, s) == \A c \in cs : Majority(c,s)

\* In stable A the successor is A. Joint(A,B) has successor B. The two
\* actual transitions both cover the predecessor's successor and their own.
Sets(old,next) == IF next={} THEN {old} ELSE {old,next}
Successor(old,next) == IF next={} THEN old ELSE next

\* Shared by the membership transition and the history of its author.
\* The committed index can be smaller than i-1.
Published(prior,i,source,dest,committed,f) ==
    /\ prior<=committed /\ committed<i /\ dest#{} /\ f={source,dest}

============================================================================

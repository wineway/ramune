------------------------------ MODULE Voters ------------------------------
EXTENDS Naturals, FiniteSets
\* A stable configuration is a singleton family. A joint one has two
\* members. Restrict the set of responders separately for each family.
Majority(c, s) == Cardinality(c \cap s) * 2 > Cardinality(c)
Quorum(cs, s) == \A c \in cs : Majority(c,s)

============================================================================

---------------------------- MODULE Quorums ----------------------------
EXTENDS Voters, FiniteSetTheorems, TLAPS
THEOREM Overlap ==
    ASSUME NEW c, NEW a, NEW b,
           IsFiniteSet(c), Majority(c,a), Majority(c,b)
    PROVE  \E n \in c : n \in a /\ n \in b
<1>1. IsFiniteSet(c \cap a) /\ IsFiniteSet(c \cap b)
  BY FS_Intersection
<1>2. /\ Cardinality(c) \in Nat
      /\ Cardinality(c \cap a) \in Nat
      /\ Cardinality(c \cap b) \in Nat
  BY <1>1, FS_CardinalityType
<1>3. Cardinality(c \cap a) + Cardinality(c \cap b) > Cardinality(c)
  BY <1>2, SMT DEF Majority
<1>4. (c \cap a) \subseteq c /\ (c \cap b) \subseteq c
  BY SMT
<1>5. (c \cap a) \cap (c \cap b) # {}
  BY <1>3, <1>4, FS_MajoritiesIntersect
<1> QED BY <1>5

THEOREM Adjacent ==
    ASSUME NEW x, NEW y, NEW a, NEW b, NEW c,
           c \in x, c \in y, IsFiniteSet(c),
           Quorum(x,a), Quorum(y,b)
    PROVE  \E n \in a : n \in b
<1>1. Majority(c,a) /\ Majority(c,b) BY DEF Quorum
<1>2. \E n \in c : n \in a /\ n \in b BY <1>1, Overlap
<1> QED BY <1>2

THEOREM ElectionSafety ==
    ASSUME NEW x, NEW y, NEW c, NEW a, NEW b,
           NEW candidateA, NEW candidateB, NEW ballot,
           c \in x, c \in y, IsFiniteSet(c),
           Quorum(x,a), Quorum(y,b),
           \A i \in a : ballot[i] = candidateA,
           \A i \in b : ballot[i] = candidateB
    PROVE  candidateA = candidateB
<1>1. \E n \in a : n \in b BY Adjacent
<1> QED BY <1>1, SMT

THEOREM JointBridge ==
    ASSUME NEW old, NEW new, NEW a, NEW joint, NEW b,
           IsFiniteSet(old), IsFiniteSet(new),
           Quorum({old},a), Quorum({old,new},joint), Quorum({new},b)
    PROVE  /\ \E n \in a : n \in joint
           /\ \E n \in joint : n \in b
<1>1. old \in {old} /\ old \in {old,new} /\ new \in {old,new} /\ new \in {new}
    BY SMT
<1>2. \E n \in a : n \in joint BY <1>1, Adjacent
<1>3. \E n \in joint : n \in b BY <1>1, Adjacent
<1> QED BY <1>2, <1>3
========================================================================

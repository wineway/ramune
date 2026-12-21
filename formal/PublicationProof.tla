------------------------- MODULE PublicationProof ------------------------
EXTENDS Publication, TLAPS

THEOREM Select == Inv => Recoverable
<1>1. Inv => cold=side BY SMT DEF Inv, cur, old, cold
<1> QED BY <1>1 DEF Recoverable, Inv, cur

THEOREM FlipRoot ==
    ASSUME Inv, NEW r, Flip(r)
    PROVE cur'=r /\ old'=cur /\ DOMAIN roots'=0..1 /\ side' \in 0..1
    BY SMT DEF Inv, Flip, cur, old

THEOREM Step == ASSUME Inv, Next PROVE Inv'
<1>1. CASE Crash
    <2>1. cold=side BY Select DEF Recoverable
    <2> QED BY <1>1,<2>1,SMT DEF Crash, Inv, old, cur, other, Sealed
<1>2. CASE Report
    BY <1>2, SMT DEF Report, Inv, old, cur, other, Sealed
<1>3. CASE Finish
    BY <1>3, SMT DEF Finish, Inv, old, cur, other, Sealed
<1>4. CASE \E k \in 0..CutLimit : Begin(k)
    <2>1. PICK k \in 0..CutLimit : Begin(k) BY <1>4
    <2> QED BY <2>1, SMT DEF Begin, Inv, old, cur, other, Sealed
<1>5. CASE Hard
    <2>1. cur'=Root(cur[1]+1,cur[2],cur[3],cur[4]) /\ old'=cur /\
          DOMAIN roots'=0..1 /\ side' \in 0..1
        BY <1>5, FlipRoot DEF Hard
    <2> QED BY <1>5,<2>1, SMT DEF Hard, Flip, Inv, Sealed, Root
<1>6. CASE Publish
    <2>1. cur'=Root(cur[1]+1,other,cur[1]+1,pending) /\ old'=cur /\
          DOMAIN roots'=0..1 /\ side' \in 0..1
        BY <1>6, FlipRoot DEF Publish
    <2> QED BY <1>6,<2>1, SMT DEF Publish, Flip, Inv, Sealed, Root, other
<1> QED BY <1>1,<1>2,<1>3,<1>4,<1>5,<1>6 DEF Next

THEOREM PublicationSafety == Spec => [](Inv /\ Recoverable)
<1>1. Init => Inv BY SMT DEF Init, Inv, old, cur, other, Sealed, Root
<1>2. Inv /\ [Next]_vars => Inv' BY Step DEF vars, Inv, cur, old, other, Sealed
<1> QED BY <1>1,<1>2,Select,PTL DEF Spec
=============================================================================

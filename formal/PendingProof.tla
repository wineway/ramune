--------------------------- MODULE PendingProof --------------------------
EXTENDS Pending, FiniteSetTheorems, TLAPS

THEOREM Empty ==
    ASSUME Inv
    PROVE remaining \in Nat /\ (remaining=0 <=> Owned={})
<1>1. IsFiniteSet(Owned) BY DEF Inv
<1> QED BY <1>1, FS_CardinalityType, FS_EmptySet DEF Inv

THEOREM Start == Init => Inv
<1>1. Init => Owned=Batch BY SMT DEF Init, Owned
<1>2. Init => Cardinality(Batch)#0 BY FS_EmptySet DEF Init, Params
<1> QED BY <1>1,<1>2, SMT DEF Init, Inv, Safe, Params

THEOREM CompleteOne ==
    ASSUME Inv, NEW k, Resolve(k)
    PROVE Inv' /\ k \notin answered /\ live
<1>1. k \in Owned /\ IsFiniteSet(Owned) /\ remaining=Cardinality(Owned)
    BY DEF Inv, Resolve
<1>2. Owned'=Owned \ {k} BY SMT DEF Resolve, Owned
<1>3. IsFiniteSet(Owned') /\ Cardinality(Owned')=remaining-1
    BY <1>1,<1>2,FS_RemoveElement
<1>4. remaining \in Nat /\ remaining>0 /\ live /\ signals=0 /\ k \notin answered
    BY <1>1,Empty, SMT DEF Inv, Safe
<1>5. (Owned'={} <=> remaining=1)
    BY <1>3,<1>4, FS_EmptySet, SMT
<1>6. Unique(registered') BY SMT DEF Inv, Safe, Unique, Resolve
<1>7. k \in Batch BY <1>1 DEF Owned
<1> QED BY <1>2,<1>3,<1>4,<1>5,<1>6,<1>7, SMT DEF Inv, Safe, Resolve

THEOREM Reuse ==
    ASSUME Inv, NEW k, Other(k)
    PROVE Inv' /\ Owned'=Owned
<1>1. Owned'=Owned BY SMT DEF Owned, Other
<1>2. Unique(registered') BY SMT DEF Inv, Safe, Unique, Other
<1> QED BY <1>1,<1>2, SMT DEF Inv, Safe, Other

THEOREM Step == ASSUME Inv, Next PROVE Inv'
<1>1. CASE Detach
    <2>1. Owned'={} BY <1>1, SMT DEF Detach, Owned
    <2>2. Unique(registered') BY <1>1, SMT DEF Detach, Inv, Safe, Unique
    <2>3. IsFiniteSet(Owned') /\ remaining'=Cardinality(Owned')
        BY <1>1,<2>1,FS_EmptySet DEF Detach
    <2>4. live' \in BOOLEAN /\ ~live' BY <1>1 DEF Detach
    <2>5. Safe' BY <1>1,<2>1,<2>2,<2>4, SMT DEF Safe, Detach
    <2> QED BY <1>1,<2>3,<2>4,<2>5 DEF Inv, Detach
<1>2. CASE Consume
    <2>1. Owned'=Owned /\ Owned={} BY <1>2 DEF Inv, Safe, Consume, Owned
    <2>2. live' \in BOOLEAN /\ ~live' BY <1>2 DEF Consume
    <2>3. Safe' BY <1>2,<2>1,<2>2, SMT DEF Safe, Inv, Consume
    <2> QED BY <1>2,<2>1,<2>2,<2>3 DEF Inv, Consume
<1>3. CASE \E k \in Keys : Resolve(k) \/ Other(k)
    <2>1. PICK k \in Keys : Resolve(k) \/ Other(k) BY <1>3
    <2> QED BY <2>1, CompleteOne, Reuse
<1> QED BY <1>1,<1>2,<1>3 DEF Next

THEOREM ScopedCompletionSafety == Spec => []Safe
<1>1. Init => Inv BY Start
<1>2. Inv /\ [Next]_vars => Inv' BY Step DEF vars, Inv, Safe, Owned
<1>3. Inv => Safe BY DEF Inv
<1> QED BY <1>1,<1>2,<1>3,PTL DEF Spec
==========================================================================

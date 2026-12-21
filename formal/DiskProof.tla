------------------------------ MODULE DiskProof ------------------------------
EXTENDS Disk, TLAPS
THEOREM DiskSafety == Spec => [](Inv /\ NoHole)
<1>1. Init => Inv BY SMT DEF Init, Inv
<1>2. Inv /\ Next => Inv'
  <2> SUFFICES ASSUME Inv, Next PROVE Inv' OBVIOUS
  <2>2. CASE Issue BY <2>2, SMT DEF Issue, Inv
  <2>3. CASE \E n \in 1..Capacity : Media(n)
    <3>1. PICK n \in 1..Capacity : Media(n) BY <2>3
    <3> QED BY <3>1, SMT DEF Media, Inv
  <2>4. CASE \E n \in 1..Capacity : Advance(n)
    <3>1. PICK n \in 1..Capacity : Advance(n) BY <2>4
    <3> QED BY <3>1, SMT DEF Advance, Inv
  <2>5. CASE \E n \in 1..Capacity : Learn(n)
    <3>1. PICK n \in 1..Capacity : Learn(n) BY <2>5
    <3> QED BY <3>1, SMT DEF Learn, Inv
  <2>6. CASE \E n \in 1..Capacity : Apply(n)
    <3>1. PICK n \in 1..Capacity : Apply(n) BY <2>6
    <3> QED BY <3>1, SMT DEF Apply, Inv
  <2>7. CASE \E n \in 1..Capacity : Publish(n)
    <3>1. PICK n \in 1..Capacity : Publish(n) BY <2>7
    <3> QED BY <3>1, SMT DEF Publish, Inv
  <2>8. CASE \E n \in 1..Capacity : \E e \in 1..epoch : Complete(e,n)
    <3>1. PICK n \in 1..Capacity : \E e \in 1..epoch : Complete(e,n) BY <2>8
    <3>2. PICK e \in 1..epoch : Complete(e,n) BY <3>1
    <3>3. UNCHANGED <<epoch,tail,stable,durable,applied,image,committed>>
          BY <3>2 DEF Complete
    <3>4. done' = done \/ (n \in stable /\ done' = done \cup {n})
          BY <3>2 DEF Complete
    <3>5. done \subseteq done' /\ done' \subseteq stable BY <3>4 DEF Inv
    <3> QED BY <3>3, <3>5 DEF Inv
  <2>9. CASE \E k \in 0..tail : Reset(k,TRUE) \/ Reset(k,FALSE)
    <3>1. PICK k \in 0..tail : Reset(k,TRUE) \/ Reset(k,FALSE) BY <2>9
    <3> QED BY <3>1, SMT DEF Reset, Inv
  <2> QED BY <2>2,<2>3,<2>4,<2>5,<2>6,<2>7,<2>8,<2>9 DEF Next
<1>3. Inv /\ [Next]_vars => Inv' BY <1>2 DEF vars, Inv
<1>4. Inv => NoHole BY SMT DEF Inv, NoHole
<1> QED BY <1>1,<1>3,<1>4,PTL DEF Spec

THEOREM StaleCallback ==
    ASSUME NEW e, NEW n, e # epoch, Complete(e,n)
    PROVE UNCHANGED vars
    BY SMT DEF Complete, vars
THEOREM PublishedSurvives ==
    ASSUME NEW k, Inv, Reset(k,TRUE)
    PROVE /\ image' = image /\ durable' >= durable /\ 1..durable \subseteq stable'
    BY SMT DEF Inv, Reset
=============================================================================

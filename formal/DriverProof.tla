------------------------------ MODULE DriverProof ---------------------------
EXTENDS Driver, PendingProof

THEOREM SlotStep ==
    ASSUME Inv, ControlInv, NEW k \in Keys, NEW ok \in BOOLEAN, FinishSlot(k,ok)
    PROVE ControlInv' /\ Sticky /\ Resolve(k) /\ UNCHANGED S!vars
<1>1. remaining \in Nat BY Empty
<1>2. Resolve(k) BY <1>1, SMT DEF FinishSlot, Resolve, Owned
<1>3. ControlInv' /\ Sticky
    BY SMT DEF FinishSlot, ControlInv, Sticky, control, Stopping, Fenced
<1> QED BY <1>2,<1>3 DEF FinishSlot, control, S!vars, Stopping, Fenced

THEOREM PollStep ==
    ASSUME ControlInv, NEW ok \in BOOLEAN, Poll(ok)
    PROVE ControlInv' /\ Sticky /\ (S!Drive \/ S!Discard)
<1>1. CASE mode=Serving
    BY <1>1, SMT DEF ControlInv, Poll, Sticky, S!Drive, Stopping, Fenced,
                     vars, Serving, Failed, Draining, DrainingFailed
<1>2. CASE mode#Serving
    BY <1>2, SMT DEF ControlInv, Poll, Sticky, S!Discard, Stopping, Fenced, vars
<1> QED BY <1>1,<1>2

THEOREM LeaveService ==
    ASSUME ControlInv, Stop \/ Fault
    PROVE ControlInv' /\ Sticky /\ (S!Stop \/ S!Fault)
<1>1. CASE Stop
    BY <1>1, SMT DEF Stop, S!Stop, ControlInv, Sticky, Stopping, Fenced,
                     vars, Serving, Failed, Draining, DrainingFailed
<1>2. CASE Fault
    BY <1>2, SMT DEF Fault, S!Fault, ControlInv, Sticky, Stopping, Fenced,
                     vars, Serving, Failed, Draining, DrainingFailed
<1> QED BY <1>1,<1>2

THEOREM Lifecycle ==
    ASSUME Inv, ControlInv, DriverNext
    PROVE ControlInv' /\ Sticky /\ [Next]_vars /\ [S!Next]_S!vars
<1>1. CASE Submit
    <2>1. ControlInv' /\ Sticky /\ S!Submit
        BY <1>1, SMT DEF ControlInv, Sticky, Submit, S!Submit, Stopping, Fenced, vars,
                         Serving, Failed, Draining, DrainingFailed
    <2> QED BY <1>1,<2>1 DEF Submit, S!Next
<1>2. CASE Stop \/ Fault
    <2>1. ControlInv' /\ Sticky /\ (S!Stop \/ S!Fault) BY <1>2, LeaveService
    <2> QED BY <1>2,<2>1 DEF Stop, Fault, S!Next
<1>3. CASE WatchClose
    <2>1. ControlInv' /\ Sticky /\ UNCHANGED S!vars
        BY <1>3, SMT DEF WatchClose, ControlInv, Sticky, S!vars, Stopping, Fenced, vars
    <2> QED BY <1>3,<2>1 DEF WatchClose
<1>4. CASE FinishClose
    <2>1. ControlInv' /\ Sticky /\ S!Finish
        BY <1>4, SMT DEF FinishClose, ControlInv, Sticky, S!Finish, Stopping, Fenced, vars
    <2> QED BY <1>4,<2>1 DEF FinishClose, S!Next
<1>5. CASE \E ok \in BOOLEAN : Poll(ok)
    <2>1. PICK ok \in BOOLEAN : Poll(ok) BY <1>5
    <2>2. ControlInv' /\ Sticky /\ (S!Drive \/ S!Discard) BY <2>1, PollStep
    <2> QED BY <2>1,<2>2 DEF Poll, S!Next
<1>6. CASE Unwind
    <2>1. ControlInv' /\ Sticky /\ UNCHANGED S!vars
        BY <1>6, SMT DEF ControlInv, Sticky, Unwind, Detach, Consume, control,
                         S!vars, Stopping, Fenced
    <2> QED BY <1>6,<2>1 DEF Unwind, Next
<1>7. CASE \E k \in Keys : ReuseSlot(k)
    <2>1. PICK k \in Keys : ReuseSlot(k) BY <1>7
    <2>2. ControlInv' /\ Sticky /\ UNCHANGED S!vars
        BY <2>1, SMT DEF ControlInv, Sticky, ReuseSlot, Other, control,
                         S!vars, Stopping, Fenced, Serving, Draining, DrainingFailed
    <2> QED BY <2>1,<2>2 DEF ReuseSlot, Next
<1>8. CASE \E k \in Keys : \E ok \in BOOLEAN : FinishSlot(k,ok)
    <2>1. PICK k \in Keys : \E ok \in BOOLEAN : FinishSlot(k,ok) BY <1>8
    <2>2. PICK ok \in BOOLEAN : FinishSlot(k,ok) BY <2>1
    <2>3. ControlInv' /\ Sticky /\ Resolve(k) /\ UNCHANGED S!vars
        BY <2>1,<2>2, SlotStep
    <2> QED BY <2>1,<2>3 DEF Next
<1> QED BY <1>1,<1>2,<1>3,<1>4,<1>5,<1>6,<1>7,<1>8 DEF DriverNext

THEOREM DriverRefinement ==
    Run => Spec /\ S!Spec /\ []DriverSafe /\ NoResurrection
<1>1. StartDriver => Init /\ Inv /\ ControlInv /\ S!Init
    BY Start, SMT DEF StartDriver, Init, ControlInv, S!Init, Stopping, Fenced,
                      Serving, Failed, Draining, DrainingFailed
<1>2. Inv /\ ControlInv /\ [DriverNext]_state =>
         Inv' /\ ControlInv' /\ [Next]_vars /\ [S!Next]_S!vars /\ [Sticky]_state
    <2>1. Inv /\ [Next]_vars => Inv' BY Step DEF vars, Inv, Safe, Owned
    <2>2. ControlInv /\ UNCHANGED state => ControlInv' /\ UNCHANGED S!vars
        BY DEF state, control, vars, ControlInv, Stopping, Fenced, S!vars
    <2> QED BY <2>1,<2>2,Lifecycle DEF state
<1>3. Inv /\ ControlInv => DriverSafe
    BY SMT DEF DriverSafe, Inv, Safe, ControlInv, Owned, Stopping, Fenced
<1> QED BY <1>1,<1>2,<1>3, PTL DEF Run, Spec, S!Spec, NoResurrection
=============================================================================

----------------------------- MODULE DriverTrace ----------------------------
EXTENDS Naturals, Sequences, FiniteSets, Json
\* The fixture uses one voter and a batch at indices 2 and 3, then a
\* separate write at 4. Every callback reaches the protocol at most once.
Rows == ndJsonDeserialize("driver.jsonl")
VARIABLES pc, part, violations
vars == <<pc,part,violations>>
row == Rows[pc]
prior == IF pc=1 \/ row.op="begin" THEN row ELSE Rows[pc-1]
Keys == 1..2
Slot(k) == k

\* An API call can both change control state and resolve multiple slots.
\* Check control, slot 1, slot 2 and close publication as distinct steps.
\* Use the actual observed readiness and close flags at every call boundary.
reply(k) == IF k<=part THEN row.replies[k] ELSE prior.replies[k]
unresolved == {k \in Keys : reply(k)=0}
signal == IF part>=2 THEN (IF row.ready THEN 1 ELSE 0)
          ELSE IF unresolved={} THEN 1 ELSE 0
done == IF part=3 THEN row.closed ELSE prior.closed
phase == IF row.stopped THEN (IF row.failed THEN 3 ELSE 2)
         ELSE IF row.failed THEN 1 ELSE 0
\* One completion covers the whole two-command write. A failed completion
\* reaches the protocol iff the core actually enters the failed state.
advances == (IF row.durable=1 THEN 0 ELSE row.durable-2)
            + (IF row.protocolFailed THEN 1 ELSE 0)
D == INSTANCE Driver WITH MaxWrites <- 2, Keys <- Keys, Batch <- Keys, Slot <- Slot,
    mode <- phase, queued <- row.queue, issued <- row.issued, driven <- advances,
    waiting <- row.watch /\ ~done, closed <- done,
    registered <- unresolved, answered <- Keys \ unresolved,
    remaining <- Cardinality(unresolved), signals <- signal, live <- TRUE,
    results <- {k \in Keys : reply(k)=1}

Boundary ==
    /\ row.durable \in {1,3,4} /\ row.applied \in 1..row.commit
    /\ row.commit=row.durable /\ (row.protocolFailed => row.failed)
    /\ row.drained=(row.stopped /\ row.queue=0 /\ (~row.watch \/ row.closed))
    /\ (row.stopped \/ row.failed => row.ready)
    /\ (row.op="cancel" => row.replies[2]=2)
    /\ \A k \in Keys : /\ row.replies[k] \in 0..2
                         /\ (row.replies[k]=1 => row.applied>=k+1)
    /\ (pc=Len(Rows) => row.drained /\ row.closed /\ row.ready)

Control(op) ==
    CASE op="submit" -> D!Submit
      [] op="poll"   -> D!Poll(TRUE)
      [] op="error"  -> D!Poll(FALSE)
      [] op="throw"  -> D!Fault
      [] op="stop"   -> D!Stop
      [] op="close"  -> D!WatchClose
      [] op="cancel" -> UNCHANGED D!state
      [] OTHER -> FALSE

Transition ==
    IF part=3 /\ row'.op="begin"
    THEN row.closed /\ row.drained /\ D!StartDriver'
    ELSE /\ D!Sticky
         /\ CASE part=3 -> Control(row'.op)
              [] part<2 ->
                    LET k == part+1
                    IN IF row.replies[k]=reply(k) THEN UNCHANGED D!state
                       ELSE D!FinishSlot(k,row.replies[k]=1)
              [] OTHER -> IF done'=done THEN UNCHANGED D!state ELSE D!FinishClose

StateChecks ==
    LET checks == [lifecycle |-> D!ControlInv, pending |-> D!Inv,
                   safety |-> D!DriverSafe, observation |-> (part=3 => Boundary)]
    IN {name \in DOMAIN checks : ~checks[name]}
Init == /\ pc=1 /\ part=3
        /\ violations=StateChecks \cup (IF row.op="begin" /\ D!StartDriver THEN {} ELSE {"start"})
Next == /\ pc<Len(Rows) \/ part<3
        /\ pc'=IF part=3 THEN pc+1 ELSE pc
        /\ part'=IF part=3 THEN 0 ELSE part+1
        /\ violations'=StateChecks' \cup (IF Transition THEN {} ELSE {"transition"})
Spec == Init /\ [][Next]_vars
Conforms == violations={}
=============================================================================

----------------------------- MODULE AppendPlan ----------------------------
EXTENDS Naturals
\* first is the first unmatched position, or last+1 for a duplicate.
\* writable includes capacity, pipeline, configuration and payload checks.
Plan(base,n,p,matched,last,first,commit,writable) ==
    IF p<base THEN "compacted"
    ELSE IF p>n \/ ~matched THEN "reject"
    ELSE IF first>last THEN "duplicate"
    ELSE IF first<=commit \/ ~writable THEN "reject"
    ELSE IF first<=n THEN "replace" ELSE "extend"
Accepted(a) == a \in {"duplicate","extend","replace"}
Cut(a,first,durable) == IF a="replace" THEN first-1 ELSE durable
Size(a,n,last) == IF a="duplicate" THEN n ELSE last
============================================================================

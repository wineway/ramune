------------------------------ MODULE ReadContract ------------------------------
EXTENDS Certificates
\* Read at a current-term commit barrier q. mark is the invocation event.
\* decided[d] is when the originating leader advanced its commit index.
\* All ordering here is event order. No bound on clocks or message delay.
CONSTANTS decided, mark, q, high, replies, applied
reader == Owner[q]
epoch == DT(q)
barrier == Pos[q]
ReadFamily == Family[reader][high]
Early(c) == Order[c]<mark
Newer(c) == Term[c]>epoch /\ Early(c)
Timing ==
    /\ mark \in Nat
    /\ \A d \in D : decided[d] \in Nat /\ Order[Owner[d]]<decided[d]
    /\ \A c \in E : Previous[c][Tail[c]]>0 =>
           \E d \in D : InVote(c,d) /\ DT(d)<Term[c] /\
               Previous[c][Tail[c]]<=Pos[d] /\ decided[d]<Order[c]
\* A ready leader has recorded every own-term direct advance so far.
\* A newly added configuration entry can have only a committed predecessor.
Ready == /\ q \in D /\ decided[q]<mark
         /\ high \in barrier..Tip[reader] /\ Previous[reader][high]<=barrier
         /\ \A d \in D : Owner[d]=reader /\ decided[d]<mark => Pos[d]<=barrier
\* One fresh round. The local term never regresses, including across reboot.
\* Round.tla proves the disjointness condition by induction on probes.
Confirmed == /\ Quorum(ReadFamily,replies)
             /\ \A c \in E : Newer(c) => replies \cap Votes[c]={}
             /\ applied \in Nat /\ applied>=barrier

============================================================================

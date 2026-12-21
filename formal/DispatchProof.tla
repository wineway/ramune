--------------------------- MODULE DispatchProof ---------------------------
EXTENDS Dispatch, TLAPS

THEOREM TermDiscipline ==
    ASSUME NEW s \in 0..3, NEW k \in 0..9, NEW t \in Nat, NEW u \in Nat
    PROVE /\ Term(k,t,u)>=t
          /\ (k \in {8,9} => Term(k,t,u)=t /\ Column(s,k,t,u)=s)
          /\ (k<8 /\ u>t => Term(k,t,u)=u /\ Column(s,k,t,u)=Follower)
          /\ (k<8 /\ u<t => Route(s,k,t,u)=
                IF k \in {0,2,5,7} THEN "reject" ELSE "ignore")
    BY SMT DEF Route, Request, Column, Term, Effective, Advisory

THEOREM ReplyIsolation ==
    ASSUME NEW s \in 0..3, NEW k \in 0..9, NEW t \in Nat, NEW u \in Nat
    PROVE LET a == Route(s,k,t,u) IN
          /\ (a="recordVote" <=> k=1 /\ s=Candidate /\ u=t)
          /\ (a="replicate" <=> k \in {3,4} /\ s=Leader /\ u=t)
          /\ (a="confirm" <=> k=6 /\ s=Leader /\ u=t)
          /\ (a="recordPreVote" <=> k=9 /\ s=PreCandidate)
          /\ (a="follow" => k \in {2,5,7} /\ (u>t \/ (u=t /\ s#Leader)))
          /\ (a="offerVote" => k=0 /\ (u>t \/ (u=t /\ s<=PreCandidate)))
    BY SMT DEF Route, Cell, Column, Effective, Advisory, Follower, PreCandidate,
               Candidate, Leader

THEOREM FreshCampaign ==
    ASSUME NEW s \in 0..3, NEW k \in 0..9, NEW t \in Nat, NEW u \in Nat,
           NEW seq, NEW round, NEW epoch, NEW inc, NEW won \in BOOLEAN
    PROVE Campaign(s,k,t,u,seq,round,epoch,inc,won)
          <=> s=PreCandidate /\ k=9 /\ u=t+1 /\ seq=round /\ epoch=inc /\ won
    BY ReplyIsolation DEF Campaign
============================================================================

------------------------------ MODULE Dispatch -----------------------------
EXTENDS Naturals
\* Validated RPCs in enum order. The role column includes the hidden
\* pre-candidate. A blocked or failed core never enters this table.
Follower == 0
PreCandidate == 1
Candidate == 2
Leader == 3
Advisory(k) == k \in {8,9}
Request(k) == k \in {0,2,5,7}
Effective(k,t,u) == IF Advisory(k) THEN t ELSE u
Term(k,t,u) == IF Effective(k,t,u)>t THEN u ELSE t
Column(s,k,t,u) == IF Effective(k,t,u)>t THEN Follower ELSE s

Cell(s,k) ==
    CASE k=0 -> IF s<=PreCandidate THEN "offerVote" ELSE "ignore"
      [] k=1 -> IF s=Candidate THEN "recordVote" ELSE "ignore"
      [] k \in {2,5,7} -> IF s=Leader THEN "invalid" ELSE "follow"
      [] k \in {3,4} -> IF s=Leader THEN "replicate" ELSE "ignore"
      [] k=6 -> IF s=Leader THEN "confirm" ELSE "ignore"
      [] k=8 -> IF s=Leader THEN "busy" ELSE "offerPreVote"
      [] k=9 -> IF s=PreCandidate THEN "recordPreVote" ELSE "ignore"
Route(s,k,t,u) ==
    IF Effective(k,t,u)<t THEN IF Request(k) THEN "reject" ELSE "ignore"
    ELSE Cell(Column(s,k,t,u),k)
\* The only advisory action that can start a real campaign requires
\* a fresh quorum in the exact current pre-vote round and incarnation.
Campaign(s,k,t,u,seq,round,epoch,inc,won) ==
    /\ Route(s,k,t,u)="recordPreVote"
    /\ u=t+1 /\ seq=round /\ epoch=inc /\ won
============================================================================

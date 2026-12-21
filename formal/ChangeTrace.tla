---------------------------- MODULE ChangeTrace ----------------------------
EXTENDS ElectionTrace
C == INSTANCE ChangePhase
NewChange(r) == r.op="C" /\ r.status=0
Goal(p,r,prior) == IF NewChange(r) THEN Len(p.log) ELSE prior
Target(p,r) == IF NewChange(r) THEN r.requested ELSE p.target
\* Reconstruct through from the original request and durable peer matches,
\* independently of the leader's internal catch-up cursor.
Stage(p,commit,target,goal,matches) ==
    LET learners == Mask(target) \ Mask(p.voters)
        caught == \A n \in learners : matches[n]>=goal
    IN C!Stage(Mask(p.joint),p.configIndex,commit,Mask(target),IF caught THEN 0 ELSE goal)

Matches(p,r) ==
    /\ DOMAIN r.matches=Nodes /\ r.matches[r.id]=r.durable
    /\ \A n \in Nodes \ {r.id} :
          IF r.role#2 \/ p.role#2 \/ (NewChange(r) /\ n \in Mask(r.requested) \ Mask(p.voters))
          THEN r.matches[n]=0
          ELSE \/ r.matches[n]=p.matches[n]
               \/ /\ Action(p,r)="replicate" /\ r.input[3]=3 /\ r.input[1]=n
                  /\ r.input[5]#0 /\ n \in Mask(p.voters) \cup Mask(p.joint) \cup Mask(p.target)
                  /\ r.matches[n]=r.input[6] /\ r.matches[n]>p.matches[n]
                  /\ r.matches[n]<=Len(p.log)

\* advance_commit runs before advance_change. The same ACK can commit
\* the joint entry and trigger the final append in a single call.
WriteConfig(p,r,target,goal) ==
    LET stage == Stage(p,r.commit,target,goal,r.matches)
        k == Len(p.log)+1
    IN /\ r.configIndex=k /\ r.durable=k-1 /\ r.blocked
       /\ r.commit>=p.configIndex /\ At(p.log,r.commit)=p.term
       /\ r.io.kind=1 /\ r.io.key[3]=k /\ r.io.length=1
       /\ IF stage=C!Draining THEN
             r.log=Append(p.log,<<p.term,2,p.voters,target,"">>)
          ELSE stage=C!JointCommitted /\ r.log=Append(p.log,<<p.term,3,p.joint,0,"">>)

ChangeStep(p,r,prior) ==
    LET stage == Stage(p,p.commit,p.target,prior,p.matches)
        target == Target(p,r)
        change == p.role=2 /\ r.role=2 /\ r.configIndex>p.configIndex
    IN /\ r.configIndex=ConfigIndex(r.log) /\ Matches(p,r)
       /\ (NewChange(r) =>
              /\ p.role=2 /\ ~p.blocked /\ stage=C!Stable
              /\ r.requested#0 /\ r.requested#p.voters /\ At(p.log,p.commit)=p.term)
       /\ (r.accepted => C!Admit(stage) /\ ~p.blocked /\
                             r.id \in Mask(p.voters) \cup Mask(p.joint))
       /\ r.target=(IF change \/ r.role#2 THEN 0 ELSE target)
       /\ (change => WriteConfig(p,r,target,Goal(p,r,prior)))
       /\ (p.role=2 /\ r.role=2 /\ ~change => r.configIndex=p.configIndex)
       /\ (r.target#0 => r.joint=0 /\ r.configIndex<=r.commit)
============================================================================

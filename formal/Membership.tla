------------------------------ MODULE Membership ----------------------------
EXTENDS Voters, ChangePhase
\* One retained log lineage through leadership changes. certified remembers
\* the last direct commit. localCommit can fall to zero on restart. Other
\* lineages and conflicting suffixes are handled by Transfer and Agreement.
CONSTANTS Nodes, Initial, Self, MaxIndex, Choices
VARIABLES voters, joint, position, priorPos, certified,
          tip, durable, localCommit, first, leader, former,
          target, through, caught, goal
configuration == <<voters,joint,position,priorPos,certified>>
replica == <<tip,durable,localCommit,first,leader,former>>
learning == <<target,through,caught,goal>>
vars == <<configuration,replica,learning>>

A == INSTANCE ConfigurationLog WITH Sufficient <- Quorum, family <- Sets(voters,joint),
        priorSet <- voters, successor <- Successor(voters,joint)

stage == Stage(joint,position,localCommit,target,through)
Member == Self \in voters \cup joint
Ready == leader /\ first<=localCommit
Open == position<=durable
Idle == target={} /\ through=0 /\ caught=0 /\ goal=0
Clear == target'={} /\ through'=0 /\ caught'=0 /\ goal'=0
Params == /\ IsFiniteSet(Nodes) /\ MaxIndex \in Nat /\ Self \in Nodes
          /\ Choices \subseteq SUBSET Nodes /\ Initial \in Choices /\ {} \notin Choices
Init ==
    /\ Params /\ voters=Initial /\ joint={} /\ position=0 /\ priorPos=0 /\ certified=0
    /\ tip=0 /\ durable=0 /\ localCommit=0 /\ first=0 /\ leader=FALSE
    /\ former={} /\ Idle

\* Win includes appending the new term's no-op. A removed author can
\* finish an outstanding final entry but cannot accept a client command.
Win ==
    /\ ~leader /\ durable=tip /\ tip<MaxIndex
    /\ (Member \/ (stage=FinalPending /\ Self \in former))
    /\ leader'=TRUE /\ first'=tip+1 /\ tip'=tip+1
    /\ UNCHANGED <<configuration,durable,localCommit,former,learning>>
Lose ==
    /\ leader /\ leader'=FALSE /\ Clear
    /\ UNCHANGED <<configuration,tip,durable,localCommit,first,former>>
Restart ==
    /\ durable=tip /\ leader'=FALSE /\ localCommit'=0 /\ Clear
    /\ UNCHANGED <<configuration,tip,durable,first,former>>
\* A request or matching ACK can enable Drain inside the same core step.
\* No client can interleave with that internal transition.
LearnersReady == target#{} /\ (target \subseteq voters \/ caught>=goal)
Data ==
    /\ leader /\ Member /\ Open /\ tip<MaxIndex
    /\ Admit(stage) /\ ~LearnersReady
    /\ tip'=tip+1
    /\ UNCHANGED <<configuration,durable,localCommit,first,leader,former,learning>>
Persist(k) ==
    /\ k \in (durable+1)..tip /\ durable'=k
    /\ UNCHANGED <<configuration,tip,localCommit,first,leader,former,learning>>

\* caught is a lower bound on the durable matches of all added learners.
\* With no new learner the catch-up test succeeds immediately.
Request(s) ==
    /\ Ready /\ Open /\ stage=Stable /\ s#voters
    /\ target'=s /\ goal'=tip /\ through'=tip /\ caught'=0
    /\ UNCHANGED <<configuration,replica>>
Match(k) ==
    /\ leader /\ stage=CatchingUp /\ caught<k /\ k<=tip
    /\ caught'=k /\ UNCHANGED <<configuration,replica,target,through,goal>>
Drain ==
    /\ Ready /\ stage=CatchingUp /\ LearnersReady
    /\ through'=0 /\ UNCHANGED <<configuration,replica,target,caught,goal>>
Write ==
    /\ Ready /\ durable=tip /\ tip<MaxIndex
    /\ tip'=tip+1 /\ position'=tip+1 /\ priorPos'=position /\ Clear
    /\ UNCHANGED <<certified,durable,localCommit,first,leader>>
AppendJoint ==
    /\ stage=Draining /\ Write
    /\ joint'=target /\ voters'=voters /\ former'={}
AppendFinal ==
    /\ stage=JointCommitted /\ Write
    /\ voters'=joint /\ joint'={} /\ former'=voters

\* The replication window supplies the matching durable signers at k.
\* Remote voters can form both majorities without the local disk.
Commit(k,signers) ==
    /\ leader /\ Open /\ k>localCommit /\ first<=k /\ k<=tip
    /\ (Self \in signers => k<=durable)
    /\ Majority(voters,signers) /\ (joint#{} => Majority(joint,signers))
    /\ certified'=k /\ localCommit'=k
    /\ leader'=IF Member \/ k<position THEN TRUE ELSE FALSE
    /\ UNCHANGED <<voters,joint,position,priorPos,tip,durable,first,former,learning>>
Next ==
    \/ Win \/ Lose \/ Restart \/ Data \/ Drain \/ AppendJoint \/ AppendFinal
    \/ \E s \in Choices : Request(s)
    \/ \E k \in 1..tip :
          Persist(k) \/ Match(k) \/ \E s \in SUBSET Nodes : Commit(k,s)
Spec == Init /\ [][Next]_vars

Inv ==
    /\ Params /\ voters \in Choices /\ joint \in Choices \cup {{}}
    /\ position \in 0..tip /\ priorPos \in 0..position /\ priorPos<=certified
    /\ tip \in Nat /\ durable \in 0..tip /\ certified \in 0..tip
    /\ localCommit \in 0..certified /\ first \in 0..tip
    /\ (leader => first>0 /\ (localCommit=certified \/ certified<first))
    /\ (leader /\ ~Member => joint={} /\ localCommit<position)
    /\ through \in 0..tip /\ caught \in 0..tip
    /\ IF target={} THEN Idle
       ELSE /\ target \in Choices /\ target#voters /\ joint={} /\ leader /\ Member
            /\ first<=localCommit /\ position<=localCommit
            /\ goal \in 1..tip /\ (through=0 \/ through=goal)
            /\ (through=0 => target \subseteq voters \/ caught>=goal)
Safe == /\ A!Safe
        /\ (stage=Draining => position<=localCommit /\ joint={} /\ target#{} /\
                              (target \subseteq voters \/ caught>=goal))
        /\ (stage=JointCommitted => position<=localCommit /\ joint#{})
        /\ (leader /\ ~Member => stage=FinalPending)
=============================================================================

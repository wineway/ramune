--------------------------- MODULE MembershipProof ---------------------------
EXTENDS Membership, Quorums

THEOREM Stages ==
    ASSUME Inv
    PROVE /\ Safe
          /\ (stage=Stable => joint={} /\ position<=localCommit /\ target={})
          /\ (stage=CatchingUp => target#{} /\ through=goal /\ through>0)
          /\ (stage=FinalPending => joint={} /\ localCommit<position)
<1>1. voters#{} BY SMT DEF Inv, Params
<1>2. A!Safe BY <1>1, SMT DEF Inv, A!Safe, Sets, Successor
<1>3. CASE target={}
    BY <1>2,<1>3, SMT DEF Inv, Safe, stage, Stage, Stable, CatchingUp, Draining,
                            JointPending, JointCommitted, FinalPending
<1>4. CASE target#{}
    BY <1>2,<1>4, SMT DEF Inv, Safe, stage, Stage, Stable, CatchingUp, Draining,
                            JointPending, JointCommitted, FinalPending
<1> QED BY <1>3,<1>4

THEOREM DataAdmission ==
    ASSUME Inv, Data
    PROVE /\ Self \in voters \cup joint /\ position<=durable
          /\ (joint#{} => position>localCommit)
          /\ (target#{} => stage=CatchingUp /\ caught<goal /\ goal'=goal)
    BY SMT DEF Inv, Data, Admit, Member, Open, LearnersReady, learning, stage, Stage,
               CatchingUp, Draining, JointCommitted

THEOREM JointStep ==
    ASSUME Inv, AppendJoint
    PROVE Inv' /\ A!Change(tip+1,target) /\ target \in SUBSET Nodes /\
          (target \subseteq voters \/ caught>=goal)
<1>1. position<=localCommit /\ joint={} /\ target#{} /\
       (target \subseteq voters \/ caught>=goal) BY Stages DEF Safe, AppendJoint
<1>2. Inv' BY <1>1, SMT DEF Inv, AppendJoint, Write, Ready, Clear, Idle, Member
<1> QED BY <1>1,<1>2, SMT DEF Params, Inv, AppendJoint, Write, A!Change, A!Published, Sets, Successor

THEOREM FinalStep ==
    ASSUME Inv, AppendFinal
    PROVE Inv' /\ A!Change(tip+1,joint) /\ joint \in SUBSET Nodes
<1>1. position<=localCommit /\ joint#{} BY Stages DEF Safe, AppendFinal
<1>2. Inv' BY <1>1, SMT DEF Inv, AppendFinal, Write, Ready, Clear, Idle, Member
<1> QED BY <1>1,<1>2, SMT DEF Params, Inv, AppendFinal, Write, A!Change, A!Published, Sets, Successor

\* Ready requires an actual commitment from this leadership term. This
\* supplies the bound used by PublishedAt in ConfigurationHistory.
THEOREM PublicationEvidence ==
    ASSUME Inv, AppendJoint \/ AppendFinal
    PROVE /\ first \in 1..certified /\ localCommit=certified /\ tip=durable
          /\ Published(position,tip+1,Successor(voters,joint),Successor(voters',joint'),
                       certified,Sets(voters',joint'))
    BY JointStep, FinalStep, SMT DEF Inv, AppendJoint, AppendFinal, Write, Ready,
               A!Change, A!Published, Published, Successor, Sets

\* Adjacent families share a finite electorate even for disjoint endpoints.
THEOREM OverlapOnChange ==
    ASSUME Inv, AppendJoint \/ AppendFinal, NEW a, NEW b,
           Quorum(Sets(voters,joint),a), Quorum(Sets(voters',joint'),b)
    PROVE \E n \in a : n \in b
<1>1. Successor(voters,joint) \in Sets(voters,joint)
    BY SMT DEF Successor, Sets
<1>2. Successor(voters,joint) \in Sets(voters',joint')
    BY JointStep, FinalStep DEF A!Change, A!Published
<1>3. Successor(voters,joint) \subseteq Nodes /\ IsFiniteSet(Nodes)
    BY SMT DEF Inv, Params, Successor
<1>4. IsFiniteSet(Successor(voters,joint)) BY <1>3, FS_Subset
<1> QED BY <1>1,<1>2,<1>4, Adjacent

THEOREM DirectCommit ==
    ASSUME Inv, NEW k \in 1..tip, NEW s \in SUBSET Nodes, Commit(k,s)
    PROVE Inv' /\ A!Advance(k,s) /\ (k>=position /\ ~Member => ~leader')
<1>1. certified<k BY SMT DEF Inv, Commit
<1>2. Quorum(Sets(voters,joint),s) BY SMT DEF Commit, Sets, Quorum
<1>3. A!Advance(k,s) BY <1>1,<1>2, SMT DEF Commit, A!Advance, Sets, Successor
<1> QED BY <1>3, SMT DEF Inv, Commit, Member, Idle, learning

THEOREM Hidden ==
    ASSUME Inv, UNCHANGED configuration
    PROVE UNCHANGED A!vars
    BY DEF configuration, A!vars, Sets, Successor

THEOREM Step ==
    ASSUME Inv, Next PROVE Inv' /\ [A!Next]_A!vars
<1>1. CASE Win
    <2>1. stage=FinalPending => joint={} /\ localCommit<position BY Stages
    <2>2. Inv' BY <1>1,<2>1, SMT DEF Inv, Win, Member, configuration, learning, Idle
    <2> QED BY <1>1,<2>2, Hidden DEF Win
<1>2. CASE Lose \/ Restart \/ Data
    <2>1. Inv' BY <1>2, SMT DEF Inv, Lose, Restart, Data, Clear, Idle, configuration,
                                 learning, Member
    <2> QED BY <1>2,<2>1, Hidden DEF Lose, Restart, Data
<1>3. CASE Drain
    <2>1. target#{} /\ through=goal BY <1>3, Stages DEF Drain
    <2>2. Inv' BY <1>3,<2>1, SMT DEF Inv, Drain, LearnersReady, replica, configuration, Member
    <2> QED BY <1>3,<2>2, Hidden DEF Drain
<1>4. CASE \E s \in Choices : Request(s)
    <2>1. PICK s \in Choices : Request(s) BY <1>4
    <2>2. joint={} /\ position<=localCommit BY <2>1, Stages DEF Request
    <2>3. Inv' BY <2>1,<2>2, SMT DEF Params, Inv, Request, Ready, replica,
                                      configuration, Member, Idle
    <2> QED BY <2>1,<2>3, Hidden DEF Request
<1>5. CASE \E k \in 1..tip : Persist(k) \/ Match(k)
    <2>1. PICK k \in 1..tip : Persist(k) \/ Match(k) BY <1>5
    <2>2. stage=CatchingUp => target#{} /\ through>0 BY Stages
    <2>3. Inv' BY <2>1,<2>2, SMT DEF Inv, Match, Persist, replica, configuration,
                                      learning, Member, Idle
    <2> QED BY <2>1,<2>3, Hidden DEF Match, Persist
<1>6. CASE AppendJoint \/ AppendFinal
    <2>1. tip+1 \in Nat BY SMT DEF Inv
    <2>2. Inv' /\ (\E s \in SUBSET Nodes : A!Change(tip+1,s))
          BY <1>6, JointStep, FinalStep
    <2> QED BY <2>1,<2>2 DEF A!Next
<1>7. CASE \E k \in 1..tip : \E s \in SUBSET Nodes : Commit(k,s)
    <2>1. PICK k \in 1..tip : \E s \in SUBSET Nodes : Commit(k,s) BY <1>7
    <2>2. PICK s \in SUBSET Nodes : Commit(k,s) BY <2>1
    <2>3. Inv' /\ A!Advance(k,s) BY <2>1,<2>2, DirectCommit
    <2>4. k \in Nat BY <2>1, SMT DEF Inv
    <2> QED BY <2>2,<2>3,<2>4 DEF A!Next
<1> QED BY <1>1,<1>2,<1>3,<1>4,<1>5,<1>6,<1>7 DEF Next

THEOREM MembershipRefinement == Spec => A!Spec /\ []Safe
<1>1. Init => Inv /\ A!Init
    BY SMT DEF Init, Inv, Idle, Params, A!Init, Sets, Successor
<1>2. Inv /\ [Next]_vars => Inv' /\ [A!Next]_A!vars
    BY Step, Hidden DEF vars, Inv, configuration, replica, learning, Idle, Member
<1>3. Inv => Safe BY Stages
<1> QED BY <1>1,<1>2,<1>3, PTL DEF Spec, A!Spec
=============================================================================

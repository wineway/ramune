----------------------- MODULE ConfigurationHistory ------------------------
EXTENDS Certificates
CONSTANT CfgIndex
\* A log projection computed at each position. A copied configuration
\* carries its author's position and predecessor. Only its author has
\* to exhibit a direct commit made before appending the configuration.
InitialFamily(c) ==
    /\ CfgIndex[c][0]=0 /\ Previous[c][0]=0 /\ Family[c][0]={Genesis}
PublishedAt(c,k,d) ==
    /\ Owner[d]=c /\ Cap[d]<k
    /\ Published(Previous[c][k],k,Dest(c,k-1),Dest(c,k),Pos[d],Family[c][k])
Record(c,k) ==
    IF CfgIndex[c][k]=k
    THEN /\ Previous[c][k]=CfgIndex[c][k-1]
         /\ IsFiniteSet(Dest(c,k)) /\ Family[c][k]={Dest(c,k-1),Dest(c,k)}
         /\ IF k>Tail[c] THEN \E d \in D : PublishedAt(c,k,d)
            ELSE LET a == W[c][k]
                 IN CfgIndex[a][k]=k /\ Previous[a][k]=Previous[c][k]
    ELSE /\ CfgIndex[c][k]=CfgIndex[c][k-1] /\ Previous[c][k]=Previous[c][k-1]
         /\ Dest(c,k)=Dest(c,k-1) /\ Family[c][k]=Family[c][k-1]
\* A given leader appends without truncation and only records advances.
Increasing == \A d,q \in D : Owner[d]=Owner[q] /\ Cap[d]<Cap[q] => Pos[d]<Pos[q]
Recorded ==
    /\ IsFiniteSet(Genesis) /\ Increasing
    /\ \A c \in E : InitialFamily(c) /\ \A k \in 1..Tip[c] : Record(c,k)

\* An entry at a compacted position still has the same logical contents.
LogContents(logs) == \A c \in E : \A i \in 1..Tip[c] :
    logs[c][i]=logs[W[c][i]][i]

HistoryInputs == /\ Shape /\ Born /\ Received /\ Endpoints
                 /\ DurableVotes /\ Recorded /\ Ballots /\ Media
============================================================================

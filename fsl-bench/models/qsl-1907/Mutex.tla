------------------------------- MODULE Mutex --------------------------------
EXTENDS Naturals

CONSTANT N
Participants == 1..N

VARIABLES owner, pc
vars == <<owner, pc>>

Init ==
    /\ owner = 0
    /\ pc \in [Participants -> {"idle"}]

Request(i) ==
    /\ pc[i] = "idle"
    /\ pc' = [pc EXCEPT ![i] = "waiting"]
    /\ UNCHANGED owner

Enter(i) ==
    /\ owner = 0
    /\ pc[i] = "waiting"
    /\ owner' = i
    /\ pc' = [pc EXCEPT ![i] = "critical"]

Exit(i) ==
    /\ owner = i
    /\ pc[i] = "critical"
    /\ owner' = 0
    /\ pc' = [pc EXCEPT ![i] = "idle"]

Next ==
    \/ \E i \in Participants : Request(i)
    \/ \E i \in Participants : Enter(i)
    \/ \E i \in Participants : Exit(i)

TypeOK ==
    /\ owner \in {0} \cup Participants
    /\ pc \in [Participants -> {"idle", "waiting", "critical"}]

MutualExclusion ==
    \A i, j \in Participants : i # j => ~(pc[i] = "critical" /\ pc[j] = "critical")

OwnerAgreement == \A i \in Participants : pc[i] = "critical" => owner = i
ThreeFieldSafety == pc[1] = "critical" => (owner = 1 /\ pc[2] # "critical")
NeverOwnerOne == owner # 1

Spec == Init /\ [][Next]_vars

=============================================================================

------------------------------- MODULE Mutex -------------------------------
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

Reset ==
    /\ owner # 0 \/ \E i \in Participants : pc[i] # "idle"
    /\ owner' = 0
    /\ pc' = [i \in Participants |-> "idle"]

Next ==
    \/ \E i \in Participants : Request(i)
    \/ \E i \in Participants : Enter(i)
    \/ \E i \in Participants : Exit(i)
    \/ Reset

TypeOK ==
    /\ owner \in {0} \cup Participants
    /\ pc \in [Participants -> {"idle", "waiting", "critical"}]

MutualExclusion ==
    \A i, j \in Participants : i # j => ~(pc[i] = "critical" /\ pc[j] = "critical")

Spec == Init /\ [][Next]_vars

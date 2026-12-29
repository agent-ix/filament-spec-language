------------------------------- MODULE Hanoi --------------------------------
EXTENDS Naturals

CONSTANT N
Disks == 1..N
Pegs == {0, 1, 2}

VARIABLE tower
vars == <<tower>>

Init == tower \in [Disks -> {0}]

Move(disk, destination) ==
    /\ destination \in Pegs
    /\ tower[disk] # destination
    /\ \A smaller \in 1..(disk - 1) :
          tower[smaller] # tower[disk] /\ tower[smaller] # destination
    /\ tower' = [tower EXCEPT ![disk] = destination]

Next ==
    \E disk \in Disks : \E destination \in Pegs : Move(disk, destination)

TypeOK == tower \in [Disks -> Pegs]
HanoiInvariant == TypeOK
Spec == Init /\ [][Next]_vars

=============================================================================

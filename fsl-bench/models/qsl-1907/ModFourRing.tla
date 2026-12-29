----------------------------- MODULE ModFourRing ----------------------------
EXTENDS Naturals

CONSTANT N
Cells == 1..N

VARIABLE ring
vars == <<ring>>

Init == ring \in [Cells -> {0}]

Advance(cell) ==
    /\ cell \in Cells
    /\ ring' = [ring EXCEPT ![cell] = IF @ = 3 THEN 0 ELSE @ + 1]

Next == \E cell \in Cells : Advance(cell)

TypeOK == ring \in [Cells -> {0, 1, 2, 3}]
RingInvariant == TypeOK
Spec == Init /\ [][Next]_vars

=============================================================================

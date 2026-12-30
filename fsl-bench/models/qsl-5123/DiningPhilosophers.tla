------------------------ MODULE DiningPhilosophers ------------------------
\* SPDX-License-Identifier: AGPL-3.0-or-later

EXTENDS Naturals

CONSTANT
    \* @type: Int;
    N

VARIABLES
    \* @type: Int -> Int;
    stages,
    \* @type: Int -> Int;
    forks

Seats == 1..N
Right(p) == IF p = N THEN 1 ELSE p + 1

Init == /\ stages = [p \in Seats |-> 0]
        /\ forks = [p \in Seats |-> 0]

TakeLeft(p) ==
    /\ stages[p] = 0
    /\ forks[p] = 0
    /\ stages' = [stages EXCEPT ![p] = 1]
    /\ forks' = [forks EXCEPT ![p] = 1]

TakeRight(p) ==
    /\ stages[p] = 1
    /\ forks[Right(p)] = 0
    /\ stages' = [stages EXCEPT ![p] = 2]
    /\ forks' = [forks EXCEPT ![Right(p)] = 1]

PutBoth(p) ==
    /\ stages[p] = 2
    /\ stages' = [stages EXCEPT ![p] = 0]
    /\ forks' = [forks EXCEPT ![p] = 0, ![Right(p)] = 0]

Next == \E p \in Seats : TakeLeft(p) \/ TakeRight(p) \/ PutBoth(p)

NoGoal == \E p \in Seats : stages[p] /= 1

=============================================================================

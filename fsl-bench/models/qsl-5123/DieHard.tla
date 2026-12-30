------------------------------ MODULE DieHard ------------------------------
\* SPDX-License-Identifier: AGPL-3.0-or-later

EXTENDS Naturals

CONSTANTS
    \* @type: Int;
    SmallCapacity,
    \* @type: Int;
    LargeCapacity,
    \* @type: Int;
    Target

VARIABLES
    \* @type: Int;
    small,
    \* @type: Int;
    large

Init == /\ small = 0
        /\ large = 0

FillSmall == /\ small < SmallCapacity
             /\ small' = SmallCapacity
             /\ UNCHANGED large

FillLarge == /\ large < LargeCapacity
             /\ large' = LargeCapacity
             /\ UNCHANGED small

EmptySmall == /\ small > 0
              /\ small' = 0
              /\ UNCHANGED large

EmptyLarge == /\ large > 0
              /\ large' = 0
              /\ UNCHANGED small

Transfer(from, space) == IF from <= space THEN from ELSE space

PourSmall ==
    LET amount == Transfer(small, LargeCapacity - large)
    IN  /\ amount > 0
        /\ small' = small - amount
        /\ large' = large + amount

PourLarge ==
    LET amount == Transfer(large, SmallCapacity - small)
    IN  /\ amount > 0
        /\ large' = large - amount
        /\ small' = small + amount

Next == FillSmall \/ FillLarge \/ EmptySmall \/ EmptyLarge \/ PourSmall \/ PourLarge

NoGoal == large /= Target

=============================================================================

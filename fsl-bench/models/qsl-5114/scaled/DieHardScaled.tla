(* SPDX-License-Identifier: MIT *)
(* Copyright (c) 2016: The TLA+ project and other contributors. *)
-------------------------- MODULE DieHardScaled --------------------------
EXTENDS Naturals

CONSTANTS SmallCapacity, LargeCapacity, Target
ASSUME SmallCapacity \in Nat \ {0}
ASSUME LargeCapacity \in Nat \ {0}
ASSUME Target \in 1..LargeCapacity

VARIABLES small, large
vars == <<small, large>>

TypeOK == /\ small \in 0..SmallCapacity
         /\ large \in 0..LargeCapacity

Init == /\ small = 0
        /\ large = 0

FillSmall == /\ small < SmallCapacity
             /\ small' = SmallCapacity
             /\ large' = large

FillLarge == /\ large < LargeCapacity
             /\ large' = LargeCapacity
             /\ small' = small

EmptySmall == /\ small > 0
              /\ small' = 0
              /\ large' = large

EmptyLarge == /\ large > 0
              /\ large' = 0
              /\ small' = small

PourSmall ==
    LET amount == IF small <= LargeCapacity - large THEN small ELSE LargeCapacity - large
    IN  /\ amount > 0
        /\ small' = small - amount
        /\ large' = large + amount

PourLarge ==
    LET amount == IF large <= SmallCapacity - small THEN large ELSE SmallCapacity - small
    IN  /\ amount > 0
        /\ large' = large - amount
        /\ small' = small + amount

Next == FillSmall \/ FillLarge \/ EmptySmall \/ EmptyLarge \/ PourSmall \/ PourLarge
Spec == Init /\ [][Next]_vars
NotSolved == large # Target

=============================================================================

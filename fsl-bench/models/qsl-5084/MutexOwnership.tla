--------------------------- MODULE MutexOwnership ----------------------------
EXTENDS Mutex, TLAPS

ASSUME N \in Nat \ {0}

Inductive == TypeOK /\ OwnerAgreement

THEOREM OwnershipSafety == Spec => []OwnerAgreement
<1>1. Init => Inductive
    BY SMT DEF Init, Inductive, TypeOK, OwnerAgreement, Participants
<1>2. Inductive /\ [Next]_vars => Inductive'
    <2>1. \A i \in Participants : Inductive /\ Request(i) => Inductive'
        BY SMT DEF Inductive, TypeOK, OwnerAgreement, Request
    <2>2. \A i \in Participants : i # 0 BY SMT DEF Participants
    <2>3. \A i \in Participants : Inductive /\ Enter(i) => Inductive'
        BY <2>2, SMT DEF Inductive, TypeOK, OwnerAgreement, Enter
    <2>4. \A i \in Participants : Inductive /\ Exit(i) => Inductive'
        BY SMT DEF Inductive, TypeOK, OwnerAgreement, Exit
    <2>5. Inductive /\ UNCHANGED vars => Inductive'
        BY SMT DEF Inductive, TypeOK, OwnerAgreement, vars
    <2> QED BY <2>1, <2>3, <2>4, <2>5 DEF Next
<1>3. []Inductive => []OwnerAgreement
    BY PTL DEF Inductive
<1> QED
    BY <1>1, <1>2, <1>3, PTL DEF Spec

=============================================================================

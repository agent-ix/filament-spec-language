--------------------------- MODULE TwoPhaseCommit ---------------------------
EXTENDS Naturals

CONSTANT N
Participants == 1..N

VARIABLES coordinator, participants
vars == <<coordinator, participants>>

Init ==
    /\ coordinator = "init"
    /\ participants \in [Participants -> {"init"}]

Prepare ==
    /\ coordinator = "init"
    /\ coordinator' = "prepared"
    /\ UNCHANGED participants

Commit ==
    /\ coordinator = "prepared"
    /\ \A i \in Participants : participants[i] = "ready"
    /\ coordinator' = "committed"
    /\ UNCHANGED participants

Abort ==
    /\ coordinator = "prepared"
    /\ coordinator' = "aborted"
    /\ UNCHANGED participants

ParticipantReady(i) ==
    /\ coordinator = "prepared"
    /\ participants[i] = "init"
    /\ participants' = [participants EXCEPT ![i] = "ready"]
    /\ UNCHANGED coordinator

ParticipantCommit(i) ==
    /\ coordinator = "committed"
    /\ participants[i] = "ready"
    /\ participants' = [participants EXCEPT ![i] = "committed"]
    /\ UNCHANGED coordinator

ParticipantAbort(i) ==
    /\ coordinator = "aborted"
    /\ participants[i] \in {"init", "ready"}
    /\ participants' = [participants EXCEPT ![i] = "aborted"]
    /\ UNCHANGED coordinator

Next ==
    \/ Prepare
    \/ Commit
    \/ Abort
    \/ \E i \in Participants : ParticipantReady(i)
    \/ \E i \in Participants : ParticipantCommit(i)
    \/ \E i \in Participants : ParticipantAbort(i)

TypeOK ==
    /\ coordinator \in {"init", "prepared", "committed", "aborted"}
    /\ participants \in [Participants -> {"init", "ready", "committed", "aborted"}]

DecisionSafety ==
    /\ \A i \in Participants : participants[i] = "committed" => coordinator = "committed"
    /\ \A i \in Participants : participants[i] = "aborted" => coordinator = "aborted"

TypeSafety == TypeOK /\ DecisionSafety

ThreeFieldSafety ==
    (participants[1] = "committed" /\ participants[2] = "committed")
        => coordinator = "committed"

CommittedTerminal ==
    /\ coordinator = "committed"
    /\ \A i \in Participants : participants[i] = "committed"

AbortedTerminal ==
    /\ coordinator = "aborted"
    /\ \A i \in Participants : participants[i] = "aborted"

TerminalIsClosed == (CommittedTerminal \/ AbortedTerminal) => ~(ENABLED Next)
NeverCommittedTerminal == ~CommittedTerminal
NeverAbortedTerminal == ~AbortedTerminal

Spec == Init /\ [][Next]_vars

=============================================================================

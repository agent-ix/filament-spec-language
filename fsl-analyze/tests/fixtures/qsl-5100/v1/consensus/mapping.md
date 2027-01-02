---
type: reference
---

# Shared-coin consensus, two processes and K = 2

[Analyze](analyze.json) asks whether every scheduler gives both participants
a probability of at least `49/128` of deciding one together. The minimum is
exactly `49/128`. This is objective C2 for value one in the
[PRISM shared-coin study](https://www.prismmodelchecker.org/casestudies/consensus_prism.php).

The [native unit](model.native) and [Storm model](reference.prism) keep
the three separately schedulable actions of each participant. The scheduler
can run the other participant after a draw or after a counter update.

| Local phase | Meaning |
| --- | --- |
| 0 | Ready for a fair coin draw |
| 1, 2 | Pending decrement, pending increment |
| 3 | Counter updated, decision still pending |
| 4, 5 | Decided zero, decided one |

The shared counter starts at 6. A read at or below 2 decides zero, a read
at or above 10 decides one, and an interior read returns to phase 0.
Both decisions persist. The guards on counter updates preserve the legal
0–12 range. When a participant leaves the interior, at most one other
update is outstanding, so the reachable range is 1–11.

The [property](reference.props) minimizes the probability of eventually
reaching two phase-5 decisions. It counts disagreement as failure. Storm's
sparse MDP has 272 states, 400 choices and 492 transitions including the
terminal loops.

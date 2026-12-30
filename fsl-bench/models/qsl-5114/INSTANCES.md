# Finite model instances

This file records the initial valuations and bounds used by each `.cfg`. The
TLA operators remain the executable source of initialization and transition
semantics; these values define the matching finite FSL input instances.

| Model | Initial state / initial-state set | Finite bounds |
| --- | --- | --- |
| Hanoi | `disk0 = disk1 = disk2 = 0` | 3 disks; each peg in `{0,1,2}` |
| Die Hard | `big = 0`, `small = 0` | jug capacities 5 and 3 |
| Coffee Can | every `{black,white}` pair with each count in `0..4` and total in `1..4` | `MaxBeanCount = 4` |
| Dining Philosophers | each philosopher holds `{}`; available forks `{1,2,3}` | 3 philosophers; forks are `1..3` |
| Dijkstra mutex | `b = c = [p \in Proc |-> TRUE]`; `k \in Proc`; each `pc[p] = "Li0"`; `temp[p] = defaultInitValue` | `Proc = {p1,p2}` |
| EWD426 token ring | every `c \in [0..2 -> 0..2]` | `N = 3`, `M = 3`; selected safety property `TypeOK` |
| PaxosCommit | RM `working`; acceptor has `mbal=0`, `bal=-1`, `val="none"`; no messages | RM `{r1}`, acceptor `{a1}`, ballots `{0,1}`, majority `{{a1}}` |
| Resource allocator | each client has no request and holds no resource | clients `{c1,c2}`, resource `{r1}` |
| German cache | each cache is `I/NoData`; all channels are `Empty/NoData`; `invSet=shrSet={}`; `exGntd=FALSE`; `curCmd=Empty`; `curPtr=NoNode`; `memData=auxData=d` for arbitrary `d` in `DATA` | nodes `{n1,n2}`, data `{d1,d2}` |
| Blocking Queue | empty buffer and empty wait set | 2 producers, 2 consumers, capacity 1 |
| Paxos | the upstream `Paxos.Init`: no messages, `maxBal=-1`, `maxVBal=-1`, and `maxVal=None` | one acceptor, one value, ballots `0..1` |
| Raft | upstream `Init`: term 1, follower, `Nil` vote, empty logs/messages/elections, zero commit index | 1 server; empty value set/logs; terms `<=2`; commit index 0; at most one message key and one copy. This disables self `AppendEntries` and client requests; vote RPCs, timeout, restart, network drop and election remain represented. |

`Stab` is not claimed for EWD426: round 8 allows a safety subset only for that
family. Deadlock checks are not used as a proxy for a labelled no-op action.

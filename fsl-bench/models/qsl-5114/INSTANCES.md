# Finite model instances

This file maps each FSL source to its executable
`filament.state.snapshot/v1` initial-state documents under `initials/`, and
records the finite bounds used by its paired `.cfg`. Snapshot model, object
type and population identities use the `example/qsl-5114/<slug>` namespace.
Alternative initial documents for one modeled object retain the same object
key so paths that converge can identify the same state object.
Hanoi, Die Hard and Coffee Can have `native-analyze/1` request artifacts in
`requests/`, each with a separate native model unit and importing rule
program. Coffee Can lists all fourteen initial documents in both
`subject.initial_states` and `subject.universes`.

| Model | FSL initial-state documents | Initial state / initial-state set | Finite bounds |
| --- | --- | --- | --- |
| Hanoi | `initials/hanoi-00.json` | `disk0 = disk1 = disk2 = 0` | 3 disks; each peg in `{0,1,2}` |
| Die Hard | `initials/die-hard-00.json` | `big = 0`, `small = 0` | jug capacities 5 and 3 |
| Coffee Can | `initials/coffee-can-00.json` through `coffee-can-13.json` | every `{black,white}` pair with each count in `0..4` and total in `1..4` | `MaxBeanCount = 4` |
| Dining Philosophers | `initials/dining-philosophers-00.json` | each philosopher holds `{}`; available forks `{1,2,3}` | 3 philosophers; forks are `1..3` |
| Dijkstra mutex | `initials/dijkstra-mutex-00.json`, `initials/dijkstra-mutex-01.json` | `b = c = [p \in Proc |-> TRUE]`; `k \in Proc`; each `pc[p] = "Li0"`; `temp[p] = defaultInitValue` (FSL code 0) | `Proc = {p1,p2}`; temp codes 1/2 encode process values and 3/4/5 encode `{}`, `{p1}`, `{p2}` |
| EWD426 token ring | `initials/token-ring-00.json` through `initials/token-ring-26.json` | every `c \in [0..2 -> 0..2]` | `N = 3`, `M = 3`; selected safety property `TypeOK` |
| PaxosCommit | `initials/paxos-commit-00.json` | RM `working`; acceptor has `mbal=0`, `bal=-1`, `val="none"`; no messages | RM `{r1}`, acceptor `{a1}`, ballots `{0,1}`, majority `{{a1}}` |
| Resource allocator | `initials/simple-allocator-00.json` | each client has no request and holds no resource | clients `{c1,c2}`, resource `{r1}` |
| German cache | `initials/german-cache-00.json`, `initials/german-cache-01.json` | each cache is `I/NoData`; all channels are `Empty/NoData`; `invSet=shrSet={}`; `exGntd=FALSE`; `curCmd=Empty`; `curPtr=NoNode`; `memData=auxData=d` for each `d` in `DATA` | nodes `{n1,n2}`, data `{d1,d2}` |
| Blocking Queue | `initials/blocking-queue-00.json` | empty buffer and empty wait set | 2 producers, 2 consumers, capacity 1 |
| Paxos | `initials/paxos-00.json` | the upstream `Paxos.Init`: no messages, `maxBal=-1`, `maxVBal=-1`, and `maxVal=None` | one acceptor, one value, ballots `0..1` |
| Raft | `initials/raft-00.json` | upstream `Init`: term 1, follower, `Nil` vote, empty logs/messages/elections, zero commit index | 1 server; empty value set/logs; terms `<=2`; commit index 0; at most one message key and one copy. This disables self `AppendEntries` and client requests; vote RPCs, timeout, restart, network drop and election remain represented. |

## Scaled run inputs

Run `cargo run --locked -j 4 -p fsl-bench --bin fsl-bench-scale-corpus -- <output-dir>`
to materialize the corresponding `native-analyze/1` request, separated model
unit and rule program, and exact initial-state documents. The output directory
is an input staging area and is not checked in; source modules and TLC configs
are in `scaled/`.

| Model | TLC config | FSL input case | Initial roots |
| --- | --- | --- | ---: |
| Hanoi, N=8 | `scaled/Hanoi-N8.cfg` | `hanoi-n8` | 1 |
| Hanoi, N=10 | `scaled/Hanoi-N10.cfg` | `hanoi-n10` | 1 |
| Hanoi, N=12 | `scaled/Hanoi-N12.cfg` | `hanoi-n12` | 1 |
| Die Hard, 11/17, target 6 | `scaled/DieHard-11-17-target-6.cfg` | `die-hard-11-17-target-6` | 1 |
| Die Hard, 89/144, target 4 | `scaled/DieHard-89-144-target-4.cfg` | `die-hard-89-144-target-4` | 1 |
| Coffee Can, max 64 | `scaled/CoffeeCan-64.cfg` | `coffee-can-max-64` | 2,144 |
| Coffee Can, max 128 | `scaled/CoffeeCan-128.cfg` | `coffee-can-max-128` | 8,384 |
| EWD426 Token Ring, N=6, M=5 | `scaled/TokenRing-N6-M5.cfg` | `token-ring-n6-m5` | 15,625 |
| Blocking Queue, 6/6, capacity 2 | `scaled/BlockingQueue-P6-C6-Cap2.cfg` | `blocking-queue-p6-c6-cap2` | 1 |

The Coffee Can and Token Ring request roots cover the complete TLA+ Init
domains, rather than one selected point. The queue scalar encodes every FIFO
sequence up to the configured capacity, preserving the public model's
append, head-removal, wait, and one-waiter notification transitions.

`Stab` is not claimed for EWD426: round 8 allows a safety subset only for that
family. Deadlock checks are not used as a proxy for a labelled no-op action.

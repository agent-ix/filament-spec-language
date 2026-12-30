# QSL-5114 finite TLC corpus

The public TLA+ sources in this directory are from these pinned upstream
revisions. License notices and the source headers are retained. Hanoi reuses
the repository's existing `../qsl-1907/Hanoi.tla` module.

| Source | Revision | License |
| --- | --- | --- |
| `tlaplus/Examples` | `edebd2a47f09eb49e8c5a2fe6ea02259bed252f2` | MIT, see `LICENSE-TLA-EXAMPLES.md` |
| `markusak/BlockingQueue` | `3be640c84d4d490f8af3910f07d6d85c450440ed` | MIT, see `LICENSE-BLOCKING-QUEUE.md` |
| `ongardie/raft.tla` | `6ecbdbcf1bcde2910367cdfd67f31b0bae447ddd` | CC BY 4.0, attribution in `raft.tla` |

Scaled configs reuse the same pinned TLA+ Examples `Hanoi.tla`,
`CoffeeCan.tla`, `TokenRing.tla` and `BlockingQueue.tla` modules listed above
or in the existing repository path `../qsl-1907/Hanoi.tla`. The added
`scaled/DieHardScaled.tla` is a parameterized bounded-instance form of the
public `DieHard.tla` transition relation in this directory; it changes only
fixed capacities and target from source literals to configuration constants.
The FSL input generator is a benchmark-only adapter and does not add a product
route.

The Paxos module's TLC copy omits proof-only `TLAPS` imports and the Voting to
Consensus refinement theorem instance. These declarations do not participate
in Paxos's state variables, initialization, transition relation, or selected
safety invariants. The executable safety relation remains the upstream
`Paxos`/`MCPaxos` relation.

The `.native` files are standalone finite FSL domain, operation and property
sources; executable initial valuations are the snapshot documents mapped in
`INSTANCES.md`. Hanoi, Die Hard and Coffee Can additionally have prepared
`native-analyze/1` requests. Each request selects a `native-model-unit/1`
domain source with `domain` immediately after the language declaration, a
separate importing rule program, and initial snapshot documents. The recorded
public Driver runs used its pre-pin FSL/CoreData dependencies and were refused
by that older FCD schema; they are not results from this branch's updated
pins. Post-pin public reruns are pending a Driver build consuming the merged
CoreData and FSL heads. The other nine families have no prepared request in
the accepted model-source form. `RESULTS.md` records this route status
separately from TLC results.

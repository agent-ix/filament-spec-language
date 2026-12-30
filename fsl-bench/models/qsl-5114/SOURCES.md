# QSL-5114 finite TLC corpus

The public TLA+ sources in this directory are from these pinned upstream
revisions. License notices and the source headers are retained. Hanoi reuses
the repository's existing `../qsl-1907/Hanoi.tla` module.

| Source | Revision | License |
| --- | --- | --- |
| `tlaplus/Examples` | `edebd2a47f09eb49e8c5a2fe6ea02259bed252f2` | MIT, see `LICENSE-TLA-EXAMPLES.md` |
| `markusak/BlockingQueue` | `3be640c84d4d490f8af3910f07d6d85c450440ed` | MIT, see `LICENSE-BLOCKING-QUEUE.md` |
| `ongardie/raft.tla` | `6ecbdbcf1bcde2910367cdfd67f31b0bae447ddd` | CC BY 4.0, attribution in `raft.tla` |

The Paxos module's TLC copy omits proof-only `TLAPS` imports and the Voting to
Consensus refinement theorem instance. These declarations do not participate
in Paxos's state variables, initialization, transition relation, or selected
safety invariants. The executable safety relation remains the upstream
`Paxos`/`MCPaxos` relation.

`Hanoi.native` and the other `*.native` files are finite FSL domain and
operation declarations. Their route column is recorded separately in
`RESULTS.md`:
the current `fsl` product has no model-state explorer request for these
standalone finite models, so no FSL result is represented as a passing check.

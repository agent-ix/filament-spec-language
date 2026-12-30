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

`Hanoi.native` and the other `*.native` files are standalone finite FSL
domain, operation and property sources. Their executable initial valuations
are the snapshot documents mapped in `INSTANCES.md`. `native-analyze/1`
accepts `semantic-ir/2.0.0` or `native-model-unit/1` model sources. The latter
uses a domain source with a `domain` declaration immediately after the
language declaration, a separate rule-program source importing that domain,
and initial snapshot documents. This corpus has combined `.native` domain and
rule sources and snapshots, but no prepared accepted-form request or
successful admission evidence. The public `fsl` executable is absent on
titan. `RESULTS.md` records this route status separately from TLC results.

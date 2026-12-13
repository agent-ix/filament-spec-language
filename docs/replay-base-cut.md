# Replay source boundaries

[ADR-039](../spec/decisions/ADR-039-split-fsl-replay-into-layered-crates.md)
assigns replay modules by longest matching prefix. The workspace has nine
replay roots in layer 6 of [ADR-011](../spec/decisions/ADR-011-stage-dag-and-dependency-architecture.md).

| Root | Owns | Source plan |
| --- | --- | --- |
| `fsl-replay-base` | Rank 0 wire data, limits, shared records and readers | [Base](../spec/architecture/replay-base-split.toml) |
| `fsl-replay-spine` | Rank 1 admission, compilation, call sites and unit lifecycle | [Spine](../spec/architecture/replay-spine-split.toml) |
| `fsl-replay-certificate-check` | Rank 2 independent certificate checks | [Certificate checks](../spec/architecture/replay-certificate-check-split.toml) |
| `fsl-replay-engine` | Rank 3 execution and protocol analysis | [Engine](../spec/architecture/replay-engine-split.toml) |
| `fsl-replay-clause` | Rank 4 clause execution | [Clause](../spec/architecture/replay-clause-split.toml) |
| `fsl-replay-settle` | Rank 4 settlement | [Settlement](../spec/architecture/replay-settle-split.toml) |
| `fsl-replay-outcome` | Rank 5 outcomes | [Outcome](../spec/architecture/replay-outcome-split.toml) |
| `fsl-replay-planner` | Rank 6 planning | [Planner](../spec/architecture/replay-planner-split.toml) |
| `fsl-replay` | Public facade | [Facade](../spec/architecture/replay-split.toml) |

The facade re-exports supported operations explicitly. Mixed parents register
their own children in each crate. Clause execution, protocol premises and
structure, the two clause reports and protocol settlement stay above the
spine. The engine implements `SettleProtocolAnalysis` for the lower settlement
record. Consumers that call `ProtocolAnalysisSettlement::of` import the trait
from `fsl_replay::protocol_analysis`.

For a cross-crate privacy error, first look for an existing public operation.
Keep evidence constructors private. Record each necessary internal interface
with its defining path and higher caller in [the item table](../spec/architecture/replay-split-items.toml).
The facade plan checks those rows and dependency direction. Each source plan
measures the largest strongly connected component in its own crate root.

Tests requiring a higher type compile with that layer. Shared test fixtures
and feature forwarding supply lower test data without a reverse dependency.
Run each package's default all-targets check separately. Exercise extraction
through the facade's `filament-extraction` feature.

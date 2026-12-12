# Replay source boundaries

[ADR-039](../decisions/ADR-039-split-fsl-replay-into-layered-crates.md)
assigns replay modules by longest matching prefix. The workspace has three
replay roots in layer 6 of [ADR-011](../decisions/ADR-011-stage-dag-and-dependency-architecture.md).

| Root | Owns | Source plan |
| --- | --- | --- |
| `fsl-replay-base` | Rank 0 wire data, limits, shared records and readers | [Base](replay-base-split.toml) |
| `fsl-replay-spine` | Rank 1 admission, compilation, call sites and unit lifecycle | [Spine](replay-spine-split.toml) |
| `fsl-replay` | Higher ranks and the public facade | [Facade](replay-split.toml) |

The facade re-exports supported operations explicitly. Mixed parents register
their own children in each crate. Clause execution, protocol premises and
structure, the two clause reports and protocol settlement stay above the
spine. The facade implements `SettleProtocolAnalysis` for the lower settlement
record. Consumers that call `ProtocolAnalysisSettlement::of` import the trait
from `fsl_replay::protocol_analysis`.

For a cross-crate privacy error, first look for an existing public operation.
Keep evidence constructors private. Record each necessary internal interface
with its defining path and higher caller in [the item table](replay-split-items.toml).
The facade plan checks those rows and dependency direction. Each source plan
measures the largest strongly connected component in its own crate root.

Tests requiring a higher type compile with that layer. Shared test fixtures
and feature forwarding supply lower test data without a reverse dependency.
Run each package's default all-targets check separately. Exercise extraction
through the facade's `filament-extraction` feature.

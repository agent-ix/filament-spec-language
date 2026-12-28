---
id: ADR-046
org: agent-ix
title: "Place a packed native CPU transition kernel behind EN-1"
type: ADR
relationships:
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-029
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/FR-294
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/FR-1070
    type: realizes_requirement
---
# ADR-046: Place a packed native CPU transition kernel behind EN-1

## Status

Proposed, 2026-12-26. Go for a bounded CPU safety/reachability implementation
proposal. Production adoption beyond that slice is deferred until FR-1070 and
NFR-147 evidence is available.

## Context

EN-1 currently explores finite checked models through FR-101 and settles
model-check outcomes under ADR-018. Successor generation can dominate this
work; a fixed finite state layout could replace repeated dynamic value walks
with packed integer operations. Warpspec demonstrates this technique for a
different language, but its published CPU results do not predict FSL results.

Three placements were considered. ADR-029 EB-6 specifies an AOT contract for
checked-entry evaluation through generated artifacts and a child-process
protocol; it does not establish a shipped `fsl-aot` crate. ADR-029 EB-7's
`fsl-jit` translates checked terms for scalar evaluation. EN-1 owns
state-space exploration, temporal product work, and verdict settlement.

## Decision

Put a packed native transition kernel behind the EN-1 engine provider. The
router automatically selects it for safety/reachability requests only when
the complete model and requested capability match the published native
profile; all other requests use the current exact reference engine. This is
internal provider routing, with no caller-visible engine selector. If native
preparation is invoked for an unsupported model or fails after selection, its
typed refusal or failure is returned; it does not silently switch engines.
Keep FR-101's search contract and ADR-018's result/replay contract
authoritative. The first slice is CPU-only and restricted to the explicitly
qualified finite-layout subset. Choose the crate boundary during
implementation design based on the existing dependency graph, with no reverse
dependency from `fsl-analyze` into the generator.

Do not implement this as a new `fsl-aot` target or as an `fsl-jit` mode. Those
seams prepare and run checked function/clause evaluation; a model explorer
needs graph traversal, visited-state policy, limits, and counterexample
replay. Reusing those names would obscure distinct contracts and make parity
and admission harder to review.

Keep liveness, fairness, symmetry, and temporal product search on their
existing exact path until separately qualified. Preflight route selection is
explicit and based on the support profile; do not fall back after native
preparation starts. Use EN-1 as the semantic reference and replay every
generated counterexample through the existing runtime.

The implementation boundary is `fsl-native-model`, an A-layer provider
consumed by `fsl-engine-explicit`. It depends on the packed-model API in
`fsl-eval` and on Cranelift directly; it has no dependency on `fsl-jit` or
`fsl-analyze`. `fsl-jit` remains the ADR-029 checked-term backend. Cranelift
components are exact-pinned to `0.137.3` in the workspace so the scalar and
model-specific providers share a reviewed backend release without sharing
their code-generation crate boundary. The generator's executable-memory
casts and module release remain confined to its own `exec` module; the EN-1
engine crate continues to forbid unsafe code.

## Consequences

The initial implementation can target state packing and successor generation
without replacing the engine's result and replay machinery. The narrow
support profile makes compile-time refusals visible and testable. The project
must maintain an explicit mapping from source constructs to finite layouts,
and generated code may cost more than it saves on small or low-successor
models. NFR-147 requires that preparation cost, warm search, memory, exact
parity, and axis-by-axis regressions all be reported.

## Alternatives Considered

- **Use `fsl-aot` behind ADR-029 EB-6.** This specifies generated artifacts and
  a toolchain boundary, but its current contract is checked-entry evaluation
  and child-process framing, not EN-1 graph traversal or replay. Reject for
  the first design.
- **Add a mode to `fsl-jit`.** This reuses the checked-term translator but
  couples scalar evaluation and whole-graph exploration despite different
  contracts and qualification evidence. Reject.
- **Replace EN-1 with a standalone explorer.** This risks changing canonical
  order, limits, liveness completeness, outcome strength, and replay. Reject
  unless an implementation proves the same contracts and remains routed as an
  EN-1 provider.
- **Keep only the existing interpreter.** This avoids compiler and refusal
  costs but does not test whether successor-heavy FSL workloads benefit from
  fixed finite layouts. Defer this choice if NFR-147's measured gate fails.

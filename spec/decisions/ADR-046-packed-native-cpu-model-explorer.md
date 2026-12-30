---
id: ADR-046
org: agent-ix
title: "Place a packed native CPU transition kernel behind EN-1"
type: ADR
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-1097
    type: realizes_requirement
  - target: ix://agent-ix/filament-spec-language/FR-127
    type: realizes_requirement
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

Use one runtime for checked rows, discovery, actions, predicates, products
and settlement under FR-1097 and FR-127. The evaluator kernel owns storage.
The evaluator binds layouts and accepts injected compiled actions and
predicates alongside interpreted ones. The engine kernel owns discovery,
history and product visitors. Explicit and specialist engines own their
semantics. Replay base owns the outcome and witness vocabulary. Replay
settlement owns the disposition and the analyzer composes the engine report.

Select each implementation before executing its prepared operation. A
capability decline preserves its typed reason and can select interpretation.
A failure after selection remains a failure. No provider owns a second
frontier. Specialization may change representation and execution strategy
while preserving the semantic contract and exact discovery order.

Production dependencies point from consumers to owners. The evaluator
imports neither JIT nor replay. Kernels import no specialist engine. Proof
IR imports neither analyzer nor explicit search. The TL adapter is on the
FSL side and TL imports no FSL crate. No new runtime crate is needed.

Construct every decisive witness as part of the method. Independent replay,
certificate checking and evidence writing require explicit selection.
Ordinary execution performs none of those optional steps.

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

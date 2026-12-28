---
id: FR-1071
org: agent-ix
title: "Preserve EN-1 safety settlement on a GPU"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-1095, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-127, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-951, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/ADR-021, type: depends_on }
---
# FR-1071: Preserve EN-1 safety settlement on a GPU

## Description

Where a GPU exploration target is qualified for an EN-1 safety item, EN-1 SHALL
settle the item through its existing verdict and evidence owner.

## Behavior

First qualify the finite, unreduced state fragments of reachable TP-1
invariants and deadlock freedom. For
deadlock freedom use the complete enabled set and the intended-terminal
predicate before inferring a violation. A future finite reachability route
must implement its declared quantification over initial states, including
the existing Possible route's witness per initial state and its settlement
and replay owners. Those cases remain on the current route. Cases that
require additional binding, temporal product, fairness, or
protocol loop-invariant and termination obligations remain on their existing
interpreter routes until independently qualified.

For a GPU safety run, the target SHALL finish and validate a parent's complete
candidate expansion before committing any successor or finding produced by
that expansion. This does not defer an invariant finding already produced by
checking an admitted state at that state's canonical position. For deadlock
checks, the complete expansion includes the parent's full enabled-transition
set. The target SHALL commit settled parent expansions and arbitrate findings
and terminal outcomes in the existing canonical parent and successor order,
regardless of device completion order. The target SHALL settle a staged stop
or operational failure only when its parent reaches its canonical commit
position, and SHALL NOT let that outcome supersede a finding, stop, or other
terminal outcome already settled at an earlier canonical position. If a
limit, deadline or cancellation
stops a parent's expansion before it is complete, the target SHALL discard
that parent's staged output and settle the matching incomplete result at that
parent's canonical position without evidence from that expansion. If a device
operation fails or returns a malformed tile, the target SHALL discard that
parent's staged output and settle the existing typed operational failure at
that parent's canonical position only if no earlier canonical outcome has
settled. This ordering rule applies only when the failed operation or
malformed result has a trustworthy parent identity. For a device-wide failure,
or a failure whose affected parent cannot be identified, the target SHALL
apply FR-1095's operational-failure, evidence-withholding, and poisoned-context
rules without assigning the failure to a parent position. A parent-local
operational failure also withholds the run's verdict and evidence as required
by FR-1095.

A requested reduction is eligible only when the target implements its exact
mode. Symmetry requires the canonical representative and replayable identity
permutation. POR requires full enabled sets and C3 evaluated against the
logical discovered set at the canonical parent commit, including discoveries
of earlier parents in the same level. A constraint uses the existing boundary
semantics and reporting. Decline explicit symmetry, POR and state-constraint
modes in the first experiment.

A concrete violation uses the ordered discovery path, typed identities and
source locations. Native runtime replay precedes settlement. An independent
checker validates proof evidence through the existing route. A clean
fingerprint completion, if qualified later, uses the width, seed, key-input
count, collision bound and inconclusive record of FR-126-AC-33.

## Dependencies

- [FR-1095](./FR-1095-qualify-packed-finite-gpu-exploration.md)
- [FR-124](./FR-124-declare-intended-terminal-states-and-derive-deadlock-freedom.md)
- [FR-127](./FR-127-settle-a-model-check-verdict-as-a-terminal-record.md)
- [FR-951](./FR-951-certify-and-replay-an-en-1-invariant-item.md)
- Existing reachability [decision](./FR-168-decide-state-graph-claims-over-the-explored-graph.md),
  [settlement](./FR-169-settle-a-state-graph-verdict-with-its-settlement-method.md)
  and [replay](./FR-170-replay-state-graph-evidence.md)
- [ADR-021](../decisions/ADR-021-state-space-reduction.md)
- Compiled CPU explorer ordered safety expansion, result and replay contracts,
  qualified first on the CPU. The GPU safety rollout is deferred.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-1071-AC-1 | The differential suite includes passing, violating and undefined invariants, an intended terminal and an unexpected deadlock. For admitted fixtures, the existing route emits the same verdict, source locations, replay inputs and evidence as the interpreter. | Test |
| FR-1071-AC-2 | Delaying the earlier of two same-level violations leaves the selected witness unchanged. A deliberately corrupted transition identity or parent edge fails native replay and does not settle a violation. | Test |
| FR-1071-AC-3 | The initial target refuses each requested reduction and each unqualified item before launch. The existing interpreter route remains available under the same request semantics and remains the owner of protocol loop-invariant and termination obligations. | Test |
| FR-1071-AC-4 | A bounded, cancelled or device-failed run uses the matching existing settlement category and never proves closure. | Test |
| FR-1071-AC-5 | On a fixture with two parents in one frontier, delaying one parent's candidate expansion prevents any successor or expansion-produced finding from that parent being committed before its complete expansion validates. A state invariant finding already produced at canonical state admission remains eligible for settlement without waiting for outgoing expansion. Once validated, the resulting frontier and selected finding match the canonical CPU result regardless of device completion order. Stopping before that parent's expansion completes leaves no evidence from that expansion and returns the matching incomplete result at that parent's canonical position. If a later canonical parent's malformed tile returns before an earlier parent's terminal stop, it does not supersede that earlier outcome. If no earlier outcome has settled, the malformed tile returns the typed operational failure and withholds the run's verdict and evidence. | Test |

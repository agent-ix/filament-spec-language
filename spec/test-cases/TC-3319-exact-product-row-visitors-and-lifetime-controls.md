---
id: TC-3319
title: "Check exact product row visitors and lifetime controls"
type: TC
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-1097-AC-1, type: verifies }
  - { target: ix://agent-ix/filament-spec-language/FR-1097-AC-2, type: verifies }
  - { target: ix://agent-ix/filament-spec-language/FR-1097-AC-3, type: verifies }
  - { target: ix://agent-ix/filament-spec-language/FR-1097-AC-4, type: verifies }
  - { target: ix://agent-ix/filament-spec-language/FR-1097-AC-5, type: verifies }
  - { target: ix://agent-ix/filament-spec-language/FR-1097-AC-6, type: verifies }
  - { target: ix://agent-ix/filament-spec-language/FR-1097-AC-9, type: verifies }
  - { target: ix://agent-ix/filament-spec-language/FR-1097-AC-10, type: verifies }
  - { target: ix://agent-ix/filament-spec-language/FR-1097-AC-11, type: verifies }
---
# TC-3319: Check exact product row visitors and lifetime controls

## Description

Compare the new borrowed visitor contract with the existing materialized
adapter and exact generic EN-1 route. Exercise product identity, canonical
ordering, context sharing, ownership release, property views, and fallback.

## Test Procedure

1. Construct equal concrete model states in pairs whose refinement histories,
   fairness or property obligations, hyper alias partitions, and alignment
   histories differ independently. For hyperproducts, construct pairs with
   identical concrete tuple, aliases, per-trace property states, and
   alignment, but different joint property-machine state or quantified
   witness-set configuration. Visit each pair through both adapters.
2. For identical contexts, enumerate once for multiple eligible consumers
   and compare the ordered application attempts, typed precondition outcomes,
   precondition-enabled application set, model-transition set, and retained
   EdgeRange with independently expanded exact results. Include true, false, undefined, and refused
   effective preconditions; false and undecided applications must remain
   outside the precondition-enabled set, while undecided outcomes preserve
   their FR-120 finding. Include a true-precondition application rejected by
   its postcondition and another with a valid FR-120 successor rejected by a
   product predicate. Verify the postcondition-rejected application remains
   precondition-enabled but has no model transition; verify the product-rejected
   application remains in the model-transition set but contributes no product
   edge. Fairness/deadlock consumers must observe the FR-120 model-transition
   set before product filtering, including the zero-successor case. Repeat
   after changing a selected occurrence, binding/alias,
   or protocol component that affects enabledness.
3. Use a graph with equal source/destination edges carrying distinct checked
   occurrence identities and label identities, including cases where both
   identities exist on one edge, plus repeated identical occurrences.
   Include terminal-stutter and stutter-closure edges with their typed
   synthetic identities and no fabricated checked occurrence; where checked
   occurrence or label metadata is present, verify it remains independently
   available alongside the synthetic identity.
   Partition work differently across workers and compact storage; compare
   canonical edge order, each full occurrence identity, each label identity,
   multiplicity, destination identity, and first-parent ordinal.
4. Instrument owner leases. Complete visitors in different orders and
   assert raw expansion storage is released immediately after the last
   consumer. Repeat with cancellation and visitor failure. Inject allocation
   failure at each row and edge construction allocation; assert no partial
   complete range is published and every acquired lease is released.
5. Request structural property views through the FSL facade and compare
   occurrence identity, binding order, definedness, diagnostics, and stops.
   Select generic fallback before admission for a shape outside the qualified
   profile and compare the complete result, first witness, resource stop,
   and proof strength. After visitor admission, inject cancellation and a
   physical allocation failure; each must preserve its typed result and
   must not retry through the generic adapter.
6. Attempt to retain a borrowed row after the visit and to mutate owner
   storage through the visitor; both operations must be rejected by the API
   or fail the compile-time ownership check. Compare charged limits and the
   canonical event stream for every qualified case.
7. Interleave two requests through one worker while reusing that worker's
   scratch between visits. Cancel one request and separately exhaust its
   caller budget. In each run, compare the other request's canonical result
   and ordered charges with its isolated execution, including its first stop
   or complete outcome.
8. Exercise the other retained-BFS graph clients with adversarial product
   targets. In a state graph, retain two distinct checked occurrences that
   reach the same concrete row and verify both hit edges remain in canonical
   order. In a relation product, give distinct operation results the same
   post-row and compare the full typed witness across repeated runs. For
   liveness and hyper products, pair equal model-row tuples with different
   obligations or joint monitor states and verify they remain distinct; also
   authenticate an atom-free observation that emits no property branch while
   raw model enabledness remains available. Close every parent before SCC or
   witness reads, then repeat the same retained graph search and require the
   same first stem, loop entry, and ordered nonempty loop including closure.

## Expected Results

Different complete product tuples stay distinct even when their concrete
model bytes match. Identical observation and enabledness contexts may share
raw application enumeration; any changed enabledness-relevant component
prevents sharing. False and undecided preconditions are not enabled, and
undecided outcomes retain their FR-120 finding. A product-predicate rejection
preserves its model transition but contributes no product edge. Postcondition
rejection contributes no model transition. Fairness and
deadlock observe the FR-120 model-transition set before product filtering,
including protocol-cut rules. Both adapters agree with the exact generic route on
ordered identities, edges, findings, diagnostics,
stops, and charges. Duplicate labeled edges and first-parent ordinals survive
scheduling and compaction, preserving checked occurrence, label, and typed
synthetic identities independently. Hyperproduct identity includes the full joint
property-machine state and quantified witness-set configuration. All leases
are released after the last consumer or on every failure path. Unsupported
requests selected out before admission use exact generic fallback; cancellation
or physical allocation failure after admission returns its typed outcome
without retrying generic execution. Interleaved requests remain isolated in
their results and ordered charges when another request cancels or exhausts
its budget. State-graph and relation products preserve each ordered occurrence
even when C2 returns an existing target. Liveness and hyper products compare
the full obligation-bearing state, authenticate empty letters, and return a
deterministic lasso only from completed retained ranges.

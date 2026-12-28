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
---
# TC-3319: Check exact product row visitors and lifetime controls

## Description

Compare the new borrowed visitor contract with the existing materialized
adapter and exact generic EN-1 route. Exercise product identity, canonical
ordering, context sharing, ownership release, property views, and fallback.

## Test Procedure

1. Construct equal concrete model states in pairs whose refinement histories,
   fairness or property obligations, hyper alias partitions, and alignment
   histories differ independently. Visit each pair through both adapters.
2. For identical contexts, expand once for multiple eligible consumers and
   compare the raw enabled candidate sequence and retained EdgeRange with
   independently expanded exact results. Repeat after changing a selected
   occurrence, binding/alias, or protocol component that affects
   enabledness. Include a candidate rejected only by a property predicate.
3. Use a graph with equal source/destination edges carrying distinct labels
   and repeated identical occurrences. Partition work differently across
   workers and compact storage; compare canonical edge order, label,
   multiplicity, destination identity, and first-parent ordinal.
4. Instrument owner leases. Complete visitors in different orders and
   assert raw expansion storage is released immediately after the last
   consumer. Repeat with cancellation and visitor failure. Inject allocation
   failure at each row and edge construction allocation; assert no partial
   complete range is published and every acquired lease is released.
5. Request structural property views through the FSL facade and compare
   occurrence identity, binding order, definedness, diagnostics, and stops.
   Exercise a shape outside the qualified profile and compare the complete
   generic fallback result, first witness, resource stop, and proof strength.
6. Attempt to retain a borrowed row after the visit and to mutate owner
   storage through the visitor; both operations must be rejected by the API
   or fail the compile-time ownership check. Compare charged limits and the
   canonical event stream for every qualified case.

## Expected Results

Different complete product tuples stay distinct even when their concrete
model bytes match. Identical observation and enabledness contexts may share
raw expansion; any changed enabledness-relevant component prevents sharing.
Both adapters agree with the exact generic route on ordered identities,
edges, findings, diagnostics, stops, and charges. Duplicate labeled edges
and first-parent ordinals survive scheduling and compaction. All leases are
released after the last consumer or on every failure path. Unsupported
requests use exact generic fallback without weakening evidence or changing
the first witness or resource stop.

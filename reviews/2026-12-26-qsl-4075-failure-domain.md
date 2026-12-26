---
id: SR-471
title: "Failure-domain review for QSL-4075 native explorer"
type: SpecReview
analysis: failure-domain
scope: "FR-1070, NFR-147, ADR-046 and linked FR-101, FR-120, FR-294, ADR-018"
review_set: subset
---
## Summary

Examined transition generation, state identity, resource stops, cancellation, unsupported constructs, graph termination, and counterexample replay. The router preflights complete eligibility; out-of-profile requests use the reference engine, and a post-selection refusal or failure propagates without switching engines. The draft covers lossy packing, preparation limits, exact search, and replay. Cycles and graph termination remain owned by FR-101's visited-state exploration.

### Review selection

- Scope: large (measured: one FR, one NFR, one ADR; new engine boundary)
- Methods: base, failure-domain, integrity, dependency, risk-complexity, scope-boundary, ears-conformance
- Reason: a generated state representation introduces new failure modes at EN-1's search and replay boundary.
- Skipped: evidence: no implementation measurements or tests exist in this ticket; criterion-strength and object-review are direct-only methods recorded separately.

## Findings

| ID | Severity | Summary | Refs |
|----|----------|---------|------|
| FND-001 | low | No missing failure mode was found in the specified slice: values outside an injective layout refuse or stop, preparation limits and cancellation stop before search, and counterexamples go through exact replay. | FR-1070-AC-1 to AC-6; ADR-046 |

## Coverage

- Fixed-width overflow and non-injective state keys: FR-1070 behavior and AC-1.
- Unsupported dynamic shapes and source attribution: FR-1070 behavior and AC-2/AC-5.
- Preparation resource exhaustion and cancellation: FR-1070 behavior and AC-6.
- Cycles and finite search completion: FR-101's visited-state exploration remains authoritative.
- Counterexample reconstruction or recording shortcuts: replay remains the current native replay path under AC-3.
- Liveness, fairness, symmetry, and product completeness: explicitly left on current exact implementations under AC-4.

## Recommendation

Keep generated code size and compile work charged through FR-294 `PrepareLimits`; keep disk spill, fingerprint collision semantics, and any GPU route out of the first slice.

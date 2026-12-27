---
id: SR-475
title: "Scope boundary review for QSL-4075 native explorer"
type: SpecReview
analysis: scope-boundary
scope: "FR-1070, NFR-147, ADR-046 and linked FR-101, FR-120, FR-294, ADR-018, ADR-029"
review_set: subset
---
## Summary

The implementation owns only the packed CPU transition kernel and EN-1 admission/routing for its qualified finite subset. The router selects native automatically only for fully admitted safety/reachability requests; other requests remain on the exact reference engine. Existing EN-1 search and result settlement, the checked model producer, FR-294 preparation accounting, and the existing replay checker remain dependencies whose behavior is verified by parity.

### Review selection

- Scope: large (measured: one FR, one NFR, one ADR; new component responsibility and interface boundary)
- Methods: base, failure-domain, integrity, dependency, risk-complexity, scope-boundary, ears-conformance
- Reason: component ownership and existing backend boundaries are the central decision.
- Skipped: evidence: no component implementation exists; criterion-strength and object-review are direct-only methods recorded separately.

## Findings

| ID | Severity | Summary | Refs |
|----|----------|---------|------|
| FND-001 | low | The ownership boundary is clear at the requirement level. The exact crate split remains a deliberate implementation design choice subject to the existing layering graph; no reverse dependency into the generator is allowed. | FR-1070; ADR-046 |

## Boundary and Responsibility

| Component | Responsibility | Dependency posture |
|-----------|----------------|--------------------|
| EN-1 router / model-check layer | Select the native provider only for an explicitly admitted model; apply limits and route other capabilities to current exact engines. | Guaranteed by FR-1070 AC-2, AC-4, AC-5, AC-6. |
| Generated transition kernel | Injectively encode the admitted finite state, evaluate enabled transitions, emit canonical successors. | Guaranteed by FR-1070 AC-1 and refusal criteria. |
| FR-120 checked model producer | Supplies checked, typed model semantics. | Assumed as the existing checked-input contract; parity against EN-1 tests it. |
| FR-101 engine and ADR-018 settlement | Search, limits, outcomes, and verdict strength. | Guaranteed to remain authoritative by FR-1070. |
| Existing native replay path | Independently checks counterexamples. | Guaranteed by FR-1070-AC-3. |
| fsl-aot / fsl-jit | Checked entry evaluation backends. | Outside this component boundary under ADR-029. |

No new wire format, service, public API, or deployment unit is specified. The implementation design must verify that code generation stays on the allowed side of the FSL crate layering rules.

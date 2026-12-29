---
id: SR-16376
title: "Dependency review of the QSL-5042 frame address contract"
type: SpecReview
analysis: dependency
scope: "FR-1059 and its declared requirement dependencies"
review_set: subset
---

## Summary

The frame-address API adds no requirement-level prerequisite and introduces no
crate dependency. It remains an executor operation beneath the existing AOT
prepare, execution, and parity obligations.

### Review selection

- Scope: small (measured: one requirement changed; declared FR dependency edges unchanged)
- Methods: base, ears-conformance, integrity, scope-boundary, dependency, evidence
- Reason: confirm the new API does not add a prerequisite edge or reverse the backend layering.
- Skipped: evidence (no test-case rows changed); failure-domain (no new fault domain); risk-complexity (no new operating mode)

## Findings

| ID | Severity | Summary | Refs |
| --- | --- | --- | --- |
| FND-001 | low | No findings | FR-1059 |

## Classification

| Requirement | Class | Rationale |
| --- | --- | --- |
| FR-294 | Enablement | Defines the shared admitted execution seam. |
| FR-295 | Feature | Requires semantics preserved across backends. |
| FR-563 | Feature | Qualifies backend parity against the interpreter. |
| FR-1059 | Feature | Adds the AOT runtime and qualification behavior using the existing seam. |

## Dependency Graph

```mermaid
graph TD
  FR-294 --> FR-295
  FR-294 --> FR-1059
  FR-295 --> FR-1059
  FR-295 --> FR-563
  FR-294 --> FR-563
  FR-563 --> FR-1059
```

## Topological Order

1. FR-294 establishes the shared execution seam.
2. FR-295 and FR-1059 use that seam; FR-563 qualifies the backend parity.

## Cycles

None introduced by the frame-address adapter.

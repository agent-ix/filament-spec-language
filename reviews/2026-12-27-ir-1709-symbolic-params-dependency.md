---
id: SR-17093
title: "Dependency review of symbolic operation parameters in FR-315"
type: SpecReview
analysis: dependency
scope: "FR-315; TC-900; direct counterparts FR-120, FR-255, FR-314, FR-182"
review_set: subset
---

## Summary

The shared requirement is a feature change, not a prerequisite abstraction. Existing typed-domain and limit requirements are the upstream inputs; downstream query rebuild and Codegen solver consumption rely on the revised FR-315 contract. The graph is acyclic.

### Review selection

- Scope: large (measured: FR-315 text and AC-69 to AC-73 changed; temporal, hyper and refinement routes are affected)
- Methods: base, integrity, dependency, failure-domain, scope-boundary, risk-complexity, criterion-strength; object review (direct)
- Reason: the route changes need provider-to-consumer ordering and must not introduce a prerequisite cycle.
- Skipped: evidence: required checks are explicit in TC-900; scope-boundary: checked-node representation and consumer ownership are reviewed in SR-17097; ears-conformance: covered by base semantic review; security: not applicable.

## Dependency classification

| Requirement / consumer | Class | Rationale |
| --- | --- | --- |
| FR-120 | Enablement | Defines operation parameter domains and value ordering used by the encoder. |
| FR-255 | Enablement | Defines the request limits used to bound declarations, applications and script bytes. |
| FR-315 | Feature | Emits transition, hyper and refinement queries with the revised parameter semantics. |
| FR-314 | Feature | Rebuilds and compares FR-315 queries for temporal certificates. |
| FR-182 | Feature | Settles HP-2 outcomes produced by the hyper solver path. |
| Codegen SMT consumer | Feature | Sends FR-315's LIA script to a solver and reads the planted counterexample. |

## Dependency graph

```mermaid
graph TD
  FR120[FR-120: typed operation domains] --> FR315[FR-315: SMT encoding]
  FR255[FR-255: encoding limits] --> FR315
  FR315 --> FR314[FR-314: certificate query rebuild]
  FR315 --> FR182[FR-182: hyper outcome settlement]
  FR315 --> CG[Codegen SMT consumer]
```

## Topological order

1. FR-120 and FR-255 are existing prerequisites.
2. FR-315 defines the provider behavior.
3. FR-314 and the Codegen consumer use the provider behavior; FR-182 settles the hyper outcome.

## Cycles

None detected. No new frontmatter edge is required: the existing FR-315 contract names the consumers, and the changed behavior does not create a new enablement requirement.

## Findings

| ID | Severity | Summary | Refs |
| --- | --- | --- | --- |
| FND-001 | low | No issues found | FR-315; FR-120; FR-255; FR-314; FR-182 |

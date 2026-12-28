---
id: SR-17096
title: "Criterion strength review of symbolic operation parameters in FR-315"
type: SpecReview
analysis: criterion-strength
scope: "FR-315-AC-69 to FR-315-AC-72"
review_set: subset
---

## Summary

Reviewer judgement: FR-315 adverse-case coverage is 3 across its acceptance criteria. The five changed criteria each name observable outcomes and can fail; none is an unfalsifiable restatement or depends on a private implementation symbol.

### Review selection

- Scope: large (measured: five criteria in one requirement; they span three query routes, package-predicate representation and the consumer)
- Methods: base, integrity, dependency, failure-domain, scope-boundary, risk-complexity, criterion-strength; object review (direct)
- Reason: the new criteria include quantified semantics and a cross-repository solver result, so their falsifiability and observable evidence need explicit review.
- Skipped: evidence: the selected criteria are backed by TC-900's concrete procedures;  ears-conformance: no separate ambiguity concern after integrity review; security: no security-relevant change.

## Reviewer judgement

| Criterion | Falsifiable | Observable outcome | Threshold present | Restates requirement | Implementation coupled | Weakness kind |
| --- | --- | --- | --- | --- | --- | --- |
| FR-315-AC-69 | Yes | Yes | Yes | No | No | sound |
| FR-315-AC-70 | Yes | Yes | N/A, no quantity asserted | No | No | sound |
| FR-315-AC-71 | Yes | Yes | Yes, 70000 | No | No | sound |
| FR-315-AC-72 | Yes | Yes | N/A, no quantity asserted | No | No | sound |
| FR-315-AC-73 | Yes | Yes | N/A, no quantity asserted | No | No | sound |

## Findings

| ID | Severity | Summary | Refs |
| --- | --- | --- | --- |
| FND-001 | low | No issues found | FR-315-AC-69 to FR-315-AC-73 |

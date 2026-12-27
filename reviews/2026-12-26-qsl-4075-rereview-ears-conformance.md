---
id: SR-49007
title: "EARS conformance re-review of QSL-4075 native preparation limits"
type: SpecReview
analysis: ears-conformance
scope: "FR-1070 native preparation inputs, outputs, behaviors and AC-6/AC-7; FR-255 setting rows"
review_set: subset
---
## Summary

FR-1070's conditional preparation, routing, limit, cancellation, and refusal statements use concrete subjects and responses. The overflow clause is semantically incomplete because the declared failure member cannot encode the required unrepresentable `needed` form.

Historical disposition: commit `775ede1ba6` added the explicit overflow alternative and separate visit/byte criteria; commit `2544cb4a98` completed the FR-255 storage-cause mapping. See the final 2026-12-27 stop reviews.

### Review selection

- Scope: large (measured: two changed requirements with new request, limit and cancellation rules)
- Methods: base, failure-domain, integrity, dependency, risk-complexity, scope-boundary, ears-conformance, criterion-strength, object-review
- Reason: the change adds conditional routing and concrete pre-search stop behavior across linked requirements.
- Skipped: evidence: no implementation or measurement evidence is claimed.

## Findings

| ID | Severity | Summary | Refs |
|----|----------|---------|------|
| FND-001 | medium | The overflow behavior promises FR-255's unrepresentable `needed` state, but `NativePreparationFailure::Limit.needed: u64` has no such response value. | FR-1070:85-98; FR-255:769-771 |

## Grammar Evidence

The new behavior clauses use conditional `When` statements or a direct `If` clause with named actors and specified outcomes. No vague response or EARS grammar defect was found beyond the typed overflow mismatch.

---
id: SR-49008
title: "Criterion-strength re-review of QSL-4075 native preparation limits"
type: SpecReview
analysis: criterion-strength
scope: "FR-1070-AC-1 through FR-1070-AC-7"
review_set: subset
---
## Summary

Reviewer judgment: AC-6 and AC-7 make preparation threshold, exact-bound success, stop-before-denial, cancellation, and no-fallback outcomes observable. Their shared overflow wording still depends on a failure representation that cannot express the promised unrepresentable `needed` case.

Historical disposition: commit `775ede1ba6` replaced the scalar `needed` field with `NativePreparationNeeded::{Exact, AtLeast, Unrepresentable}` and separated visit, byte, and cancellation criteria. See the final 2026-12-27 stop criterion-strength review.

### Review selection

- Scope: large (measured: two changed requirements and seven criteria for a new preparation capability)
- Methods: base, failure-domain, integrity, dependency, risk-complexity, scope-boundary, ears-conformance, criterion-strength, object-review
- Reason: the new criteria gate preparation accounting and exact pre-search stopping behavior.
- Skipped: evidence: no implementation or measurement evidence is claimed.

## Criterion Judgments

| Criterion | Falsifiable | Observable outcome | Quantity stated | Restates FR | Implementation coupled | Weakness kind |
|-----------|-------------|--------------------|-----------------|-------------|------------------------|---------------|
| FR-1070-AC-1 | yes | yes | n/a | no | no | sound |
| FR-1070-AC-2 | yes | yes | n/a | no | no | sound |
| FR-1070-AC-3 | yes | yes | n/a | no | no | sound |
| FR-1070-AC-4 | yes | yes | n/a | no | no | sound |
| FR-1070-AC-5 | yes | yes | n/a | no | no | sound |
| FR-1070-AC-6 | yes | yes | yes | no | no | sound |
| FR-1070-AC-7 | yes | yes | yes | no | no | sound |

## Findings

| ID | Severity | Summary | Refs |
|----|----------|---------|------|
| FND-001 | medium | The criteria describe overflow as an allowed unrepresentable `needed` form, but the native failure type exposes only `needed: u64`, so the overflow case cannot satisfy the criteria as written. | FR-1070-AC-6; FR-1070-AC-7; FR-1070:85-98 |

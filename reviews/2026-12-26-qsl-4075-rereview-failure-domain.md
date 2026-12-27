---
id: SR-49002
title: "Failure-domain re-review of QSL-4075 native preparation limits"
type: SpecReview
analysis: failure-domain
scope: "FR-1070 NativePreparationLimits and NativePreparationFailure; FR-255 stop mapping; linked FR-286 and FR-101"
review_set: subset
---
## Summary

Reviewed overflow, budget exhaustion, cancellation, routing, and stop settlement for native preparation. Bounds and no-fallback behavior are concrete; the failure enum cannot express the required unrepresentable `needed` value on checked arithmetic overflow.

Historical disposition: commit `775ede1ba6` added `NativePreparationNeeded::Unrepresentable`, and `2544cb4a98` added `model_check.native_prepare_code_bytes` to FR-255's `storage-limit` list. See the final 2026-12-27 stop reviews.

### Review selection

- Scope: large (measured: two changed requirements and linked EN-1/stop contracts; new failure type crossing the request and outcome boundary)
- Methods: base, failure-domain, integrity, dependency, risk-complexity, scope-boundary, ears-conformance, criterion-strength, object-review
- Reason: preparation introduces bounded work, generated-byte storage, cancellation, and failure propagation before search.
- Skipped: evidence: no implementation or measurement evidence is claimed.

## Findings

| ID | Severity | Summary | Refs |
|----|----------|---------|------|
| FND-001 | medium | Checked overflow in `needed` must become FR-255's unrepresentable form, but `NativePreparationFailure::Limit` only has `needed: u64`; no enum case or representation can preserve the required outcome. | FR-1070:85-98; FR-255:769-771; FR-286:157-160 |

## Coverage

- Work-unit and output-byte charges are independent and stop before the denied visit or retention.
- Preparation limit and cancellation outcomes prevent search and do not fall back after native selection.
- Profile refusals are source-located, and unrepresentable state values cannot truncate or merge keys.
- Counterexamples continue through the existing replay path; liveness and related unsupported capabilities remain on the exact path.

## Recommendation

Represent exact, at-least, and unrepresentable `needed` states in the native preparation failure contract, matching FR-255 and FR-286.

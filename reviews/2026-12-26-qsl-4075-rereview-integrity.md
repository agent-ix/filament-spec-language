---
id: SR-49003
title: "Integrity re-review of QSL-4075 native preparation limits"
type: SpecReview
analysis: integrity
scope: "FR-1070 request extension and preparation failure; FR-255 setting rows and stop mapping; FR-126 and FR-286 counterparts"
review_set: subset
---
## Summary

Checked that request ownership, budget fields, setting names, stop causes, overflow behavior, and acceptance criteria form one coherent contract. Request extension ownership is now explicit, but the declared `u64` needed field conflicts with the required overflow representation.

Historical disposition: commit `775ede1ba6` replaced the scalar amount with exact/at-least/unrepresentable variants; commit `2544cb4a98` completed the FR-255 storage-limit setting enumeration. See the final 2026-12-27 stop reviews.

### Review selection

- Scope: large (measured: two changed requirements, a linked request definition, and a new shared request/failure contract)
- Methods: base, failure-domain, integrity, dependency, risk-complexity, scope-boundary, ears-conformance, criterion-strength, object-review
- Reason: the amendment introduces a request member and typed stop-producing failure contract.
- Skipped: evidence: no implementation or measurement evidence is claimed.

## Findings

| ID | Severity | Summary | Refs |
|----|----------|---------|------|
| FND-001 | medium | `NativePreparationFailure::Limit.needed: u64` cannot express the unrepresentable state that FR-1070 requires when checked arithmetic overflows; this leaves the overflow path internally inconsistent with FR-255/FR-286. | FR-1070:85-98; FR-255:769-771; FR-286:157-160 |

## Consistency

FR-1070 owns the native-only request extension and limits, FR-255 owns setting-name mapping and stop-cause categories, and FR-286 owns the common stop record. The compile-work setting maps to `search-limit`; generated code/table bytes map to `storage-limit`. FR-294's entry `PrepareLimits` are expressly separate. The sole mismatch found is the overflow encoding noted above.

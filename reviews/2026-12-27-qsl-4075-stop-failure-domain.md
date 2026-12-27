---
id: SR-49011
title: "Failure-domain re-review of QSL-4075 stop needed representation"
type: SpecReview
analysis: failure-domain
scope: "FR-1070 NativePreparationNeeded to FR-255/FR-286 stop settlement"
review_set: subset
---
## Summary

The final type separates exact, lower-bound, and unrepresentable amounts, and acceptance criteria distinguish visit and byte units. Commit `2544cb4a98` adds native preparation code bytes to FR-255's `storage-limit` list, resolving the remaining mapping gap.

### Review selection

- Scope: large (measured: one new typed stop representation and two linked shared stop requirements)
- Methods: base, integrity, failure-domain, dependency, criterion-strength
- Reason: the new variants must survive conversion from native preparation through the shared EN-1 stop record.
- Skipped: scope-boundary: no new boundary in this delta; risk-complexity: no new risk class beyond stop conversion; ears-conformance: no new conditional rule; evidence: no implementation evidence is claimed.

## Findings

| ID | Severity | Summary | Refs |
|----|----------|---------|------|
| FND-001 | low | Resolved by `2544cb4a98`: FR-255 now lists `model_check.native_prepare_code_bytes` under `storage-limit`, consistent with FR-1070's required generated-byte stop. | FR-1070:130-135; FR-255:775-780 |

## Failure Coverage

- `Exact(u64)` carries the full visit or byte amount.
- `AtLeast(u64)` carries an established lower bound.
- `Unrepresentable` directly represents checked counter overflow.
- Compile visits map to `search-limit`; generated code/table bytes map to `storage-limit` in FR-1070.
- The latter setting must also be listed under `storage-limit` in FR-255 for the shared mapping to be complete.

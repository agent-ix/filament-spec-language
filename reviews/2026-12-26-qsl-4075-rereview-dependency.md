---
id: SR-49004
title: "Dependency re-review of QSL-4075 native preparation limits"
type: SpecReview
analysis: dependency
scope: "FR-1070, FR-255 and linked FR-126, FR-101, FR-286, FR-294"
review_set: subset
---
## Summary

Checked request ownership, setting mapping, stop mapping, and prerequisite direction. FR-1070's request extension resolves the prior FR-126 ambiguity, and its preparation budget no longer incorrectly depends on FR-294's entry seam; the remaining issue is representational within the new failure type.

Historical disposition: commits `8ee820c7c9` and `a4373a7bb7` fixed the FR-294 and FR-126 ownership issues; `775ede1ba6` fixed the overflow representation; `2544cb4a98` completed FR-255's storage-cause list. See the final 2026-12-27 stop reviews.

### Review selection

- Scope: large (measured: two changed requirements, one linked request contract, and new request/stop relationships)
- Methods: base, failure-domain, integrity, dependency, risk-complexity, scope-boundary, ears-conformance, criterion-strength, object-review
- Reason: the request extension and settings depend on existing EN-1 and outcome contracts.
- Skipped: evidence: no implementation or measurement evidence is claimed.

## Findings

| ID | Severity | Summary | Refs |
|----|----------|---------|------|
| FND-001 | medium | The new preparation failure type's `needed: u64` does not represent the unrepresentable overflow state required by its FR-255/FR-286 dependency. | FR-1070:85-98; FR-255:769-771; FR-286:157-160 |

## Dependency Graph

```mermaid
graph TD
  FR101[FR-101] --> FR1070[FR-1070]
  FR126[FR-126 base request] --> FR1070[FR-1070 extension]
  FR255[FR-255 setting and stop mapping] --> FR1070
  FR286[FR-286 common stop record] --> FR1070
  FR294[FR-294 entry preparation] -. distinct contract .- FR1070
```

No dependency cycle or missing upstream contract was found. FR-294 is a contrast boundary, not a required native-preparation API.

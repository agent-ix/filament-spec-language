---
id: SR-49005
title: "Risk and complexity re-review of QSL-4075 native preparation limits"
type: SpecReview
analysis: risk-complexity
scope: "FR-1070 native preparation request, budgets and failures; FR-255 and linked EN-1 outcome contracts"
review_set: subset
---
## Summary

The separate preparation budget and native-only request extension keep the proposed work bounded. The notable implementation risk is that overflow cannot be represented by the currently declared `needed: u64` field despite the required common stop semantics.

Historical disposition: commit `775ede1ba6` adds the required overflow variant; commit `2544cb4a98` adds the generated-code byte limit to FR-255's `storage-limit` category. See the final 2026-12-27 stop reviews.

### Review selection

- Scope: large (measured: two changed requirements plus linked request/outcome contracts; new bounded preparation failure interface)
- Methods: base, failure-domain, integrity, dependency, risk-complexity, scope-boundary, ears-conformance, criterion-strength, object-review
- Reason: finite-layout lowering and code generation have novel resource and exactness risks.
- Skipped: evidence: no implementation or measurement evidence is claimed.

## Findings

| ID | Severity | Summary | Refs |
|----|----------|---------|------|
| FND-001 | medium | Arithmetic overflow has no valid representation in `NativePreparationFailure::Limit`, so the provider cannot satisfy the specified stop record for a preparation count or byte size that exceeds `u64`. | FR-1070:85-98; FR-255:769-771 |

## Risk Assessment

| Area | Risk | Mitigation |
|------|------|------------|
| Count/byte accounting | High: generated work and output size are new bounded quantities, and overflow handling is part of the public failure mapping. | Give `needed` an explicit exact/at-least/unrepresentable form and test each stop boundary when implementation work begins. |
| Routing | Medium: the profile gates an internal provider while preserving existing EN-1 semantics. | Keep complete-model preflight and post-selection no-fallback behavior; compare exact results and replay. |
| Measurement | High: preparation cost and search gains may vary by workload. | NFR-147 separates preparation from warm search and uses paired live measurements. |

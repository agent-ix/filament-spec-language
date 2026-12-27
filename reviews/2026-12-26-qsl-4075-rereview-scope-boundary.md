---
id: SR-49006
title: "Scope-boundary re-review of QSL-4075 native preparation limits"
type: SpecReview
analysis: scope-boundary
scope: "FR-1070 request extension and native preparation boundary; FR-255 mapping; linked FR-126, FR-101, FR-286 and FR-294"
review_set: subset
---
## Summary

The requirement now places `NativePreparationLimits` at the FR-1070 provider extension while keeping FR-126's base request unchanged; FR-294's scalar entry-preparation seam is not reused. A boundary defect remains in the failure type's inability to carry the cross-boundary overflow representation.

Historical disposition: commit `775ede1ba6` fixed the overflow form, and `2544cb4a98` completed the cross-requirement setting-to-cause mapping. See the final 2026-12-27 stop reviews.

### Review selection

- Scope: large (measured: two changed requirements and linked request/engine/outcome contracts; new request and failure boundary)
- Methods: base, failure-domain, integrity, dependency, risk-complexity, scope-boundary, ears-conformance, criterion-strength, object-review
- Reason: the change adds a provider-specific request member and a typed preparation-to-EN-1 stop contract.
- Skipped: evidence: no implementation or measurement evidence is claimed.

## Findings

| ID | Severity | Summary | Refs |
|----|----------|---------|------|
| FND-001 | medium | `NativePreparationFailure::Limit` crosses the provider boundary with a `u64` `needed` member, which cannot carry FR-255's unrepresentable overflow state into FR-286's common stop record. | FR-1070:85-98; FR-255:769-771; FR-286:157-160 |

## Boundary and Responsibility

| Component | Responsibility | Boundary |
|-----------|----------------|----------|
| FR-126 model checker | Defines the base `ModelCheckRequest`. | Its base definition is unchanged. |
| FR-1070 native provider | Adds and consumes `native_prepare_limits` only after native route selection; compiles the finite layout and kernel. | Owns `NativePreparationLimits` and the preparation failure contract. |
| FR-255 | Maps the new fields to named caller settings and standard stop causes. | Must agree with the native failure type and FR-286 record. |
| FR-286 | Serializes the common stop record. | Requires exact, at-least, or unrepresentable `needed`. |
| FR-294 | Prepares scalar checked entries. | Separate `PrepareLimits`; not the model-kernel budget owner. |

The ownership boundary is otherwise explicit and appropriately narrow.

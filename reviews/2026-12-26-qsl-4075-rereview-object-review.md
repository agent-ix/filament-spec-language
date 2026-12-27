# Object review: QSL-4075 native preparation request member

Historical disposition: commit `775ede1ba6` added `NativePreparationNeeded::{Exact, AtLeast, Unrepresentable}`; commit `2544cb4a98` aligned FR-255's storage settings list. See `reviews/2026-12-27-qsl-4075-stop-object-review.md` for the final type review.

## Review selection

- Scope: large (measured: FR-1070 adds a request member and two new limit/failure objects; FR-255 maps the member's fields)
- Methods: base, failure-domain, integrity, dependency, risk-complexity, scope-boundary, ears-conformance, criterion-strength, object-review
- Reason: inspect the structure, ownership, and overflow representation of the new `NativePreparationLimits` request member and its failure object.
- Skipped: evidence: no implementation or measurement evidence is claimed.

## Object Definition

| Object | Invariants | Boundary behavior | Review result |
|--------|------------|-------------------|---------------|
| `NativePreparationLimits` | Two independent unsigned bounds for model-node visits and generated executable/table bytes. | Read only after native route selection; does not affect reference requests or protocol subjects. | Clear ownership and units. |
| `NativePreparationFailure::Limit` | Names limit kind, configured bound, and needed amount; maps to FR-286 stop record. | Work stops before denied visit or byte retention; failures never fall back. | `needed: u64` cannot encode the required unrepresentable overflow case. |
| `ModelCheckRequest.native_prepare_limits` | FR-1070 extension to FR-126 base request. | Only native model provider consumes it. | Explicitly defined and no longer conflicts with FR-126. |

## Findings

| Priority | Finding | Repo | Impact |
|----------|---------|------|--------|
| P1 | The new failure object cannot represent unrepresentable `needed` on arithmetic overflow, despite the contract requiring that stop state. | filament-spec-language | Native preparation overflow cannot settle with the specified common stop record. |

## Cross-reference audit

FR-1070 explicitly extends the existing FR-126 request and relates its limit fields to FR-255; FR-286 supplies the common stop record. FR-294 remains a separate entry-evaluation preparation boundary. All named linked requirements are present.

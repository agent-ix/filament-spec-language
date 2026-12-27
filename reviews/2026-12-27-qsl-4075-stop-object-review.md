# Object review: QSL-4075 native preparation limit and failure types

## Review selection

- Scope: large (measured: FR-1070 defines three related request/failure objects and FR-255/FR-286 supply their setting/stop mapping)
- Methods: base, integrity, failure-domain, dependency, criterion-strength, object-review
- Reason: inspect the final `NativePreparationLimits`, `NativePreparationLimit`, `NativePreparationNeeded`, and `NativePreparationFailure` types and their common-stop boundary.
- Skipped: risk-complexity, scope-boundary, ears-conformance: no new risk category, component boundary, or conditional grammar is introduced in the final correction; evidence: no implementation evidence is claimed.

## Object Definition

| Object | Invariants | Boundary behavior | Review result |
|--------|------------|-------------------|---------------|
| `NativePreparationLimits` | Independent unsigned bounds for checked-model visits and generated executable/table bytes. | Read after native model provider selection; no effect on reference requests or protocol subjects. | Clear units and owner. |
| `NativePreparationLimit` | `CompileWorkUnits` selects visits; `CodeBytes` selects output bytes. | Drives the corresponding FR-255 setting and stop cause. | Discriminator makes the numeric unit explicit. |
| `NativePreparationNeeded` | `Exact(u64)`, `AtLeast(u64)`, or `Unrepresentable`. | Maps directly to FR-255/FR-286 exact, at-least, or unrepresentable `needed`. | Overflow is representable; each numeric variant's unit follows the limit discriminator. |
| `NativePreparationFailure` | Limit failures carry limit, configured bound and needed form; cancellation carries `CancelCause`. | Limit failure becomes the shared FR-286 stop record; cancellation becomes the common cancellation stop; neither starts search or falls back. | Consistent with the common stop contract. |

## Findings

| Priority | Finding | Repo | Impact |
|----------|---------|------|--------|
| P3 | No remaining object-shape or mapping defect found. The FR-255 storage-limit list now includes `model_check.native_prepare_code_bytes` after commit `2544cb4a98`. | filament-spec-language | None. |

## Cross-reference audit

FR-1070 owns the request extension and native preparation types. FR-255 owns setting names and stop causes; FR-286 owns the common stop record. The limit discriminator provides the unit needed for each numeric `NativePreparationNeeded` variant.

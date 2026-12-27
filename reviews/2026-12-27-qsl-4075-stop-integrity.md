---
id: SR-49012
title: "Integrity re-review of QSL-4075 stop needed representation"
type: SpecReview
analysis: integrity
scope: "FR-1070 needed enum and AC-6/AC-7; FR-255 cause table; FR-286 common stop record"
review_set: subset
---
## Summary

Checked consistency and completeness of the final stop representation. The new enum resolves the overflow-shape mismatch with FR-255/FR-286 and names units by limit kind; commit `2544cb4a98` adds FR-1070's generated-code byte setting to FR-255's `storage-limit` list.

### Review selection

- Scope: large (measured: one changed shared failure type, two acceptance criteria, and linked common stop rules)
- Methods: base, integrity, failure-domain, dependency, criterion-strength
- Reason: the amendment changes a cross-requirement representation for stop quantities and outcomes.
- Skipped: scope-boundary: no boundary change in this delta; risk-complexity: no new risk class; ears-conformance: no new grammar pattern; evidence: no implementation evidence is claimed.

## Findings

| ID | Severity | Summary | Refs |
|----|----------|---------|------|
| FND-001 | low | Resolved by `2544cb4a98`: FR-255's explicit `storage-limit` settings list now includes `model_check.native_prepare_code_bytes`, agreeing with FR-1070. | FR-1070:130-135; FR-255:775-780 |

## Consistency

`NativePreparationNeeded::{Exact, AtLeast, Unrepresentable}` aligns with FR-255's exact/at-least/unrepresentable rule and FR-286's common `needed` field. The criterion split gives visit counts and byte counts separate units, and the limit discriminator identifies which unit applies. The final FR-255 update closes the storage-limit list omission.

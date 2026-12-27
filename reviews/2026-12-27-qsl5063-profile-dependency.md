---
id: SR-506304
title: "Dependency review of the FR-1070 native admission profile"
type: SpecReview
analysis: dependency
scope: "FR-1070; QSL-4075 research note"
review_set: all
---

## Summary

The declared counterparts are FR-101 for canonical exploration, FR-120 for model transitions, FR-126 for request identity and EN-1 outcomes, FR-255 for caller settings, and ADR-018 for verdict strength. The research note additionally keeps Cranelift out of `fsl-jit` and assigns the native provider its own boundary.

## Findings

| ID | Severity | Summary | Refs |
| --- | --- | --- | --- |
| FND-001 | low | No missing upstream requirement or mismatched dependency found in the profile change. | FR-1070, FR-101, FR-120, FR-126, FR-255 |

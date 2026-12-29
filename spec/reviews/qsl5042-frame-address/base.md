---
id: SR-16372
title: "Base review of the QSL-5042 frame address contract"
type: SpecReview
analysis: base
scope: "FR-1059 frame-address adapter and linked FR-294, FR-295, FR-563"
review_set: subset
---

## Summary

The scope adds one checked, process-local frame address to the existing FSL
executor interface. Its lifetime and non-serialization limits agree with the
portable plan and child protocol contracts; no applicable AssuranceProfile is
declared under `spec/assurance`.

### Review selection

- Scope: small (measured: one requirement touched; one runtime interface rule added)
- Methods: base, ears-conformance, integrity, scope-boundary, dependency, evidence
- Reason: FR-1059 wording and its backend interface were amended; the linked execution and parity requirements must remain aligned.
- Skipped: evidence (no test-case rows changed); failure-domain (no new fault domain); risk-complexity (bounded local adapter, no new operating mode)

## Findings

| ID | Severity | Summary | Refs |
| --- | --- | --- | --- |
| FND-001 | low | No findings | FR-1059-AC-11 |

## Checks

The new rule identifies the returned word, invalid-index and representation
failures, empty-frame behavior, storage lifetime, and the prohibition on
serializing the address. FR-1059-AC-11 provides a test obligation. The
portable archive and PL-3 interfaces remain address-free.

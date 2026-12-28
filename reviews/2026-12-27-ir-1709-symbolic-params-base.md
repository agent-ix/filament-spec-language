---
id: SR-17091
title: "Base review of symbolic operation parameters in FR-315"
type: SpecReview
analysis: base
scope: "FR-315; TC-900; direct counterparts FR-120, FR-255, FR-314, FR-182"
review_set: subset
---

## Summary

The change updates one requirement and its test case, but spans temporal, hyper and refinement routes, adds quantified LIA terminal checks, and defines a checked-node representation boundary for package hyper predicates, so the scope is large. No applicable AssuranceProfile is present under `spec/assurance/`; selected methods are base, integrity, dependency, failure-domain, scope-boundary, risk-complexity and criterion-strength, plus direct object review. Skipped: evidence (the changed criteria name solver and cross-route evidence), ears-conformance (the primary risk is multi-route semantic consistency, covered by the selected methods), security (no security-relevant change).

### Review selection

- Scope: large (measured: FR-315 text and AC-69 to AC-73 changed; temporal, hyper and refinement routes share the new rule)
- Methods: base, integrity, dependency, failure-domain, scope-boundary, risk-complexity, criterion-strength; object review (direct)
- Reason: symbolic transition witnesses and universally quantified terminality must agree across three encoders and the FR-314 checker; package match predicates also have a representation boundary that limits symbolic lowering.
- Skipped: evidence: changed criteria explicitly require the real solver and checker parity; ears-conformance: semantic cross-route and failure analysis cover the material risk; security: no trust boundary or sensitive input change.

Base checklist: IDs and table shape remain valid; FR-315-AC-69 through AC-73 are concrete and linked to TC-900; the declared-result exception is explicit; the hyper and refinement rules name their route behavior. Source-checked hyper `μ_U` over symbolic values is lowered to the same typed terms, retaining true, false and undefined behavior. Package-form predicates retain finite-domain evaluation and refuse at the predicate when symbolic lowering lacks a checked expression node. This representation boundary is explicit and is not reported as a parameter-domain refusal. Alignment counterparts are FR-120's typed parameter domains, FR-255's encoding limits, FR-314's byte-for-byte rebuild, and FR-182's hyper outcome settlement. Existing QF_LIA queries remain unchanged; symbolic parameter scripts use LIA. Hash/digest/pin antipattern check: no new tracking or pin mechanism.

## Findings

| ID | Severity | Summary | Refs |
| --- | --- | --- | --- |
| FND-001 | low | No issues found | FR-315-AC-69 to FR-315-AC-73; TC-900 |

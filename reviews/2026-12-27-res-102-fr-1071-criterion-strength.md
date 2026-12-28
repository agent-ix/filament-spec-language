---
id: SR-975
title: "Criterion strength review of FR-1071 parent-scoped expansion"
type: SpecReview
analysis: criterion-strength
scope: "FR-1071-AC-1 through FR-1071-AC-5"
review_set: subset
---

## Summary

Reviewer judgement: AC-1, AC-2, AC-3, and AC-4 each describe observable differential, replay, admission, or settlement outcomes and have adverse_case_coverage 3/3. AC-5 separately checks delayed expansion, incomplete expansion, parent-local malformed output, a later malformed result arriving before an earlier canonical stop, and state-invariant settlement at admission. These outcomes are observable against the canonical CPU result and typed failure records without prescribing implementation structure. No criterion-strength defect remains.

### Review selection

- Scope: small (measured: 1 requirement touched, one behavior rule and one acceptance criterion added)
- Methods: base, ears-conformance, integrity, evidence, criterion-strength
- Reason: the change adds a normative rule and a new test criterion; criterion-strength checks whether the delayed-expansion behavior is observable and falsifiable.
- Skipped: dependency: no relationship changed; failure-domain: no new route or failure domain; risk-complexity: the rule reuses existing bounded GPU and stop contracts; scope-boundary: no new ownership or interface boundary; object-review and security: no object model, trust, or authorization change.

## Findings

| ID | Severity | Summary | Refs |
| --- | --- | --- | --- |
| FND-001 | low | No issues found. Reviewer judgement: adverse_case_coverage is 3/3 for each FR-1071 criterion; the new AC-5 outcomes can fail independently if staged output leaks before validation or a stop/failure returns the wrong category. | FR-1071-AC-1, FR-1071-AC-2, FR-1071-AC-3, FR-1071-AC-4, FR-1071-AC-5 |

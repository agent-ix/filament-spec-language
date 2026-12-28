---
id: SR-17095
title: "Risk and complexity review of symbolic operation parameters in FR-315"
type: SpecReview
analysis: risk-complexity
scope: "FR-315; TC-900"
review_set: subset
---

## Summary

The changed FR-315 behavior is high technical risk and low volatility: it introduces quantified linear integer arithmetic and symbolic source-checked hyper-match lowering into a solver query path that previously required QF_LIA. Package-form match predicates preserve finite evaluation and have an explicit refusal when symbolic lowering would cross the checked-node boundary. The real Codegen solver test, FR-314 byte comparison, explicit terminal truth cases and true/false/undefined match checks mitigate the main risk. Aggregate adverse-case coverage across FR-315's acceptance criteria is 3: happy paths, refusals, boundaries and explicit negative cases are present.

### Review selection

- Scope: large (measured: one FR plus its TC changed; the rule spans temporal, hyper and refinement routes)
- Methods: base, integrity, dependency, failure-domain, scope-boundary, risk-complexity, criterion-strength; object review (direct)
- Reason: quantified LIA support and solver compatibility are novel and hard to estimate; integration evidence is required.
- Skipped: evidence: the required test procedure is explicit; ears-conformance: covered by the base and integrity review; security: not applicable.

## Risk register

| Req | Tech Risk | Volatility | Drivers | Mitigation |
| --- | --- | --- | --- | --- |
| FR-315 | High | Low | Quantified LIA terminal formulas, three encoder routes, package hyper `NodeKey` boundary and downstream solver compatibility | Keep old finite-domain scripts byte-stable; test package finite and symbolic-boundary cases; use the Codegen real-solver planted-fault test; compare FR-314's rebuilt query bytes. |

## Top hazards

1. FR-315: accidental reuse of an existential transition tuple for terminality could misclassify a state; AC-70 requires distinct universal quantification and enabled/disabled state checks.
2. FR-315: symbolic `μ_U` lowering could mishandle false or undefined tuples; AC-73 checks all three outcomes.
3. FR-315: a downstream solver could reject or mishandle LIA; AC-71 exercises the actual Codegen consumer and real solver.

## Findings

| ID | Severity | Summary | Refs |
| --- | --- | --- | --- |
| FND-001 | low | No issues found | FR-315-AC-70, FR-315-AC-71 |

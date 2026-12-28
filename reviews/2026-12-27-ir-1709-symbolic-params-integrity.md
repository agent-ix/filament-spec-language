---
id: SR-17092
title: "Integrity review of symbolic operation parameters in FR-315"
type: SpecReview
analysis: integrity
scope: "FR-315; TC-900; direct counterparts FR-120, FR-255, FR-314, FR-182"
review_set: subset
---

## Summary

The changed behavior preserves FR-120's parameter type semantics, keeps the existing result-domain refusal, and specifies separate existential transition and universal terminality meanings. Source-checked hyper `μ_U` reads lower symbolic values with true, false and undefined behavior matching the finite-label route. Package-form `μ_U` keeps its finite evaluator path; symbolic lowering refuses at its package predicate because its condition is available only as a `NodeKey`. TC-900 covers translation, terminality, real-solver witness recovery, FR-314 parity, refinement mapping agreement and both hyper boundaries; no integrity conflict found.

### Review selection

- Scope: large (measured: FR-315 text and AC-69 to AC-73 changed; the rule spans three query routes)
- Methods: base, integrity, dependency, failure-domain, scope-boundary, risk-complexity, criterion-strength; object review (direct)
- Reason: one shared semantic rule has to remain consistent across parameter typing, query construction, terminality, checking and solver consumption.
- Skipped: evidence: TC-900 contains the required concrete verification procedure; ears-conformance: not needed beyond the base and semantic analyses; security: no security-relevant change.

Traceability remains FR-315 → TC-900. FR-120 supplies domains and ordering; FR-255 supplies request limits; FR-314 rebuilds the same canonical query; FR-182 settles hyper results. AC-69 distinguishes supported symbolic parameters from unsupported parameter types and the unchanged declared-result policy. AC-70 distinguishes a transition witness from universal terminality. AC-71 checks solver reachability and checker parity. AC-72 binds refinement's mapping argument to the concrete transition value. AC-73 specifies source-checked hyper lowering, package-form finite evaluation, and the explicit `NodeKey` representation refusal. Each obligation remains observable and independently testable.

## Findings

| ID | Severity | Summary | Refs |
| --- | --- | --- | --- |
| FND-001 | low | No issues found | FR-315-AC-69 to FR-315-AC-73; TC-900 |

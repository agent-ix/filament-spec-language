---
id: SR-17094
title: "Failure-domain review of symbolic operation parameters in FR-315"
type: SpecReview
analysis: failure-domain
scope: "FR-315; TC-900; direct counterparts FR-120, FR-255, FR-314, FR-182"
review_set: subset
---

## Summary

The failure cases retain typed refusal for unsupported parameter sorts and preserve result-domain policy. The specification bounds symbolic declarations, counts them in `constants`, counts each symbolic parameter dimension as one application factor, and retains script-byte and solver failure handling. The terminal formula no longer confuses one existential witness with the universal absence condition. For package hyper predicates, a symbolic tuple requiring an unavailable checked expression node fails at the match predicate; finite tuples continue through the existing evaluator.

### Review selection

- Scope: large (measured: FR-315 text and AC-69 to AC-73 changed; the rule spans three routes, a package-predicate representation boundary and solver consumption)
- Methods: base, integrity, dependency, failure-domain, scope-boundary, risk-complexity, criterion-strength; object review (direct)
- Reason: parameter ranges, universal terminality and resource limits have distinct failure paths that must not collapse into a false terminal result.
- Skipped: evidence: concrete checks are named in TC-900; ears-conformance: covered by the normative cross-route review; security: no security boundary change.

The universal check puts a bounded type range inside the quantified body; unbounded `Integer` has no range guard, and narrow finite domains remain enumerated. The transition tuple and terminal tuple are distinct. Source-checked hyper match formulas use the symbolic argument and preserve the existing three-way definedness behavior. Package-form predicates retain their finite path and refuse symbolic lowering at their unprojectable predicate. Script construction still has an explicit size refusal, and downstream solver unknown, timeout and failure dispositions remain owned by the existing Codegen and FR-182 contracts. TC-900 includes true, false and undefined match cases, the package boundary, enabled and terminal states, and a real solver witness outside the old enumeration cutoff.

## Findings

| ID | Severity | Summary | Refs |
| --- | --- | --- | --- |
| FND-001 | low | No issues found | FR-315-AC-69 to FR-315-AC-73; TC-900 |

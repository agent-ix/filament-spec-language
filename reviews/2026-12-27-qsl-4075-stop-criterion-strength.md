---
id: SR-49014
title: "Criterion-strength review of QSL-4075 stop needed representation"
type: SpecReview
analysis: criterion-strength
scope: "FR-1070-AC-6 through FR-1070-AC-8"
review_set: subset
---
# Criterion-strength review: QSL-4075 stop needed representation

## Summary

Reviewer judgment: the corrected criteria make needed-value variants and units observable. The final diff preserves criterion falsifiability for count, byte, and cancellation stops.

### Review selection

- Scope: large (measured: FR-1070-AC-6 through AC-8 changed to name typed needed forms and units)
- Methods: base, integrity, failure-domain, dependency, criterion-strength
- Reason: verify the corrected overflow and unit requirements remain falsifiable.
- Skipped: evidence: no implementation evidence is claimed; risk-complexity, scope-boundary, ears-conformance: the final delta changes representation and criteria, not a new risk, component boundary, or grammar pattern.

## Criterion Judgments

| Criterion | Falsifiable | Observable outcome | Quantity stated | Restates FR | Implementation coupled | Weakness kind |
|-----------|-------------|--------------------|-----------------|-------------|------------------------|---------------|
| FR-1070-AC-6 | yes | yes | yes, visit count | no | no | sound |
| FR-1070-AC-7 | yes | yes | yes, byte count | no | no | sound |
| FR-1070-AC-8 | yes | yes | n/a | no | no | sound |

## Findings

| ID | Severity | Summary | Refs |
|----|----------|---------|------|
| FND-001 | low | The revised criteria distinguish `Exact`, `AtLeast`, and `Unrepresentable`, state visit vs byte units, and make cancellation/no-fallback outcomes observable. No criterion weakness found. | FR-1070-AC-6 to AC-8 |

---
id: SR-473
title: "Dependency review for QSL-4075 native explorer"
type: SpecReview
analysis: dependency
scope: "FR-1070, NFR-147, ADR-046 and linked FR-101, FR-120, FR-294, NFR-141, ADR-018, ADR-029"
review_set: subset
---
## Summary

Checked the explicit prerequisite graph and whether the proposed enhancement is enablement or feature work. The feature is an optional EN-1 enablement provider; it depends on existing exploration, model, preparation, and settlement contracts. NFR-147 measures it after implementation.

### Review selection

- Scope: large (measured: one FR, one NFR, one ADR; new implementation boundary)
- Methods: base, failure-domain, integrity, dependency, risk-complexity, scope-boundary, ears-conformance
- Reason: implementation order and ownership depend on several existing semantic contracts.
- Skipped: evidence: no implementation is included; criterion-strength and object-review are direct-only methods recorded separately.

## Findings

| ID | Severity | Summary | Refs |
|----|----------|---------|------|
| FND-001 | low | No dependency cycle or incorrect prerequisite was found. The ADR-to-FR relation is descriptive, not an additional prerequisite edge. | FR-1070; NFR-147; ADR-046 |

## Classification

| Requirement | Class | Rationale |
|-------------|-------|-----------|
| FR-1070 | Enablement | Adds an optional implementation of an existing EN-1 contract. |
| NFR-147 | Enablement | Defines evidence required to qualify that implementation. |

## Dependency Graph

```mermaid
graph TD
  FR101[FR-101] --> FR1070[FR-1070]
  FR120[FR-120] --> FR1070
  FR294[FR-294] --> FR1070
  ADR018[ADR-018] --> FR1070
  FR1070 --> NFR147[NFR-147]
  NFR141[NFR-141] --> NFR147
```

## Topological Order

1. Reuse the existing FR-101, FR-120, FR-294, and ADR-018 contracts.
2. Implement and qualify the FR-1070 provider.
3. Measure it under NFR-147 and NFR-141.

## Cycles

None. ADR-046 `realizes_requirement` is a decision-to-requirement link and does not add an implementation prerequisite.

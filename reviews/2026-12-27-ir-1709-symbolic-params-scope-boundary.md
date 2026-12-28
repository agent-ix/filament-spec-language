---
id: SR-17097
title: "Scope and boundary review of symbolic operation parameters"
type: SpecReview
analysis: scope-boundary
scope: "FR-315; TC-900; FSL SMT encoder and Codegen solver consumer"
review_set: subset
---

## Summary

The changed rule has an explicit FSL owner and identifies the package predicate representation as the specific symbolic hyper boundary. Codegen remains the downstream solver consumer and is covered by TC-900's real-solver witness procedure.

## Scope & Boundary Analysis

### System Context

```mermaid
flowchart LR
  input[Checked temporal, hyper and refinement query]
  subgraph FSL [FSL SMT encoder]
    relation[Typed operation parameter relation]
    routes[Temporal, hyper and refinement encoders]
    relation --> routes
  end
  graph[CheckedGraph / package NodeKey representation]
  codegen[Codegen SMT solver consumer]
  input --> relation
  graph -->|assumed representation contract| routes
  routes -->|guaranteed by TC-900 solver and parity procedures| codegen
```

### In-Scope Responsibilities

- FSL owns typed parameter translation, range guards, transition witnesses, universal terminality and route-specific handling for temporal, source-checked hyper and refinement queries.
- FSL preserves the existing finite package hyper evaluator and reports `out-of-fragment` at a package predicate when symbolic lowering requires a checked expression unavailable from its `NodeKey` representation.
- Codegen owns solver execution and model consumption; its real-solver test is the consumer contract for finding a planted value outside the prior enumeration range.

### External Dependencies

| Dependency | Type | Assumed or Guaranteed | Contract |
| --- | --- | --- | --- |
| CheckedGraph and package `NodeKey` representation | Checked source graph API | Assumed | FSL can lower source-checked predicates; package predicates expose a `NodeKey` without a reverse checked-expression lookup in this route. TC-900 checks finite package behavior and the symbolic refusal. |
| Codegen solver consumer | Downstream SMT consumer | Guaranteed | TC-900's planted-fault procedure verifies a solver model outside the old finite enumeration cutoff and checker parity. |
| FR-120 parameter domains and FR-255 encoding limits | FSL requirements | Guaranteed | Existing type range and resource bounds remain in force and are checked by TC-900. |

### Responsibility Allocation

| Requirement | Owning Component | Class |
| --- | --- | --- |
| FR-315 | FSL SMT encoder | core |
| TC-900 | FSL integration and Codegen consumer test | cross-cutting |
| FR-120 | FSL parameter domain model | core |
| FR-255 | FSL SMT query limits | cross-cutting |
| FR-314 | FSL canonical query checker | core |
| FR-182 | FSL hyper outcome settlement | core |

### Reviewer Judgement

The symbolic-parameter rule is owned by FSL across temporal, hyper and refinement paths. Package-form symbolic μU is explicitly outside the supported lowering boundary because its predicate is available only as a package `NodeKey`; that refusal belongs to the predicate representation boundary and is not a parameter-domain refusal. The accepted external boundary is tested for both finite package behavior and symbolic refusal. Temporal free-parameter solving and downstream Codegen model consumption remain guaranteed by the real-solver planted-fault test. No CheckedPackage-to-CheckedPackageV2 conversion is part of this scope.

## Findings

| ID | Severity | Summary | Refs |
| --- | --- | --- | --- |
| FND-001 | low | No issues found; ownership and representation boundaries are explicit and assigned. | FR-315-AC-69 to FR-315-AC-73; TC-900 |

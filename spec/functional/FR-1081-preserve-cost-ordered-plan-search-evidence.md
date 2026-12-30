---
id: FR-1081
org: agent-ix
title: "Preserve cost-ordered plan search evidence"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-1011, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-1012, type: depends_on }
---
# FR-1081: Preserve cost-ordered plan search evidence

## Description

When a qualified accelerator evaluates plan-search successors, the search
owner SHALL settle them under the existing objective and certificate rules.

## Behavior

The host commits FSpec FR-801/804's canonical step-count layers, ordered
within each layer by accumulated per-step sum and representative prefix when
applicable, followed by native successor order. Device expansion
may parallelize eligible successor and policy evaluation while preserving
that order, meter and incompleteness. Optimality remains a separate
settlement decision for the selected objective. Unsupported policies, undefined guards and
unqualified cost or time representations keep the existing typed disposition.
The selected plan and objective follow the existing mathematical settlement
rules. Witness replay, evidence writing and independent checking are explicit
opt-ins and are off by default; when selected, they use the existing witness
and certificate rules, including required lower-bound or closure evidence.

## Dependencies

[FR-1011](./FR-1011-meter-the-plan-search-under-named-settings.md) owns meters.
[FR-1012](./FR-1012-search-plans-with-policies-costs-and-canonical-order.md)
owns objective, tie order and certificate eligibility.

## Shared runtime

Cost-ordered publication SHALL use the planner’s specified cost order and tie rules. Keep the concrete predecessor for the winning position, including the chosen action and origin delta. See [FR-1097-AC-8](./FR-1097-define-exact-product-row-visitors-and-lifetimes.md).

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-1081-AC-1 | With one costly direct edge and a cheaper two-step permitted path, expect the same plan verdict and exact objective as the native layered search. Reversing equal-cost device completions preserves the existing canonical tie. A local resource stop and a reachable undefined guard do not produce an infeasibility or optimality result. Independent certificate checking and evidence writing occur only when requested. | Test |

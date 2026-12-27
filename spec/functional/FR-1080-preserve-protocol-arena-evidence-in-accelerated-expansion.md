---
id: FR-1080
org: agent-ix
title: "Preserve protocol arena evidence in accelerated expansion"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-891, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-571, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-1044, type: depends_on }
---
# FR-1080: Preserve protocol arena evidence in accelerated expansion

## Description

When a qualified accelerator expands a bounded protocol arena, the realizability
owner SHALL retain exact role decisions, observations and capacity premises.

## Behavior

Preserve scoped role and instance identities, ordered queues, correlation,
control and any admitted timer state. Keep role and environment ownership
on every edge. Keep identical role observations equivalent under the existing
strategy constraints. Distinguish authored semantics for capacity and
population bounds from incomplete exploration at a caller budget. Keep
strategy search, symbolic premises, native replay and the assume-guarantee
composition judgment with their owning routes. An accelerated premise does not
grant a composition proof by itself.

## Dependencies

[FR-891](./FR-891-decide-realizability-over-every-protocol-construct-under-the-bounded-profile.md)
owns bounded realizability.
[FR-1044](./FR-1044-request-a-component-composition-item-through-analyze.md)
owns composition settlement.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-1080-AC-1 | A bounded queue fixture with indistinguishable observations and disjoint required role actions preserves the reference refutation, while a failure depending on an avoidable owner choice preserves the corresponding inconclusive result. An accepted strategy passes native replay. An unbound symbolic capacity and caller instance cap preserve their distinct premise and limit outcomes. | Test |

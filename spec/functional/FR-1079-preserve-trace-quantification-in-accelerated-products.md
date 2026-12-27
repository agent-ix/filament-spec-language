---
id: FR-1079
org: agent-ix
title: "Preserve trace quantification in accelerated products"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-176, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-182, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-183, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-898, type: depends_on }
---
# FR-1079: Preserve trace quantification in accelerated products

## Description

When a qualified accelerator evaluates a finite relational product, the
existing hyperproperty owner SHALL retain the declared quantification,
alignment and evidence.

## Behavior

Keep ordered copy identities, scheduler or trace alignment, product monitor
state and match/guard policy. Qualify finite homogeneous universal safety
first, with exact closure or replay of a distinguishing tuple. For an
infinite-trace profile the host still checks FR-176's fair continuation and
SCC obligations, including VacuousMatch when no matching fair tuple exists.
An accelerated candidate by itself settles neither. Independently
qualify tuple evaluation over a closed finite trace set against its own
quantifier semantics. Enable symmetry only when the existing owner admits the
corresponding property and mapping. Alternating quantifiers, witness-set
search and unsupported fairness and timing modes remain on their owning
routes. Bounds and incomplete trace sets cannot establish unqualified closure.

## Dependencies

[FR-176](./FR-176-check-a-universal-hyperproperty-by-self-composition.md)
owns universal self-composition.
[FR-898](./FR-898-check-and-decide-a-hyperproperty-over-a-finite-trace-set.md)
owns finite-trace-set assessment.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-1079-AC-1 | An ordered two-copy test with an asymmetric match has the reference result when worker completion order changes. A valid distinguishing tuple replays with both original copy indices. An infinite-trace fixture with no matching fair tuple gives the same VacuousMatch outcome as the host checker. A request needing a witness-set alternation stays with the existing route. A truncated tuple corpus never establishes closure of a larger corpus. | Test |

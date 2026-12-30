---
id: FR-1078
org: agent-ix
title: "Retain refinement evidence in accelerated expansion"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-142, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-143, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-145, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-147, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-148, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-149, type: depends_on }
---
# FR-1078: Retain refinement evidence in accelerated expansion

## Description

When a qualified accelerator expands a bounded refinement safety product, the
refinement checker SHALL preserve the reference product key, order and evidence.

## Behavior

Encode concrete state, history and every sorted consistent abstract candidate
losslessly where the admitted layout supports them. A functional mapping with
one abstract value may omit redundant storage only when it reproduces the
same canonical key and evidence. Refuse
device admission if required history or the abstract candidate extent lacks a
safe representation. Preserve mapped step, stutter and initial-match tests,
typed stops and the order of first failure. Retain every explored edge in
canonical native form for FR-143 and the replay and certificate owners.
The initial qualification covers finite EN-1 safety expansion. Refinement
against a protocol needs separate qualification of its protocol-origin
evidence, step view and native replay. The existing liveness, fairness and
refinement settlement paths retain their obligations.

## Dependencies

[FR-142](./FR-142-check-a-refinement-s-safety-half-on-the-explicit-state-product.md)
owns product and transition semantics.
[FR-145](./FR-145-replay-a-refinement-counterexample.md) owns native replay.

## Shared runtime

Refinement expansion SHALL preserve ordered hidden choices, side-specific effects and origin changes. An equal visible post-state cannot erase a distinct occurrence. See [FR-1097-AC-9](./FR-1097-define-exact-product-row-visitors-and-lifetimes.md).

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-1078-AC-1 | Two paths with equal concrete states and different history or abstract candidate sets retain distinct product keys and exactly the same explored edges as FR-142. The canonical first failure, including an initial mismatch or forbidden stutter, replays natively. Undefined evaluation and a refused mapping retain their distinct typed reference outcomes. A bound or unrepresentable candidate set supplies no exhaustive result. | Test |

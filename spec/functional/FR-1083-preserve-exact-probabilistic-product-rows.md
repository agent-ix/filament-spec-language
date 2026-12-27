---
id: FR-1083
org: agent-ix
title: "Preserve exact probabilistic product rows"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-196, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-201, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-202, type: depends_on }
---
# FR-1083: Preserve exact probabilistic product rows

## Description

When a qualified accelerator constructs an EN-5 product, the product owner
SHALL emit the same exact states and probabilistic rows as the reference.

## Behavior

Preserve canonical state keys, monitor state, distinct scheduler decisions,
ordered action identities, outcomes, reward and elapsed-time information.
Encode probability mass only with a proved exact integer numerator and
denominator representation. Merge mass only under the native state's
action and reward equivalence rules, preserving row normalization.
A timed digital product requires its original clock, region, tie and
choice representation; unqualified timed layouts stay on CPU. The CPU
retains solving, certificate checking, policy and witness replay.
Commit canonical rows, including their prefix and typed outcomes at
reference stops. Legitimate limits preserve FR-196's partial or undefined
evidence where required. Malformed rows receive an operational failure and
never support an exact verdict or proof.

## Dependencies

[FR-196](./FR-196-build-the-probabilistic-product.md) owns action, row and
graph identity.
[FR-201](./FR-201-check-a-probability-certificate.md)
and [FR-202](./FR-202-replay-a-probabilistic-witness.md) own checking and replay.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-1083-AC-1 | On a DTMC with mergeable rational draws and an MDP with identical destination keys under different scheduler actions or rewards, canonical rows match the interpreter exactly. An ordered construction budget denial and undefined evaluation preserve their existing typed outcomes. A nonrepresentable denominator and an unsupported timed tie are ineligible for the target. Corrupt row mass cannot yield an accepted certificate. | Test |

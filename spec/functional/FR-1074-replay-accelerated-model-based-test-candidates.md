---
id: FR-1074
org: agent-ix
title: "Replay accelerated model-based test candidates"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-752, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-120, type: depends_on }
---
# FR-1074: Replay accelerated model-based test candidates

## Description

When a qualified generator returns accelerated test candidates, the
model-based tester SHALL select and replay them under the native test contract.

## Behavior

An eligible accelerator generates only independent seeded proposals for a
bounded state model. Those proposals enter after the existing boundary-partition sequence and
follows the existing profile, FR-752 case index, invocation coordinates,
root-selection rule and transition arguments. The CPU owner applies
case, step, candidate and size-bound cuts, validates enabledness, interprets the native oracle and
commits evidence in canonical case order. Only a replayed candidate may
contribute coverage or a failure. The existing CPU shrinker operates on
the chosen failure under the current admissibility and causality conditions.

For a separately qualified finite coverage suite, the suite owner derives the
denominator from the declared criterion and exact reachable domain under the
same setup, guards and bound. An edge is a concrete enabled transition
including its typed identity and concrete endpoints. The transition-pair
denominator consists of all pairs feasible consecutively on one admitted
trace. Coverage counts a pair only after native replay observes both edges
consecutively. Coverage-directed selection
uses a stable order to choose proposals against a committed coverage snapshot.
Sampled or bounded observations do not establish global unreachability.
Unfinished closure remains undetermined outside any explicitly closed bound.

The first proposal prototype does not accelerate coverage-directed
coordination, exact coverage closure or bounded exhaustive enumeration.
Those require separate qualification. Cap device output counts and buffer
lengths at admission. Validate returned lengths, case indices and typed
transition ordinals before native replay or evidence commitment. Device
failure or malformed results follow typed failure handling and produce no
unverified coverage or witness.

## Dependencies

- [FR-120](./FR-120-simulate-a-checked-package-s-state-family.md)
- [FR-752](./FR-752-generate-model-based-tests-and-shrink-counterexamples.md)
- FSpec FR-190 owns test generation, native replay and shrinking semantics.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-1074-AC-1 | For the same bounded model, profile and seed, reversing two accelerator completions preserves case order after boundary partitions, invocation identity, native oracle outcomes and first failure. Changing the recorded initial root or transition ordinal fails replay. | Test |
| FR-1074-AC-2 | A suite that observes all edges but omits one feasible consecutive pair reports that pair uncovered. With a one-step bound, a pair whose edges can each occur separately within that bound is outside the exact bounded pair denominator. A disabled edge is outside the reachable-edge denominator, and a stopped exact search leaves unresolved denominator items undetermined. | Test |
| FR-1074-AC-3 | A candidate ending at a truncated expansion follows native settlement. With no decisive counterexample and truncation that leaves the oracle undecided, the case remains incomplete. A malformed device result contributes no coverage. A replayed failing candidate is shrunk on CPU, and the minimized candidate satisfies the original setup and enabledness conditions and fails the same clause. | Test |

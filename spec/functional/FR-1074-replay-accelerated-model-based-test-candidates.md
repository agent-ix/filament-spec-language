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
model-based tester SHALL select them under the native test contract. Replay
evidence is produced only when requested.

## Behavior

An eligible accelerator generates only independent seeded proposals for a
bounded state model. Those proposals enter after the existing boundary-partition sequence and
follows the existing profile, FR-752 case index, invocation coordinates,
root-selection rule and transition arguments. The CPU owner applies
case, step, candidate and size-bound cuts, validates enabledness, interprets the native oracle and
commits evidence in canonical case order. Local semantic execution validates
actions, coverage and effects before a candidate contributes coverage or a
failure. The existing CPU shrinker operates on
the chosen failure under the current admissibility and causality conditions.

For a separately qualified finite coverage suite, the suite owner derives the
denominator from the declared criterion and exact reachable domain under the
same setup, guards and coverage-closure bound. Candidate walks have a separate
sampling bound. An edge is a concrete enabled transition
including its typed identity and concrete endpoints. The transition-pair
denominator consists of all pairs feasible consecutively on one admitted
trace. Coverage counts a pair only after local semantic execution observes
both edges consecutively. Coverage-directed selection
uses a stable order to choose proposals against a committed coverage snapshot.
Sampled or bounded observations do not establish global unreachability.
Unfinished closure remains undetermined outside any explicitly closed bound.

The scratch-only proposal prototype does not itself accelerate
coverage-directed coordination, exact coverage closure or bounded exhaustive
enumeration. A native guided coverage suite SHALL score candidates in one
committed window against that window's frozen coverage snapshot, by newly
observed consecutive transition pairs, then newly observed concrete edges,
then earliest ordinal. The score uses exact feasible edges and pairs from the
declared finite closure bound. If a sampled walk contains an edge or pair
outside that exact closure, it receives no credit and the suite returns the
typed inconsistency stop. A shorter closure bound may be used with longer
candidate walks only when every candidate edge and pair is present in the
exact closure; sampling does not establish additional feasible items or
unreachability.

Every candidate draw in a window is considered in canonical ordinal order.
Request-local expansion reuse may share only exact ordered expansion facts
under the same subject, context and budget. Local execution still validates
actions, coverage and effects; it observes cancellation and its own resource
limits. A candidate that cannot beat the current best
under the exact score may omit optional replay and effect construction only after its
complete seeded native walk has been drawn and its score is known. That
omission cannot alter the feasible denominator, an oracle result, or an earlier
candidate's score. A chosen failing candidate SHALL replay natively before its
witness is emitted when replay evidence is requested; a stopped or disagreeing replay returns its original typed
failure. Semantic scoring and coverage do not require replay. Ties retain the earliest ordinal. The scorer is separate from
`run_model_based_test`: it does not suppress, reorder or replace that route's
clause evaluations, first failure or native shrinking.

Cap device output counts and buffer lengths at admission. Validate returned
lengths, case indices and typed transition ordinals before native replay or
evidence commitment. Device failure or malformed results follow typed failure
handling and produce no unverified coverage or witness.

## Dependencies

- [FR-120](./FR-120-simulate-a-checked-package-s-state-family.md)
- [FR-752](./FR-752-generate-model-based-tests-and-shrink-counterexamples.md)
- FSpec FR-190 owns test generation, native replay and shrinking semantics.

## Shared runtime

Candidate evaluation SHALL retain seeded choice and source occurrence through shrinking. A selected failure remains identifiable without running optional independent replay. See [FR-1097-AC-9](./FR-1097-define-exact-product-row-visitors-and-lifetimes.md).

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-1074-AC-1 | For the same bounded model, profile and seed, reversing two accelerator completions preserves case order after boundary partitions, invocation identity, native oracle outcomes and first failure. Changing the recorded initial root or transition ordinal fails replay. | Test |
| FR-1074-AC-2 | A suite that observes all edges but omits one feasible consecutive pair reports that pair uncovered. With a one-step bound, a pair whose edges can each occur separately within that bound is outside the exact bounded pair denominator. A disabled edge is outside the reachable-edge denominator, and a stopped exact search leaves unresolved denominator items undetermined. | Test |
| FR-1074-AC-3 | A candidate ending at a truncated expansion follows native settlement. With no decisive counterexample and truncation that leaves the oracle undecided, the case remains incomplete. A malformed device result contributes no coverage. A replayed failing candidate is shrunk on CPU, and the minimized candidate satisfies the original setup and enabledness conditions and fails the same clause. | Test |
| FR-1074-AC-4 | On a closed finite model, each guided window scores every fully drawn candidate against its one committed coverage snapshot by new consecutive pairs, new concrete edges and earliest ordinal. Candidate sampling and exact-closure bounds are explicit; every scored edge and pair must be present in the closure, even when candidate walks are longer. For a fixed seed, window size, candidate range and both bounds, pruning effects from a lower-scoring loser preserve the selected ordinal, feasible denominator and the separately run model-based-test oracle/failure/shrink result. Reversing ties keeps the lower ordinal. Local resource or cancellation stops follow the route's own limits. | Test |

---
id: TC-434
title: "Model limits have finite defaults and normalization stages stop at their bounds"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/NFR-012
    type: verifies
---
# TC-434: Model limits have finite defaults and normalization stages stop at their bounds

## Description

Verify NFR-012:

- `ModelNormalizationLimitsV1` and `PopulationAdmissionLimits` have finite
  defaults equal to NFR-012's values.
- A completed view records the limits it was normalized under.
- Every normalization fixture has the same outcome at the defaults and with
  bounds raised high enough for the fixture.
- Each normalization stage stops at its own visit bound before processing the
  over-limit item and exposes no partial view.
- Stage counters retain numeric counts only; normalization does not expose
  evaluator state.

## Test Procedure

1. Compare `ModelNormalizationLimitsV1::default()` and
   `PopulationAdmissionLimits::default()` with NFR-012's table. Normalize a
   small package at the defaults and at raised per-stage visit bounds, and read
   `EffectiveView::effective_limits`.
2. Normalize every fixture in `fsl-semantics/tests/it/model_normalization.rs`
   at the defaults and with raised bounds, and compare the outcomes.
3. Normalize type `A` with `n` fields and type `B` generalizing `A`, for
   `n` = 100 and 1000, applying each selected stage bound independently:
   - at `effective_declarations` 6, counting member identities;
   - at `derivation_facts` `2 + n + 3`, counting inherited members.
4. Normalize a lattice of two types per level, each generalizing both types
   of the level above, 10 and 18 levels deep, at `derivation_facts` 200, and
   the 18-level lattice again at `derivation_facts` 103.
5. Exercise each normalizer phase's discrete visit counter over 100000
   operations; confirm its count is independent from the other phases and
   from the record, fact and edge limits.
6. Normalize a 120-deep chain whose root declares 20 fields at the defaults,
   and read the retained facts and each inherited member's inherit fact.
7. Normalize a 10-deep chain with `model.ancestor_steps` 5 and
   `model.declaration_records` 10; raise the declaration bound to reach the
   edge bound, then raise `model.ancestor_steps` to fit the full walk.
8. For each `N` in 1,000, 4,000 and 16,000, construct one selected unit model
   whose `package.records` contains, in order, `N` record-value declarations
   followed by `N` field records. Give each record-value declaration exactly
   one field record that names it as owner. Use no inheritance, subsets or
   redefinitions. Admit the unit at default limits and use test-only phase
   counters to confirm bounded growth.
9. For a one-record-value/one-field input, first normalize the exact admitted
   `DomainPackage` with the same other limits and a high bound for the relevant
   visit phase; observe that phase's count `W` in test instrumentation. Admit
   the same input through unit intake with that phase bound set to `W - 1`;
   observe the attempted count in the common stop.

## Expected Results

1. The defaults equal NFR-012's values, and each view records the limits it
   ran under.
2. Every fixture's view identity and declarations, or its refusals, are the
   same at defaults and raised finite bounds.
3. Both sizes stop at the selected stage's visit bound. The
   declaration run admits 4 member identities and the fact run takes 4
   steps, for either `n`.
4. Both lattices complete at 200 with one fact per edge, 56 and 104
   retained facts (two qualify facts per level, four edges per level
   boundary), although the deeper one has 2^17 paths from its bottom type. At 103 the 18-level
   lattice stops with the common record for `model.derivation_facts`.
5. Each test-only phase counter equals the bounded operations for that phase;
   no phase's count includes visits from another phase.
6. The chain normalizes with 2,661 retained facts (241 for the types, 2,420
   for the members: 20 qualify facts at the root and 120 x 20 inherit facts), and every inherited member holds exactly one inherit
   fact and no qualify fact whose parent is the same member's identity in the preceding type.
7. The first run stops at `model.declaration_records`; with that bound raised,
   the next run stops at `model.ancestor_steps` with bound 5. Raising the edge
   bound to fit the walk completes normalization.
8. All three unit intakes complete within the finite bound of each relevant
   phase; test instrumentation sees bounded per-phase growth.
9. Unit intake stops at the selected phase's configured visit bound and
   attempted count, returns no `SelectedModels` value, and exposes no partial
   selected-model result.

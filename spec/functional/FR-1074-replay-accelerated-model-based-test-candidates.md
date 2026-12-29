---
id: FR-1074
org: agent-ix
title: "Use guided coverage in ordinary model-based tests"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-752, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-120, type: depends_on }
---
# FR-1074: Use guided coverage in ordinary model-based tests

## Description

The ordinary released model-based test product SHALL support guided coverage through the normal `fsl run` request and result writer. Guided runs SHALL use native sampled walks, the declared finite coverage bound, and the ordinary model-based test execution path. Independent checking and evidence output are opt-in.

## Behavior

The guided tester SHALL derive its bounded reachable-edge denominator and consecutive-pair denominator from the declared model, initialization, transition semantics, and closure horizon. A sampled walk may have its own step bound. Bounded closure makes no claim about reachability beyond its closed horizon; unfinished closure is reported as incomplete.

Within each committed candidate window, the tester SHALL rank walks by newly covered feasible consecutive pairs, then newly covered feasible edges, then earliest ordinal. The denominator and coverage indexes SHALL be exact. Candidate walks use the normal seeded sampler and requested initialization, resets, and action semantics. The tester SHALL execute selected actions through the ordinary native effects path. It SHALL not replay every prepared candidate, start proposal workers, or add a serialized catalog protocol. Prepared transition facts may be reused where repeated evaluation is measured and the facts remain valid for the request's source and semantic context.

A successful selected path may contribute only facts in the exact bounded denominator. A path that stops or whose action is unavailable follows the ordinary typed failure and stop behavior. Failures remain subject to the existing native shrinker; shrinking is measured separately from the coverage campaign.

## Shared runtime

Candidate evaluation SHALL retain seeded choice and source occurrence through shrinking. A selected failure remains identifiable without running optional independent replay. See [FR-1097-AC-9](./FR-1097-define-exact-product-row-visitors-and-lifetimes.md).

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-1074-AC-1 | For a fixed model, initialization, sampler, seed, and request bounds, the ordinary model-based test request produces the same ordered native draw and action semantics on repeated runs. | Test |
| FR-1074-AC-2 | For a closed finite model, feasible edges and consecutive pairs are derived exactly through the declared closure horizon. A pair whose edges cannot occur consecutively within that horizon is outside the denominator. An unfinished closure is reported as incomplete and does not establish global unreachability. | Test |
| FR-1074-AC-3 | A selected path executes actions through the ordinary effects path. An action or oracle failure is reported with the ordinary typed result, receives no unsupported coverage credit, and remains eligible for the existing native shrinker. | Test |
| FR-1074-AC-4 | Each committed window is ranked by newly covered feasible pairs, newly covered feasible edges, then earliest ordinal. Incremental coverage indexes produce the same selected path and exact edge/pair counts as a simple reference calculation. | Test |
| FR-1074-AC-5 | The released `fsl run` route accepts the guided model-based test request and writes its bounded, incomplete, or stopped result through the ordinary result writer. Independent checking and evidence generation are not run unless requested. | Test |
| FR-1074-AC-6 | When repeated evaluation justifies prepared transition reuse, ordinary simulation and guided selection consume the same request-local prepared facts. The tester executes the selected actions directly and does not replay every prepared candidate. No proposal workers or serialized catalog protocol are required. | Test |
| FR-1074-AC-7 | Prepared facts are not reused after a request's source or semantic context changes. | Test |
| FR-1074-AC-8 | On the frozen mutex(3)+reset comparison, the normal product route runs the established 30 seeds and reports steps to 95% coverage, reached coverage, and complete external campaign wall time against the 138 ms target. The one-step-deletion-minimal double-entry failure is measured separately. | Benchmark |

## Dependencies

- [FR-120](./FR-120-simulate-a-checked-package-s-state-family.md)
- [FR-752](./FR-752-generate-model-based-tests-and-shrink-counterexamples.md)
- FSpec FR-190 owns model-based test generation and native shrinking semantics.

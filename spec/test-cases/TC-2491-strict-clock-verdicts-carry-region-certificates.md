---
id: TC-2491
title: "Strict-clock verdicts carry region certificates"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-922
    type: verifies
---
# TC-2491: Strict-clock verdicts carry region certificates

## Description

Strict-clock verdicts carry region certificates.

Scope: FR-922-AC-1, FR-922-AC-2, FR-922-AC-3, FR-922-AC-4, FR-922-AC-9, FR-922-AC-10.

## Test Procedure

Prove `Deadline`, `Max` and `MeanTime` over `Retx` with the guard `self.x > 1 ms` under every scheduler; tamper the route and the values. Tests: `fsl-analyze/tests/it/timed_product_certificate.rs` `strict_guard_is_certified_over_regions`, `digital_values_for_a_strict_guard_are_rejected` (negative), `strict_mean_time_is_certified_over_boundary_regions`. For AC-4, an interim check of the grid walk until ADR-038 RL-3 (QSL-3495), `timed_product_certificate/region_successor.rs`: `a_delay_reaches_the_region_between_two_clocks_integer_crossings`, `a_strict_invariant_does_not_turn_the_skip_into_a_time_lock`, `a_closed_invariant_keeps_its_last_instant`, `an_until_over_the_skipped_region_is_proved`. For AC-9, `timed_product_certificate/bounded_monitor_profile.rs` `the_public_builder_gives_a_nested_window_its_pointwise_value`. For AC-10, `bounded_monitor_profile.rs` `a_window_claim_over_many_clocks_settles_with_its_value`.

Tag each test with `#[trace("TC-2491", ...)]` and the FR-922 criterion it asserts.

## Expected Results

- `Deadline` `ExactValue{99/100}` and `Max` `ExactValue{999/1000}`, region documents accepted.
- A digital route is refused `ObjectiveMismatch`; values with initial `9999/10000` are rejected `InequalityFails`.
- `MeanTime`'s maximum `20/9 ms` has an accepted boundary-region document.
- AC-4's two-clock subjects settle as stated there.
- AC-9's nested window, over a strict and a closed guard, has the product minimum `0` at the initial state.
- AC-10: nine, ten and eleven model clocks, each reset at a time of its own, settle `proved` with value 0 under a raised `exact_prob.max_clocks`, and the independent checker accepts each document. Twelve clocks exceed the shared writer's 1 GiB storage charge (7.2 times the document size): QSL-4241.

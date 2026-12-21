---
id: TC-2211
title: "The remainder walk finds the minimum and observes cancellation"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-495
    type: verifies
  - target: ix://agent-ix/filament-spec-language/NFR-011
    type: verifies
  - target: ix://agent-ix/filament-specification/TC-1660
    type: references
---
# TC-2211: The remainder walk finds the minimum and observes cancellation

## Description

Verify that the exact remainder interval of a large prime dividend over a
wide divisor range is found under the default checking limits, and
that a cancelled handle stops checking instead of widening the type.
Scope: FR-495-AC-20.

## Test Procedure

1. Under `CheckMode::Linked` and `CheckingLimits::default()`, check `big` of
   FR-495-AC-20 into `Int[1, 500000003]` and into `Int[2, 500000003]`.
2. Check `big` into `Int[1, 500000003]` under
   `check_with_cancel` with an already cancelled handle.

Test: `fsl-semantics/tests/it/division_law_selection.rs`
`the_remainder_walk_finds_the_minimum_and_observes_cancellation`, tagged
`#[trace("TC-2211", "FR-495-AC-20", "FSpec-TC-1660", "FSpec-FR-147-AC-14")]`.

## Expected Results

- Step 1: the first checks; the second refuses `unproved-range` at the `mod`.
- Step 2: one refusal, `CheckCause::Stopped` with the requested cancellation;
  no `unproved-range` refusal and no graph.

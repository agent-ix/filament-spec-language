---
id: TC-3125
title: "The application registry passes the caller's live-occurrence limit"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-485
    type: verifies
---
# TC-3125: The application registry passes the caller's live-occurrence limit

## Description

`ApplicationRegistry::begin_call` passes the caller's `SessionLimits` to the leaf, and the designated adapter counts the calls it evaluates inside one step from the session's `LiveContext`.

Scope: FR-485-AC-19.

## Test Procedure

Run the fixtures of FR-485-AC-19 through `ApplicationRegistry::begin_call`, supplying the caller's explicit live-occurrence bound and direct `Cancel` handle: generated `p` and interpreted `p` under `live_occurrences` 10, with a three-argument and a two-argument `c`, and generated `p` under `live_occurrences` 6. Compare common stop records, `location`, `frame_depth` and `peak_live_occurrences`. Include a pre-cancelled control and verify it returns cancellation before entering the body. Test: `fsl-replay/tests/it/application_live_occurrences.rs (new)` `registry_live_occurrence_limit_is_the_callers`.

Tag the tests `#[trace("TC-3125", "FR-485-AC-19")]`.

## Expected Results

- Limit 10, three-argument `c`: both stop at `c`'s call of `n` with the same common stop record: cause `live-frames`, setting `live_occurrences`, bound 10, needed 11, and equal `location` and `frame_depth`.
- Limit 10, two-argument `c`: both complete with `peak_live_occurrences` 10.
- Limit 6: the generated `p` stops at its call of `c` with the common stop record naming cause `live-frames`, setting `live_occurrences`, bound 6 and needed 7.
- The pre-cancelled control returns cancellation without entering the generated or interpreted body.

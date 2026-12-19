---
id: TC-2164
title: "The live-frame limit stops deep recursion independently of value limits"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/NFR-130
    type: verifies
---
# TC-2164: The live-frame limit stops deep recursion independently of value limits

## Description

The live-frame limit stops a deep recursion when other value and storage
limits are sufficient.

Scope: NFR-130-AC-3.

## Test Procedure

Run `d` of NFR-130 with `n = 1000000` through `command::run`, holding value and storage limits sufficient, once under the default live-frame limit and once with `evaluation.live_occurrences` 4000000. Test: `fsl-command/tests/it/spine_run.rs` `native_run_live_frame_limit_stops_deep_recursion`.

Tag the tests `#[trace("TC-2164", "NFR-130-AC-3")]`.

## Expected Results

- Default: exit 22, a typed live-frame stop naming `evaluation.live_occurrences`, bound `1048576`, needed count and call location.
- Raised: exit 0, the completed value `0`.

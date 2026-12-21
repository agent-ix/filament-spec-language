---
id: TC-1930
title: "Deep recursion stops at the live-occurrence bound, never on depth"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/NFR-130
    type: verifies
---
# TC-1930: Deep recursion stops at the live-occurrence bound, never on depth

## Description

Verify NFR-130-AC-3: recursive evaluation admits calls at the configured live-occurrence bound and stops before the next frame would exceed it, with no separate depth limit.

## Test Procedure

Call `d` of NFR-130 with `n = 200000` using a live-frame bound that admits the complete recursion, then repeat with a bound one frame below the required peak. Test: `fsl-eval/tests/it/evaluation_rulings.rs`.

## Expected Results

The first call returns `0`. The second returns a typed stop with cause `live-frames` before pushing the next frame, naming `evaluation.live_occurrences`, its bound, needed amount and call location. No outcome names an independent recursion-depth limit.

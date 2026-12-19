---
id: TC-2628
title: "Incremental monitor outcomes use caller bounds without charge totals"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-643
    type: verifies
---
# TC-2628: Incremental monitor outcomes use caller bounds without charge totals

## Description

Verify that incremental clause reports preserve their semantic batch results, expose no admission/evaluation charge totals, and stop at caller-owned retained-state bounds or the finite deadline with their typed outcomes.

Scope: FR-643-AC-12.

## Test Procedure

1. Open a `Finite` session over the `Recent` clause of FR-643-AC-5, with levels 0, 1, 0 and `retained_positions` 2. Compare each report's semantic members with `B(k)` from FR-283's `monitor` over the same prefix; inspect the report shape for absence of per-step and cumulative usage totals.
2. Open the same session with a `Cancel` handle already carrying `Deadline`, call `step`, then inspect the session checkpoint.

Tag the tests `#[trace("TC-2628", "FR-643-AC-12")]`.

## Expected Results

- Step 1: reports expose no charge-total field; category, truth, disposition, counterexample or witness, settlement and positions equal `B(k)` through the first two observations. The third settles `Recent` `incomplete` with the `monitor.retained_positions` stop and no truth; other clause results are unaffected.
- Step 2: `step` returns the deadline cancellation outcome and the checkpoint is byte-equal to the state before the call.

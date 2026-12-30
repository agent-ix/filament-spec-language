---
id: TC-1588
title: "State-graph items report witnesses and counterexamples"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-628
    type: verifies
---
# TC-1588: State-graph items report witnesses and counterexamples

## Description

Verify FR-628's request and result. Scope: FR-628-AC-1 to FR-628-AC-3 and FR-628-AC-6.

## Test Procedure

1. Analyze `possible (value = 3)` over the Counter fixture, and `possible (value = 0)` over the Counter started at `value = 1`.
2. Analyze `always possible (value = 0)`.
3. Analyze `possible (value = 3)` with `witness_samples` 3 and seed 7 twice.
4. With the primary solver configured, analyze the split-action commit fixture
   with sampling disabled and require `symbolic-possible`. Check the horizon
   before a hit and the first-hit horizon. Compare the latter's path with the
   ordinary packed search for the same request.
5. Require `symbolic-possible` for an `always possible` claim.

## Expected Results

- Step 1: `proved` with a replayed three-step witness; `refuted`.
- Step 2: `refuted` with a path to `value = 1`.
- Step 3: exactly one sampled witness (one instance, one initial state) with seed 7 and a trace index below 3; the record names `witness_samples` 3 and seed 7; equal evidence across the runs.
- Step 4: the shorter request returns `bound-reached`. The first hit
  returns `well-definedness-unchecked` with the same replayed path as the
  packed search. The symbolic requests identify the selected method.
- Step 5: the method is unavailable for the claim.
- Assertions compare the outcome document's typed members and the exit code, never message text.

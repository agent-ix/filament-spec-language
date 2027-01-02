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
   with omitted, zero and positive walk counts. Use participant count
   and horizon pairs `(3,4)`, `(3,5)`, `(5,6)`, `(5,7)`, `(7,8)`, and `(7,9)`.
   Compare automatic and required `symbolic-possible` selection with and
   without the solver. Compare first-hit paths with the packed search at
   zero walks. Exercise a seed and a walk-step limit with the count omitted.
   Compare request-wide zero with item-level zero. Repeat request-wide zero
   with a one-state limit.
5. Analyze a closed-graph Possible claim with an unreachable target, with
   automatic and required `symbolic-possible` selection. Require
   `symbolic-possible` for an `always possible` claim.

## Expected Results

- Step 1: `proved` with a replayed three-step witness; `refuted`.
- Step 2: `refuted` with a path to `value = 1`.
- Step 3: exactly one sampled witness (one instance, one initial state) with seed 7 and a trace index below 3; the record names `witness_samples` 3 and seed 7; equal evidence across the runs.
- Step 4: with the solver and omitted or zero walks, the shorter requests
  return `bound-reached`. The first hits return
  `well-definedness-unchecked` with replayed paths. The automatic 3- and
  5-participant requests identify packed exploration and the 7-participant
  requests identify `symbolic-possible`. The required symbolic search gives
  the same canonical paths as packed exploration at zero walks. At the first
  hit with packed sampling enabled, check replay and the original sampled or
  explored source. Request-wide and item-level zero give the same symbolic
  witness. With a state limit of one, packed exploration reports the limit
  and the required method declines. Positive counts retain the requested
  walks. A seed or walk-step limit alone retains 64.
  Without a solver, automatic exploration retains the original walk count
  or its default of 64. Check the selection reason and effective sampling
  in accounting and the typed reason for unavailable required searches.
- Step 5: the closed claim returns a replayed trap refutation from packed
  exploration when method selection is automatic. The required requests
  return `unsupported_construct` naming `symbolic-possible` in the detail.
- Assertions compare the outcome document's typed members and the exit code, never message text.

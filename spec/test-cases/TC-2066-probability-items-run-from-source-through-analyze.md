---
id: TC-2066
title: "Probability items run from source through analyze"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-741
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-286
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-1042
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-1043
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-1049
    type: verifies
---
# TC-2066: Probability items run from source through analyze

## Description

Verify every probability item class through a `native-analyze/1` request compiled from source.

Scope: FR-741-AC-1 to FR-741-AC-4, FR-741-AC-7, FR-286-AC-41, FR-1042-AC-6 and AC-15, FR-1043-AC-4, FR-1049-AC-12.

## Test Procedure

1. Run the statistical items of FR-741-AC-1 with `workers` 1 and 4; replay each reported witness.
2. Run the exact items of FR-741-AC-2 and check each certificate with `fsl-probability-check` in a separate process.
3. Run the refuting exact item and the timed exact item of FR-741-AC-3.
4. Run the refused items of FR-741-AC-4.
5. For AC-15, check interval documents with scalar bit lengths exactly at and one above `max(max_rational_bits, 16 * max_precision_bits)` under precision-dominated, rational-limit-dominated and equal-term requests. Run each document through producer output and the separate replay checker; assert the limit setting for each case.
6. For FR-1049-AC-12, run the authoritative rover `staged-vote-probability-missed.json` analyze request with its default limits. Assert exit 21, stage S6c, an item-level `not-markov` cause with 8,004 post-states and the first two canonical state keys, and no diagnostics or proof evidence.

Tag each test with `TC-2066` and the acceptance criteria it checks.

## Expected Results

Each item settles as its AC states, with the result members FR-741 lists.

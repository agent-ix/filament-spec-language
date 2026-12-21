---
id: TC-1385
title: "Fast-path operations preserve interpreter outcomes"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-562
    type: verifies
---
# TC-1385: Fast-path operations preserve interpreter outcomes

## Description

Verify outcome parity for fast-path and kernel-call operations.

Scope: FR-562-AC-4.

## Test Procedure

1. For each function of FR-562-AC-1 to AC-3, call it at its range ends on the
   JIT and on the interpreter under the same caller bounds, and compare values
   and typed outcomes.
2. Repeat a call with a caller bound that stops evaluation.

Tag the tests `#[trace("TC-1385", "FR-562-AC-4")]`.

## Expected Results

- Step 1: values and typed outcomes are equal.
- Step 2: both runs return the same typed stopped outcome and no completed
  value.

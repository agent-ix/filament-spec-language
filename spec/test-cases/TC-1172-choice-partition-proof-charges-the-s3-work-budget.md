---
id: TC-1172
title: "Choice and repeat guards use independent Boolean atoms"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-218
    type: verifies
---
# TC-1172: Choice and repeat guards use independent Boolean atoms

## Description

Verify the independent-atom semantics of choice partition and repeat
feasibility, including the caller's original cancellation.

## Test Procedure

1. Check complementary choice guards over three distinct Boolean atoms and
   over repeated occurrences of one atom. Repeat with a valuation that
   exposes an uncovered case and one that exposes an overlapping case.
2. Check the nested-repeat progress fixtures in FR-218-AC-32, once with a
   feasibly false nested guard and once with a tautological guard.
3. Cancel a guard proof through the original request context.

## Expected Results

- Both complementary choices pass. The gap and overlap retain their
  respective `missing-arm` and `duplicate-arm` findings.
- A feasible skip preserves the outer repeat's progress refusal. The
  tautological guard removes that skip.
- Cancellation retains its original cause and supplies no semantic finding.

---
id: TC-1338
title: "FSL application observation preserves evaluation outcomes and losses"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-090
    type: verifies
---
# TC-1338: FSL application observation preserves evaluation outcomes and losses

## Description

Verify that `ApplicationObservation` exposes the typed outcome, source
location and losses of one checked function-body evaluation.

## Test Procedure

1. Evaluate checked function bodies that complete, return a typed refusal,
   return undefined, and stop at a value or storage bound.
2. Read each returned `ApplicationObservation` and the corresponding direct
   evaluation result.

## Expected Results

- The observation and direct result have equal outcome, source location and
  ordered loss values.
- Stops retain their typed cause and applicable bound/location without a
  partial value.

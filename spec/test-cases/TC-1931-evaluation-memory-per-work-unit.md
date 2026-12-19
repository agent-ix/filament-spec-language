---
id: TC-1931
title: "Evaluation storage respects the configured bound"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/NFR-130
    type: verifies
---
# TC-1931: Evaluation storage respects the configured bound

## Description

Verify NFR-130-AC-1: retained evaluator storage stays within its configured byte bound and a denied reservation does not mutate the retained value.

## Test Procedure

Exercise a checked-term evaluation that builds and retains a collection result. Set its owning storage limit to admit the exact retained result, then repeat with a bound one byte below the required reservation. Inspect the retained value and typed stop. Test: `fsl-eval/tests/it/evaluation_rulings.rs`.

## Expected Results

At the exact bound the result completes and retained bytes do not exceed the configured limit. Below the required reservation, evaluation returns a storage-limit stop naming the owner, bound, required amount and location, with no partial result retained.

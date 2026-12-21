---
id: TC-795
title: "Unit compile stops for a dispatch family past the caller's family_steps limit"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-302
    type: verifies
---
# TC-795: Unit compile stops for a dispatch family past the caller's family_steps limit

## Description

Verify the `family_steps` limit at compile. Scope: FR-302-AC-5.

## Test Procedure

1. Compile a unit whose called operation's family has `n = 3` `redefines`
   edges with `SpineLimits` setting `family_steps = 3`.
2. Compile the same unit with `family_steps = 2`.

## Expected Results

1. The compile succeeds.
2. The compile stops at S3 with the common typed edge-limit record naming
   `model.family_steps`, bound 2 and attempted count 3; no checked package or
   partial dispatch table is returned.

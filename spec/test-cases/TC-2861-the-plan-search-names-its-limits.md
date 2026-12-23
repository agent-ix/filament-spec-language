---
id: TC-2861
title: "The plan search names its plan_search limits"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-1011
    type: verifies
---
# TC-2861: The plan search names its plan_search limits

## Description

Verify the plan search limits. Scope: FR-1011-AC-1 and AC-2.

## Test Procedure

1. Run with `max_states` 1.
2. Run with `limits` `{"max_steps": 1}`, `{"max_work": 1}`, `{"max_states": 0}` and no `limits`.

## Expected Results

- Step 1: `incomplete` naming `plan_search.max_states`, exit 22.
- Step 2: `unknown-member` at `/request/synthesis/limits/max_steps`, `unknown-member` at `/request/synthesis/limits/max_work` and `invalid-value` at `/request/synthesis/limits/max_states`, exit 20; the defaults listed.

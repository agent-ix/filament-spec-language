---
id: TC-2863
title: "Plan refusals by stage"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-1013
    type: verifies
---
# TC-2863: Plan refusals by stage

## Description

Verify S3 plan refusals and request admission refusals. Scope: FR-1013-AC-1, AC-2 and AC-4.

## Test Procedure

1. Check a plan with `domain` `Int[-1, 3]`.
2. Check a goal reading `Reach.elapsed` over the spine model.
3. Send `synthesis` members naming the value-type `synthesis` `Pick` with `initial`, a `declaration` `Nope`, the policy `Nowhere`, a policy over `Braking`, and, under the population bound `bound HistoryBound on Config::config_history [1]`, the two-object healthy snapshot.
4. Use a string `initial` naming a returned plan state without the input snapshot envelope. Then supply the envelope with a result-form integer in one snapshot field.

## Expected Results

- Step 1: `ill_typed`/`type-mismatch`, exit 20.
- Step 2: `missing_declaration`/`missing-name` at `elapsed`, exit 20.
- Step 3: `unknown-member` at `/request/synthesis/initial`; `missing-name` at `/request/synthesis/declaration` and `/request/synthesis/policy/0`, `type-mismatch` at `/request/synthesis/policy/0`, the snapshot's admission refusal at `/request/synthesis/initial`; each exit 20, no outcome.
- Step 4: `invalid_runtime_input`, exit 20, no synthesis outcome. The locus names the file and the failing snapshot member. The diagnostic details carry the request pointer.

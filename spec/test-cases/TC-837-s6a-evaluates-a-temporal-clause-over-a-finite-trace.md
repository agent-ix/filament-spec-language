---
id: TC-837
title: "S6a evaluates a temporal clause over a finite trace with typed positions and bounded visits"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-327
    type: verifies
---
# TC-837: S6a evaluates a temporal clause over a finite trace with typed positions and bounded visits

## Description

Verify bounded-profile evaluation over a closed trace, activation,
`TemporalPosition` decoding and encoding, and the discrete per-stage visit
count and stop.

Scope: FR-327-AC-1 to FR-327-AC-4, AC-8 to AC-13.

## Test Procedure

Use the `Counter` trace with `c.value` 0, 1, 2 under event-position
false-extension.

1. Evaluate the four `on origin` clauses of FR-327-AC-1.
2. Evaluate `always[0,0] holds(c.value <= 1)` with activation `on each`.
3. Decode `0`, `2`, `02`, `-1`, the empty string and
   `18446744073709551616`; reconstruct position 3; encode position 12.
4. Evaluate `eventually[0,2] holds(c.value = 2)` `on origin` with the
   temporal visit bound set to 3, then 4, counting visits.
5. Evaluate `always[0,3] true`, `always[0,3] (true)` and `always[0,3] holds(c.value <= 2)`.
6. Evaluate the `until` and `release` clauses of FR-327-AC-9.
7. Evaluate the `once[1,1]`, `once`, `historically`, dual-agreement and pointwise-negation clauses of FR-327-AC-10 to AC-13.

Tag the tests `#[trace("TC-837", "FR-327-AC-n")]`.

## Expected Results

- Step 1: `true`; `false` at 0; `false`; `true`.
- Step 2: `false` at position 2.
- Step 3: positions 0 and 2; four `invalid_runtime_input`/`invalid-value`
  refusals; position 3 refuses the same way; `12`.
- Step 4: 4 visits (the `eventually` node at position 0 and the `holds`
  atom at positions 0, 1 and 2); with bound 3, a typed visit-limit stop at
  position 2 and no truth value; with bound 4, `Completed(true)` and a
  `temporal_evidence.evaluation_steps` usage count of 4.
- Step 5: `true`; `true`; `false`.
- Step 6: `true`; `false`; `true`; `false`.
- Step 7: `true`; `false` at position 1; `true`; `false` at position 0; each dual form equals its operator's outcome; `true`; `false` at position 0.

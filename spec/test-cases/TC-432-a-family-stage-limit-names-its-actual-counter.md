---
id: TC-432
title: "A family check's stage visit bound reports the denied next count"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-062
    type: verifies
---
# TC-432: A family check's stage visit bound reports the denied next count

## Description

Verify that input bytes and stage-local S3 visits are discrete bounds and
that a common stop record reports the bound and the next required amount.
Scope: FR-062-AC-12.

## Test Procedure

Check the declaration `f() -> Boolean = true` through
`ValueFunctionFamily::check`, measuring its preimage byte length `b` and
stage-local visit count `w` with the same count `check` uses:

1. Input-byte limit `b - 1`; then limit `b`.
2. Stage-local visit bound `w - 1`; then bound 0; then check the declaration
   twice in separate package-check operations, each with bound `w`.
3. Check the larger declaration `g() -> Boolean = if true then false else
   true`, whose measured byte length `b'` exceeds 1, with input-byte limit 0.

## Expected Results

- Step 1: with `intake.input_bytes` at `b - 1`, the common stop record names
  that bound and `needed: b`; at `b` it admits.
- Step 2: with `s3.work_units` at `w - 1`, the common stop record names the
  bound and `needed: w`; bound 0 stops with the first required visit. Each
  separate check at bound `w` admits; visits from one check do not carry into
  another operation.
- Step 3: with the byte bound at 0, the common stop record names
  `needed: b'`, the measured preimage size.

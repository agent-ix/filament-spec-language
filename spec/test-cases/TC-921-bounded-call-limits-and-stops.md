---
id: TC-921
title: "Call limits produce a bounded-execution stop record"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-100
    type: verifies
---
# TC-921: Call limits produce a bounded-execution stop record

## Description

Verify that a caller-supplied value limit is applied to a native run and that
the stop record reports the bound, needed size, location and call stack. Verify
that the request rejects malformed or unknown bounds before execution.

Scope: FR-255 and FR-100-AC-6, FR-100-AC-13.

## Test Procedure

1. Run `seven` from `tests/fixtures/spine-compile.native` with a value limit
   below the integer result's required size; repeat at the exact needed size.
2. Submit requests with an unknown bound name, a negative bound, a fractional
   bound, and a bound larger than its setting's representable range.
3. Submit a request with no bounds object and verify it uses FR-255's
   published finite defaults.
4. Decode and replay a request with `stage_limits` setting one value bound
   below the fixture's needed size, then at the exact needed size.

Tag the tests `#[trace("TC-921", "FR-100-AC-6")]` and
`#[trace("TC-921", "FR-100-AC-13")]`.

## Expected Results

- Step 1: below the needed size the run stops with cause `value-limit`, the
  setting and bound, exact needed size, operation location and call stack; at
  the exact size it completes with integer `7`.
- Step 2: each malformed or unknown setting refuses at request admission and
  no stage runs.
- Step 3: omitted limits use the finite defaults stated in FR-255.
- Step 4: the below-bound replay returns the shared value-limit stop record;
  the exact-bound replay completes. The setting changes only its named bound.

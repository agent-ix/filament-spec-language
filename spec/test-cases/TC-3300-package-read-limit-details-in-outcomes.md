---
id: TC-3300
title: "Strict package-read stops use the shared stop record"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-286
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: verifies
---
# TC-3300: Strict package-read stops use the shared stop record

## Description

Verify that a strict package-reader limit reported by export, package synthesis
or package-run uses the common `StopRecord` in its command outcome. Scope:
FR-286-AC-42 and FR-255-AC-51.

## Test Procedure

1. Measure the minimum `i2.read_storage_bytes` bound that admits a checked
   package through each caller path.
2. Run each path with bound zero, one byte below its measured bound and at the
   measured bound.
3. Validate each outcome against `OUTCOME_SCHEMA_1`.

## Expected Results

- Step 1: the measured bound is positive and the fixture is admitted at that
  bound.
- Step 2: zero and one byte below stop with cause `stage_limit_exceeded` and
  a common `StopRecord` containing setting `i2.read_storage_bytes`, the
  configured bound, needed byte amount and package location when available.
  No separate `kind`, `bound`, `actual` or `setting` diagnostic fields are
  duplicated. At the exact bound, no read-storage stop occurs.
- Step 3: every outcome validates against the schema, including the shared
  stop record shape.

Test: `fsl-command/tests/it`.

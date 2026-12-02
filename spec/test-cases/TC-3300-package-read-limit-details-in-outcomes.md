---
id: TC-3300
title: "Strict package-read limit details survive command outcomes"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-286
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: verifies
---
# TC-3300: Strict package-read limit details survive command outcomes

## Description

Verify that a strict package-reader limit reported by export, package synthesis
or package-run keeps its catalog fields in the command outcome. Scope:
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
- Step 2: zero and one byte below refuse with `stage_limit_exceeded`; the
  diagnostic details contain `kind`, `bound`, `actual` and
  `setting: i2.read_storage_bytes`. At the exact bound, no read-storage limit
  refusal occurs.
- Step 3: every outcome validates against the schema, including the limit
  detail object.

Test: `fsl-command/tests/it`.

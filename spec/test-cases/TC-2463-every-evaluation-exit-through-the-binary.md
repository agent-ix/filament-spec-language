---
id: TC-2463
title: "Every evaluation exit code is produced through the fsl binary"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-870
    type: verifies
---
# TC-2463: Every evaluation exit code is produced through the fsl binary

## Description

Verify exits 10, 11, 20 and 22 from the `fsl` process. Scope: FR-870-AC-1 to FR-870-AC-5; AC-1 to AC-4 are driver tests, AC-5 an inspection of the filament-examples suite.

## Test Procedure

1. Run the violating-parent clause request and the FR-870-AC-2 float-conversion call request with `a` +infinity (`7ff0000000000000`), then with `a` 1.0 (`3ff0000000000000`), through `fsl run`.
2. Run FR-870's timestamped finite-window request with `p` absent at stamp 2, then with `p` true at stamp 5.
3. Run an unknown-function request and `seven` with a value or storage limit
   below the result's required bound.
4. Inspect the filament-examples exit-11 case and run the examples runner.

## Expected Results

- Step 1: exit 10 twice, categories violation and undefined (`ieee-not-finite`); the 1.0 call exits 0 with the rational 1.
- Step 2: exit 11, category indeterminate, `MissingValuation`; then exit 0.
- Step 3: exit 20 and exit 22; the latter document reports a typed value or
  storage stop with its setting, bound and needed amount.
- Step 4: the case expects 11 and the runner fails on any other exit.

Test: filament-driver `fsl-cli/tests/binary_process.rs`.

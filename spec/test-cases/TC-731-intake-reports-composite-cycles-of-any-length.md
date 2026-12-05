---
id: TC-731
title: "Intake reports composite cycles of any length"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-260
    type: verifies
---
# TC-731: Intake reports composite cycles of any length

## Description

Verify that the FSL reader reports a composite cycle however long it is,
independently of adapter-side FCD validation.

Scope: FR-260-AC-3.

## Test Procedure

Run every step on a thread spawned with a 512 KiB stack unless the step says otherwise.

1. Build a neutral package document whose composite types `C0` to `C299` each
   hold the next, and `C299` holds `C0`.
2. Build the same neutral shape with 100,000 types.

Tag the tests `#[trace("TC-731", "FR-260-AC-3")]`.

## Expected Results

- Steps 1 and 2: each neutral document is refused by the FSL reader with its
  typed malformed-declaration cause naming the relationship that closes the
  cycle.

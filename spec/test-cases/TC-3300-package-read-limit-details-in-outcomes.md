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

Verify that source analysis preserves a package reader's encoded-size
refusal in its command outcome.

## Test Procedure

Compile a source analysis request with `i2.input_bytes` below the
resulting canonical package size.

## Expected Results

The request stops before an item runs. The package reader's outcome names
`i2.input_bytes`, the configured bound and the needed encoded size.

Test: `fsl-command/tests/it`.

---
id: TC-3317
title: "Reject malformed segment receipts and uninitialized word spans"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-1070-AC-11
    type: verifies
---
# TC-3317: Reject malformed segment receipts and uninitialized word spans

## Description

Verify that native output is validated before any packed word or result is
consumed.

## Test Procedure

Start with one valid receipt and span. Independently mutate the receipt version,
committed range, event count, post count, stop discriminant, high-water mark,
and transfer-complete flag. Mutate the span width, alignment, length, initialized
extent, and an event's post index.

## Expected Results

The valid receipt is accepted. Each malformed variant returns the typed
operational failure before a verdict, finding, replay input, or fallback is
produced. No out-of-range or uninitialized word is read.

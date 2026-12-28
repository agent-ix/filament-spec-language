---
id: TC-3318
title: "Advance a resident run with validated and reproducible segment receipts"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-1070-AC-12
    type: verifies
---
# TC-3318: Advance a resident run with validated and reproducible segment receipts

## Description

Verify that resident advancement reports exact committed ranges, event and
post-state counts, disposition, stop details, and high-water marks.

## Test Procedure

Advance the same finite fixture once with a budget covering all candidates and
again with budgets ending at each candidate boundary. Validate every receipt,
concatenate its events, and compare with the serial reference. Repeat with a
stop, cancellation, output-capacity boundary, and counter overflow.

## Expected Results

Each receipt describes exactly the committed range and initialized outputs.
The concatenated accepted run matches the reference. Stops, cancellation,
capacity exhaustion, and overflow remain typed and preserve their exact locus
and needed amount; a later segment is not advanced after a stop.

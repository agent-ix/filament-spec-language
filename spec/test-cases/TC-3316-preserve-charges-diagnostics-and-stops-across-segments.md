---
id: TC-3316
title: "Preserve exact accounting, diagnostics, findings and stops across segments"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-1070-AC-10
    type: verifies
---
# TC-3316: Preserve exact accounting, diagnostics, findings and stops across segments

## Description

Verify that candidate segmentation does not change the ordered reference
effects, including work charged before a rejection, a finding, and a stop.

## Test Procedure

For a fixture containing an accepted transition, an undefined/rejected
candidate, a finding, and a limit stop, capture the ordered event stream and
counter deltas from one unsplit run. Repeat with splits at every candidate
boundary and with the stop immediately after a segment boundary.

## Expected Results

The concatenated event bytes, charge sequence, diagnostic fields, finding
order, and complete FR-286 stop record (cause, setting, bound, needed amount,
locus, and losses) equal the unsplit reference. No event after the admitted
stop is evaluated, and the provider is not retried with a different provider
or cheaper limits. An earlier canonical outcome wins over a later parent-local
stop or operational failure.

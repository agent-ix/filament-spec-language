---
id: FR-1057
org: agent-ix
title: "Inline only parity-preserving accounting grants"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/US-030, type: traces_to }
  - { target: ix://agent-ix/filament-spec-language/FR-295, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-561, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-276, type: depends_on }
---
# FR-1057: Inline only parity-preserving accounting grants

## Description

Generated code MAY inline successful grant admission only through the
Cursor interface supplied by the exact-kernel owner (`filament-exact`). The
backend SHALL retain the reference evaluator's events, totals and stop points.

## Inputs

The caller-owned exclusive `&mut Cursor`, the event kind, amount and checked
descriptor. Capture, denial and cancellation use the cursor's state.

## Outputs

The admitted grant or the typed stop, with reference parity.

## Behavior

The backend SHALL borrow the caller's exclusive `&mut Cursor` for one
execution and use the same two-step grant interface as the reference route.
It SHALL preserve the checked event order, descriptors, amounts and fixed
pending cancellation locations. A denied preflight SHALL commit no part of
that event. Physical polls and instructions omitted by optimization add no
logical event. Generated code SHALL NOT keep a counter mirror, an accounting
selector or a second cancellation channel.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1057-AC-1 | For each accounting event, inline and reference grants admit identical totals at zero, exact limit and one-under-limit; amount or accumulated-count overflow yields the typed stop and never wraps to an admitted grant. | Test |
| FR-1057-AC-2 | Capturing a recursive, quantifier and arithmetic call yields the reference's ordered event trace, descriptors, locations and stop points. Injected denial uses the cursor's two-step grant, and pending cancellation reports the same descriptor and paid prefix even when physical polling points differ. | Test |
| FR-1057-AC-3 | The generated backend uses only the caller-borrowed cursor and owner grant interface; it stores no private counter offsets, counter mirror, policy selector or second cancellation channel. | Inspection |

## Dependencies

The Exact Cursor grant API is an exact-kernel-owned prerequisite for enabling
the optimization, not a claim that the current dependency already exposes it.

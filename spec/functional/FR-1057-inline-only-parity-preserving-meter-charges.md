---
id: FR-1057
org: agent-ix
title: "Inline only parity-preserving meter charges"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/US-030, type: traces_to }
  - { target: ix://agent-ix/filament-spec-language/FR-295, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-561, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-276, type: depends_on }
---
# FR-1057: Inline only parity-preserving meter charges

## Description

On v1, generated code MAY inline the successful meter charge's checked add
and limit comparison only through a stable meter-cell interface supplied by
the exact-kernel owner (`filament-exact`, formerly `quire-exact`). The
backend SHALL retain the interpreter's charges, totals and stop points for
the selected policy.

## Inputs

For v1, the call-owned meter, charge kind, amount and semantic charge point.
For v2, the selected account's checked grant request. Both use the selected
owner's capture, denial and cancellation state.

## Outputs

The admitted charge or the existing typed stop, with interpreter parity.

## Behavior

For `filament.value.accounting/v1`:

- The backend SHALL borrow the owner's stable, layout-declared meter cell
  for one evaluation, without inferring offsets into the private `Meter`
  representation or storing a pointer beyond that evaluation.
- The inline path SHALL admit the same amount at the same point as the
  interpreter, with checked arithmetic.
- When the addition overflows or would exceed the limit, the backend SHALL
  enter the owner's slow path before any later semantic operation.
- Active charge capture, accounting observation, injected denial or pending
  cancellation SHALL enter the owner's slow path at that charge. The slow
  path SHALL use FR-561's fixed shim symbols and the meter's cancellation
  handle; generated code SHALL NOT introduce another cancellation channel.
- The implementation SHALL use the ordinary owner charge operation until
  the stable cell is available and its compatibility is checked. No local
  mirror of private owner counters is permitted.

### Successor accounting parity

Where a backend admits `filament.value.accounting/v2`, it SHALL use the
selected policy owner's grant interface and qualify that route separately
from v1. V2 charge capture SHALL preserve the checked event order,
descriptors, amounts and fixed pending cancellation locations of the
reference route. Physical polls and instructions omitted by optimization
add no logical event. The stable `Meter` cell, FR-561 shim and earlier
charge-capture comparison apply to v1.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1057-AC-1 | With v1, for each generated charge kind, inline and ordinary owner charging admit identical totals at zero, exact limit and one-under-limit; amount or accumulated-count overflow yields the owner's typed stop and never wraps to an admitted charge. | Test |
| FR-1057-AC-2 | With v1, capturing a recursive, quantifier and arithmetic call yields the interpreter's ordered charge trace, causes, locations and stop points. Enabling capture or injected denial invokes the owner slow path; pending cancellation is observed at the same charge as ordinary charging, including an otherwise successful add-and-compare. | Test |
| FR-1057-AC-3 | With v1, the generated charge layout comes from the owner's stable interface, each pointer is call-borrowed and the backend has no private-Meter offsets or counter mirror; without that interface all charges use the ordinary kernel shims and parity remains unchanged. | Inspection |
| FR-1057-AC-4 | For an explicitly selected v2 call, the reference and admitting compiled backend report the same located first denial. A cancellation injected at the same canonical grant yields the same next pending descriptor and paid prefix even when the backends poll at different physical points before the next grant. | Test |

## Dependencies

The stable meter-cell API is an exact-kernel-owned prerequisite for enabling
the optimization, not a claim that the current dependency already exposes it.

---
id: FR-486
title: "Allocate supplied admission and conversion limits at the FSL evaluator boundary"
type: FR
relationships:
  - target: ix://agent-ix/filament-semantic-value/FR-109
    type: depends_on
  - target: ix://agent-ix/filament-semantic-value/FR-122
    type: depends_on
  - target: ix://agent-ix/filament-exact/FR-372
    type: depends_on
  - target: ix://agent-ix/filament-exact/FR-380
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-323
    type: depends_on
---
# FR-486: Allocate supplied admission and conversion limits at the FSL evaluator boundary

## Description

The FSL evaluator and its supplied-admission caller shall allocate each supplied-membership and conversion event to its initiating phase and finite bound. This allocation carries the evaluator and conversion-owner portions of FSV FR-109-AC-6, the FSL caller portion of the supplied-caller controls formerly filament-exact FR-380-AC-6, and the evaluator-effect portions formerly filament-exact FR-372-AC-5 and FSV FR-109-AC-8.

## Inputs

- A checked call with supplied arguments, the original cancellation handle, and conversion and admission budgets.
- The admitted numeric magnitude bound, or its FSpec FR-323 default when the FSL caller omits the bound.

## Outputs

- The existing typed supplied-admission or conversion result and its initiating phase attribution.

## Behavior

1. The FSL system shall account for each supplied-membership or conversion event once against the finite bound of the phase that initiated it. An event is one logical membership check or one logical conversion, so a shared helper invoked on behalf of an event adds no second debit to that event's bound or to any other phase's bound.
2. The FSL system shall not create an evaluated `FunctionCall` for supplied membership or conversion.
3. The FSL caller shall resolve an omitted numeric magnitude bound to FSpec FR-323's published 4096-bit default and pass that bound to FSV.
4. The FSL system shall attribute a budget denial or cancellation raised during a membership or conversion event to the phase that initiated that event.
5. A membership or conversion event shall leave evaluator value and search-limit outcomes unchanged; its own denial or cancellation shall retain the initiating phase and typed cause.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-486-AC-1 | For a conversion-triggered shared helper call and for a membership check, the initiating phase's finite bound is applied once per logical event, the other phase's bound is not applied to that event, and no admission or conversion failure is labelled as an evaluated `FunctionCall`. | Test |
| FR-486-AC-2 | Inspection of the supplied-argument admission and conversion paths finds, for each reachable event (membership check, conversion of a supplied value, shared-helper call made for either, and typed projection of a denial or cancellation), exactly one limit owner: the initiating phase. The inspection fails if an event is debited to another phase, alters the evaluator's finite execution context, constructs a `FunctionCall`, or has no finite bound. | Inspection |
| FR-486-AC-3 | When the FSL supplied caller omits the numeric magnitude bound, the bound it passes to the FSV helper is the 4096-bit default published by FSpec FR-323. | Test |
| FR-486-AC-4 | For the supplied Integer and Rational path of filament-exact FR-380, the FSL caller passes the resolved finite bound through and preserves the helper's typed result. | Test |
| FR-486-AC-5 | For the integrated supplied Decimal fixture of FSV FR-122-AC-2, membership, nonmembership, bound denial and cancellation through the original `Cancel` preserve their typed outcomes and phase attribution. | Test |
| FR-486-AC-6 | When the membership bound is reached, or the original `Cancel` fires during a membership event, the typed outcome identifies the membership phase and original cause. | Test |
| FR-486-AC-7 | When the conversion bound is reached, or the original `Cancel` fires during a conversion event, the typed outcome identifies the conversion phase and original cause, not membership or an evaluated `FunctionCall`. | Test |

## Dependencies

- [FSV FR-109](ix://agent-ix/filament-semantic-value/FR-109) owns supplied membership, its budget, and the evaluator-side allocation formerly in AC-6 and AC-8.
- [FSV FR-122](ix://agent-ix/filament-semantic-value/FR-122) owns bounded helper invocation, typed projection, and the direct-caller missing-bound behavior in AC-3; the FSL default in this requirement does not change that owner boundary.
- [filament-exact FR-372](ix://agent-ix/filament-exact/FR-372) and [FR-380](ix://agent-ix/filament-exact/FR-380) own exact-helper semantics and the shared-helper allocation formerly in their AC-5 and AC-6.
- [FSpec FR-323](ix://agent-ix/filament-specification/FR-323) publishes the 4096-bit omitted-bound default used by the FSL caller.
- [IR-878](https://linear.app/agent-ix/issue/IR-878) tracks this owner allocation.

## Status

PLANNED: the evaluator and caller test PRs are pending.

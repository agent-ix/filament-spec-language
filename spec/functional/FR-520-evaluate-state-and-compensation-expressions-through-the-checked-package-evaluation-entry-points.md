---
id: FR-520
title: "Evaluate state and compensation expressions through checked-package entry points"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-004
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-390
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-381
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-383
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-107
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-049
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-499
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-500
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-531
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-533
    type: references
---
# FR-520: Evaluate state and compensation expressions through checked-package entry points

## Description

filament-protocol's compensation engine and assessment evaluate authored
expressions through the checked-package v2 entry points
`CheckedPackageEvaluation::call`, `evaluate` and `evaluate_protocol_slot`
(FR-390). These replace the retired state evaluation interface. FSL owns expression evaluation;
filament-protocol owns registration, ordering, attempts, retry bounds and
recovery decisions. FSL SHALL NOT coerce an undefined, refused, stopped or
unavailable result to a Boolean, and the engine SHALL NOT do so either.

## Semantic authority and boundary

FSL evaluates expressions over checked package values and admitted protocol
supplies. The engine builds the supply from its observation views. The
artifact-graph path and its `UnpublishedArtifact` refusal remain retired
(FR-049); no evaluation call names an artifact graph.

## Inputs

A `CheckedPackageEvaluation` over a checked package read with
`read_checked_package` (the retained `V2Read` view, FR-390), a `ProtocolSlot`,
a `ProtocolSupply`, and the execution context, including configured value,
storage, search and deadline bounds and cancellation.

## Outputs

`Result<ProtocolSlotEvaluation, CallFailure>` (FR-390), preserving completed,
undefined, refused, stopped, unavailable and fault outcomes as distinct cases.

## Behavior

### Outcome map

| Retired outcome | Successor |
| --- | --- |
| Guard, retry relation or recovery predicate evaluated true | `Evaluated(Completed(true))` |
| `GuardFalse`, `RetryNotAuthorized` | `Evaluated(Completed(false))` for the corresponding slot |
| Missing evidence or unavailable source | `ProtocolSlotEvaluation::Unavailable` or `Evaluated(Undefined)` with its cause |
| Source/admission failure | `CallFailure::Admission` with its typed record or `Evaluated(Refused)` |
| Unsupported family construct | `Evaluated` with the family's typed unsupported result |
| Value or search bound reached, deadline or cancellation | A stopped/incomplete result preserving the stop cause and position; never a verdict |
| `UnpublishedArtifact` or artifact-graph refusal | Retired: no successor, and no call names an artifact |
| `StateView` | `ProtocolSupply { binders, observation }`; references and populations use `ObservationAdmission` and `ProtocolReferenceOccurrence` |
| Registration and activation captures | `registration_captures` and `activation_captures` slots, one call each |

### Compensation behavior

- Registration captures are pure functions of their supplies: equal supplies
  produce equal values.
- Retry relations return the authored Boolean result. The engine enforces
  `attempts maximum` as a discrete attempt count.
- Recovery succeeds only when the exact authored relation, captured target
  and achieved state match. A successful compensating operation alone is not
  evidence of recovery.
- Missing or incomplete population evidence, missing target or achieved
  state, and unavailable binders never produce `Completed(true)`.
- The evaluation entry points perform no network, storage or business
  operation I/O.

### Consumer entry

filament-protocol holds a `CheckedPackageV2` and no source package. It evaluates
slots through `BarePackage` (FR-531), using the package's own nodes, identity
rows and admitted dependency closure. The outcome map and criteria apply
equally to in-process and reader-backed packages. Their completed semantics
and deterministic value-limit and search-limit outcomes agree. Deadline and
cancellation stops are not required to occur at the same operation.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-520-AC-1 | Each outcome-map row is exercised for true and false guard, retry and recovery expressions; unavailable binder; wrong value type; unsupported construct; and value, search, deadline and cancellation stops. Each result preserves its typed category and never converts a non-completed result to a Boolean. | Test (TC-1315) |
| FR-520-AC-2 | Equal supplies to the registration capture produce equal captured values; retry and recovery calls use the captured value and return the authored result. | Test (TC-1315) |
| FR-520-AC-3 | With target 10 and receipts `[3, 4]`, `Partial` recovery is true and `Full` false; with `[4, 6]`, `Full` is true and `Partial` false; empty, over-target and mismatched receipts do not establish recovery. Arithmetic is exact. | Test (TC-1315) |
| FR-520-AC-4 | `retry.relation` returns only its authored Boolean; the engine's bound of `n` permits at most `n` attempts and counts the initial attempt. | Test (TC-1315) |
| FR-520-AC-5 | Changing the relation, captured target or achieved state changes a recovery result from true to false. A successful compensating-operation record or `successful` attempt alone never returns true. | Test (TC-1315) |
| FR-520-AC-6 | Incomplete population evidence, missing target/achieved state and unavailable binders return admission, unavailable, undefined or stopped results as specified, never `Completed(true)`. | Test (TC-1315) |
| FR-520-AC-7 | In-process and reader-backed packages return equal completed semantics and equal deterministic value/search-limit stops for the same slot inputs and bounds. | Test (TC-1315) |
| FR-520-AC-8 | `evaluate_protocol_slot` performs no network, storage or business-operation I/O. | Test (TC-1315) |
| FR-520-AC-10 | `ProtocolSlotEvaluation` and `Evaluation` have no `as_bool` method or `Into<bool>` conversion. | Test (TC-1315) |
| FR-520-AC-11 | No evaluation crate converts a non-completed result to Boolean with `unwrap_or(false)`. | Inspection (TC-1315) |

## Dependencies

- **Upstream:** FR-390, FR-255, FR-383-AC-8, FR-519 and FR-517.
- **Downstream:** filament-protocol's compensation graph, its tc_003 tests,
  and its v2 state support; those retain engine-owned assertions and use the
  typed outcome map above.

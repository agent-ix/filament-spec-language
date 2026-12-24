---
id: FR-276
title: "Cancel a lifecycle operation at explicit poll checkpoints"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/ADR-029
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-275
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-285
    type: references
  - target: "ix://agent-ix/filament-specification/FR-300"
    type: depends_on
---
# FR-276: Cancel a lifecycle operation at explicit poll checkpoints

## Description

`Cancel` is a cloneable handle the caller owns (ADR-029 LC-3). Every FSL
lifecycle operation (FR-275) SHALL poll it at its defined cancellation
checkpoints, independently of value, storage, search or stage counters. A cancellation
carries a `CancelCause`: `Requested`, when the caller asks for it, or
`Deadline`, when the frontend that owns the timer reaches its deadline. The
library reads no clock.

`StageFailure` gains the variant `Cancelled(CancelCause)` and `CallFailure`
gains the variant `Cancelled(CancelCause)` (ADR-029 Amendments, ADR-013 T-4).

## Inputs

`&Cancel`, passed to every operation. Any clone of the handle can cancel it,
from any thread, with either cause.

## Outputs

- `StageFailure::Cancelled(CancelCause)` from a cancelled operation that
  returns `Staged`.
- `CallFailure::Cancelled(CancelCause)` from a cancelled `execute`.
- Inside `analyze`, each item still open when the handle is cancelled settles
  FR-331 `incomplete` with the cancellation cause kept (ADR-013 O-16); items
  already settled keep their records.

Every cancelled outcome is O-16 category incomplete, which exits 22
(FR-285).

## Behavior

- Each lifecycle operation shall check the `Cancel` handle at its defined
  cancellation checkpoints.
- When the handle is cancelled, each lifecycle operation shall stop at its
  next checkpoint and return its cancelled failure with the handle's
  `CancelCause`.
- When an operation other than `analyze` is called with a handle that is
  already cancelled, the operation shall return its cancelled failure before
  producing output.
- When `analyze` is called over a decoded request with a handle that is already
  cancelled, the operation shall settle every item of the request `incomplete`
  with the cancellation cause and shall run no engine.
- When cancellation is observed during evaluation, the evaluator and the
  lifecycle operation shall preserve the same cancellation cause. They shall
  return no value or partial artifact.
- When an operation is cancelled, the operation shall return no output
  artifact and no partial artifact.
- When the handle is cancelled during `analyze`, the operation shall settle
  each open item `incomplete` with the cancellation cause, and shall keep
  each item already settled.
- No FSL library operation shall read a clock to decide a deadline; the
  frontend that owns the timer cancels with cause `Deadline`.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-276-AC-1 | Each of `parse`, `select`, `check`, `package`, `monitor`, `replay`, `inspect` and `render`, called over its FR-275-AC-1 input with a handle already cancelled with `Requested`, returns `StageFailure::Cancelled(Requested)` and no output before performing operation work; `execute` returns `CallFailure::Cancelled(Requested)`; `analyze` over a decoded request returns one record per item, each `incomplete` with cause cancelled, and runs no engine. | Test (TC-757) |
| FR-276-AC-2 | A `check` over a generated source of 200,000 declarations is paused at a defined cancellation checkpoint. Cancelling with `Deadline` from a second thread and releasing the checkpoint returns `StageFailure::Cancelled(Deadline)` and no `CheckedPackage`; cancellation is observed directly at that checkpoint. | Test (TC-757) |
| FR-276-AC-3 | An `execute` evaluation paused at a defined cancellation checkpoint is cancelled from a second thread with `Requested`, then resumed. It returns `CallFailure::Cancelled(Requested)` and no value. | Test (TC-757) |
| FR-276-AC-4 | An `analyze` request of two items, where the test engine settles the first and then blocks on the second until the handle is cancelled, returns the first item's record unchanged and the second settled `incomplete` with cause cancelled. | Test (TC-757) |
| FR-276-AC-5 | The category of `StageFailure::Cancelled` of each cause and of `CallFailure::Cancelled` is incomplete, and its exit code is 22. | Test (TC-757) |
| FR-276-AC-6 | `call` of FR-262-AC-1's `count` with `3`, using a handle already cancelled with `Requested`, returns an evaluation stopped for cancellation with the common cancellation cause and no value; `execute` of the same function with the same handle returns `CallFailure::Cancelled(Requested)` and no value. | Test (TC-757) |
| FR-276-AC-7 | For each lifecycle operation listed in FR-276-AC-1, cancellation at its defined poll checkpoint returns the operation's cancelled failure carrying the exact cause installed on the handle, or for `analyze` settles each open item `incomplete` with that cause; no partial output artifact is returned. | Test (TC-757) |

## Dependencies

- ADR-029 LC-3: the handle, the causes and the polling rule.
- ADR-013 T-4 and O-16: the failure types and the incomplete category.
- [FR-275](FR-275-take-a-typed-request-limits-and-cancel-on-every-lifecycle-operation.md): the operations.
- [FR-285](FR-285-map-every-outcome-category-to-one-exit-code.md): the exit code.
- FSpec FR-300: cancellation on every request.

## References

- QSL-390 (ARCH-50), QSL-393 (V1-A06).
- FSpec FR-300 (STD-141): the FSpec half.

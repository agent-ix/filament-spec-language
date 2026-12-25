---
id: TC-757
title: "A cancelled operation stops at a poll checkpoint and emits nothing"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-276
    type: verifies
---
# TC-757: A cancelled operation stops at a poll checkpoint and emits nothing

## Description

Verify `Cancel`: a pre-cancelled handle, a cancellation from another thread during `check` and `execute`, a cancellation inside a two-item `analyze`, the category of every cancelled failure, and the evaluator result beneath a cancelled `execute`.

Scope: FR-093-AC-26 and FR-276-AC-1 to FR-276-AC-7.

## Test Procedure

1. Call each lifecycle operation over its TC-755 input with a handle cancelled with `Requested` before the call.
2. Generate a source of 200,000 declarations. Pause `check` at a defined cancellation checkpoint; cancel a clone of the handle with `Deadline` from a second thread, then release the checkpoint.
3. Pause `execute` at a defined evaluator cancellation checkpoint; cancel the handle with `Requested` from a second thread, then release the checkpoint.
4. Run `analyze` over two items with a test engine that settles the first and blocks on the second until the handle is cancelled; cancel it.
5. Map `StageFailure::Cancelled(Requested)`, `StageFailure::Cancelled(Deadline)` and `CallFailure::Cancelled(Requested)` through FR-285.
6. Cancel a handle with `Requested`, then `call` FR-262-AC-1's `count` with `3` over it; then `execute` the same function with the same handle.
7. Run FR-093-AC-26's Union text-leaf walk through `check_with_cancel` with
   cancellation delivered at a defined poll checkpoint; repeat without
   cancellation using a stage work budget one unit below the required work.

Tag the tests `#[trace("TC-757", "<AC id>")]`; tag step 7 with `FR-093-AC-26` and `FR-276-AC-7`.

## Expected Results

- Step 1: each `Staged` operation other than `analyze` returns `StageFailure::Cancelled(Requested)` with no output; `execute` returns `CallFailure::Cancelled(Requested)`; `analyze` returns one `incomplete` record per item with cause cancelled.
- Step 2: `check` returns `StageFailure::Cancelled(Deadline)` and no `CheckedPackage`; cancellation is observed at the defined poll checkpoint.
- Step 3: `execute` returns `CallFailure::Cancelled(Requested)` and no value.
- Step 4: the first record is unchanged; the second is `incomplete` with cause cancelled.
- Step 5: each has category incomplete and exit code 22.
- Step 6: `call` returns an evaluation stopped for cancellation with the original cause and no value; `execute` returns `CallFailure::Cancelled(Requested)` and no value.
- Step 7: cancellation preserves `Requested`, while the limited walk returns
  `stage_limit_exceeded`/`work-budget-exceeded` with its configured bound and
  actual count; neither returns a checked package or partial artifact.

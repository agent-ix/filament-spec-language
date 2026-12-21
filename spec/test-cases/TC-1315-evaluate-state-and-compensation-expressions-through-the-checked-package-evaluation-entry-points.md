---
id: TC-1315
title: "Evaluate state and compensation expressions through checked-package entry points"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-520
    type: verifies
---
# TC-1315: Evaluate state and compensation expressions through checked-package entry points

## Description

Verify that state and compensation expressions preserve typed results,
bounded stops and registration captures through checked-package entry points.

## Test Procedure

1. Over recipe R, evaluate true and false `trigger.guard`, `retry.relation`
   and `recovery.predicate` expressions. Also supply an unavailable binder,
   wrong value type, unsupported construct, and a case reaching each value,
   search, deadline and cancellation stop.
2. Evaluate `Full`'s registration capture twice from an equal payment supply;
   then use the captured value in retry and recovery calls with a changed
   payment record.
3. Evaluate `Partial` and `Full` recovery with target 10 and receipts
   `[3, 4]`, `[4, 6]`, `[]`, `[5, 6]`, and `[3, 5]`.
4. Exercise retry bounds of 1 and 2 attempts, including the initial attempt.
5. Vary the recovery relation, target and achieved state independently.
6. Supply incomplete population evidence, missing target/achieved state and
   unavailable binders.
7. Run each slot against both the in-process checked package and the
   reader-backed package with identical inputs and bounds.
8. Run the entry point with network, storage and business-operation I/O
   denied. Inspect the outcome types and evaluation source for Boolean
   coercions.

## Expected Results

- Each evaluation preserves its typed completed, undefined, refused,
  unavailable, stopped or fault result; no non-completed result becomes a
  Boolean verdict.
- Equal registration supplies produce the same captured value. Later retry
  and recovery calls use that captured value rather than a changed source
  record.
- `Partial` is true only for `[3, 4]`; `Full` is true only for `[4, 6]`.
  Empty, over-target and mismatched receipts do not establish recovery.
- The engine counts the initial attempt toward the authored attempt maximum.
- Changing relation, target or achieved state independently changes a true
  result to false. A successful operation record alone never proves recovery.
- Incomplete evidence and unavailable binders never produce
  `Completed(true)`.
- In-process and reader-backed routes agree on completed semantics and
  deterministic value/search-limit outcomes. Deadline/cancellation may stop
  at different positions.
- The entry point performs no external I/O and exposes no `as_bool` or
  `Into<bool>` coercion. Source inspection finds no `unwrap_or(false)` on an
  evaluation result.

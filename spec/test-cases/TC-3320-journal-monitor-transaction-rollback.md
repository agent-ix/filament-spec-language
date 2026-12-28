---
id: TC-3320
title: "Journal monitor transactions across clause updates"
type: TC
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-643-AC-29, type: verifies }
---
# TC-3320: Journal monitor transactions across clause updates

## Description

Check the monitor's all-clause transaction when a progress tracker appends,
reorders, and removes retained rows before another clause refuses or the call
is cancelled. Compare the exact serialized session and all later output with
an uninterrupted control.

## Test Procedure

1. Open two progress-carrying clauses over one source. Give the first a
   timestamped finite window with equal-stamp ties and a late arrival. Advance
   it until its `ClauseProgress` has an already-fixed prefix and a pending
   suffix. Keep the second clause pending.
2. Save checkpoint bytes and the next accepted position. On `assert_progress`,
   let the first clause sort its pending suffix and remove the covered prefix,
   then force the second clause to refuse. Assert that the call returns the
   same refusal as the exact route, and that checkpoint bytes are identical to
   the saved bytes. Retry the same assertion without the fault and compare
   events, first witness, settlements, ledger and final checkpoint with a
   control session that never attempted the refused call.
3. Repeat with a checkpoint callback that cancels after the first clause has
   appended an observation and changed progress. Assert that the call is
   cancelled, checkpoint bytes and call count are unchanged, and the next
   accepted observation and finish equal the uninterrupted control.
4. Exercise the shared vector journal with an append, replacement, stable sort
   and removal in one transaction. Roll it back and compare every row with the
   original vector. Repeat with commit and verify the edited rows remain.
5. Run the successful paths with tied stamps, a late arrival, an explicit
   missing value, one correction chain and at least one breach. Compare the
   complete event sequence and first witness with the batch monitor.

## Expected Results

Refusal and cancellation leave every slot and the session checkpoint at its
pre-call state, including the progress base, fixed prefix, retained rows,
settlement, usage, ledger and counted-call state. The subsequent accepted call
has the same output as the uninterrupted session. Committed events, first
witnesses, settlements and final result match the batch monitor. Journal
rollback restores all edited vector rows, while commit keeps them.

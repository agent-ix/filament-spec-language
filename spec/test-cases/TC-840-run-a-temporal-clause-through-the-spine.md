---
id: TC-840
title: "run_clause runs a selected temporal clause over a supplied trace"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-330
    type: verifies
---
# TC-840: run_clause runs a selected temporal clause over a supplied trace

## Description

Verify the `Temporal` selection of `run_clause` from source: selection,
admission, evaluation dispatch by profile and trace shape, categories, exit
codes.

Scope: FR-330-AC-1 to FR-330-AC-4, FR-330-AC-12 to FR-330-AC-17 and
FR-330-AC-19. TC-1160 verifies FR-330-AC-21.

## Test Procedure

Use a `Counter` unit with clauses `Bounded` (`eventually[0,1] holds(c.value
= 2)`, event-position false-extension) and `Reaches` (`eventually
holds(c.value = 2)`, infinite-trace), and snapshots with `c.value` 0, 1, 2.

1. Run `Bounded` over the `Finite` trace 0, 1, 2.
2. Run `Reaches` over that `Finite` trace, over `Lasso` loop 0, 1 and over
   `Lasso` loop 0, 1, 2.
3. Run a selection naming `Absent`; `Bounded` over a `Lasso`; `Reaches` with
   `over` key `ghost`; `Reaches` over a `Lasso` with an empty loop.
4. Run `Reaches` over `Lasso` loop 0, 1, 2 with
   `temporal_evidence.evaluation_steps` set to zero; run
   every request of steps 1 to 3 twice.

5. Run FR-330-AC-13 and FR-330-AC-14's clauses and read the `decisive` of each, then read the `decisive` of step 1's violation, of `always holds(c.value <= 1)` `on origin`, of the `forall` clause over `items` 1, 2, 3 at positions 0 and 1 and 3, 0, 5 at position 2, and of a pending, a successful and an `Undefined` report.

6. From source, run FR-327-AC-7's `always[0,2] A` `on origin` over the
   non-model `Counter` trace subject with `level` samples 0, 1, 2. Run
   `always[0,0] B` `on origin` over the same subject, where `B` is
   `count where holds(c.level > 9) over past[0,0] min_count 0 >= 1`. Then
   submit an empty sample sequence, a non-conforming record sample, a clause
   whose declared record subject differs from the supplied subject, and a
   model-subject clause without aggregate terms to this route. Run the original `run_clause`
   `Temporal` request from step 1 as a compatibility control.

7. Run AC-16's `Model` trace through source and checked-package execution.
   Compare the carried counterexamples with the actual states and transition
   identities reconstructed by model replay, including the typed `over`
   reference and fairness. Repeat with an `on each` clause whose first
   failing activation is after position 0, and with a terminal initial state,
   no prefix steps and a one-step terminal-stutter loop. For the terminal
   case, supply a different syntactically valid key on the request stutter;
   if admission accepts it without validating that key, check that the
   output uses the actual replayed terminal key.
8. Run a model trace whose atom evaluates undefined at a reconstructed state.
   Check the cause, position, exit and the carried counterexample's finite
   model prefix and failing state key; repeat through source and
   checked-package execution. Retain steps 1 and
   6 and FR-330-AC-18 as snapshot and record-sample controls.

Tag the tests `#[trace("TC-840", "FR-330-AC-n")]`.

## Expected Results

- Step 1: stage `evaluate`, `violation`, position 0, exit 10.
- Step 2: `success` with `truth` `true`, exit 0 (a good prefix); `violation` at 0; `success`,
  exit 0.
- Step 3: `select` `missing_declaration`/`missing-name`; `admit`
  `invalid_runtime_input`/`invalid-value`; `admit`
  `invalid_runtime_input`/`wrong-role-mapping`; `evaluate` `refusal`
  `invalid_runtime_input`/`invalid-value`.
- Step 4: incomplete with the common `StopRecord` (`search-limit`,
  `temporal_evidence.evaluation_steps`, bound 0, needed 1), exit 22; equal
  reports on each repeat.
- Step 5: step 1's `decisive` has `position` 0, no quantifier or index, element `false` and the root value path; the `always` clause's has `position` 2 with the violation at position 0; the `forall` clause's has `position` 2 and the `forall` occurrence key, element 0, index 1 and the value path to `items`; the pending, successful and `Undefined` reports carry none.
- Step 5 (FR-330-AC-13 to AC-16; `always[0,3]` has no `decisive`, `until[1,2]` and the `Model` run have `position` 2): `decisive.position` 1 for the implication, 2 for the `until`, 2 for the lasso and the `Progressed` run; no `decisive` for the `once[1,1]` clause, the negated atom and the `Timestamped` run.
- Step 6: `always[0,2] A` reports category `undefined`, exit 10,
  `InsufficientData{where: 2, atom: A, count: 0, min_count: 1}`, no `truth`
  and no counterexample. `always[0,0] B` reports `violation` at position 0
  with a `decisive` naming `B`'s aggregate occurrence at sample position 0.
  Each malformed/mismatched subject request refuses at stage `admit` before
  evaluating a formula. The compatibility control returns the same report
  as it did before this route was added.
- Step 7: both routes report a violation with equal model-arm witnesses,
  initial index 0 and non-null actual typed binding, the validated taken
  steps and original loop boundary. `trace_position` equals the failing
  activation, while `decisive.position` remains the decisive atom's position.
  The later activation keeps its nonzero position. The terminal initial case
  carries one stutter step with the actual initial state's canonical key,
  including when a supplied unchecked stutter key differs. No reconstructed
  state receives an invented document identity.
- Step 8: cause, position and exit 10 survive without an observed witness.
  The carried undefined witness uses `trace: "model"`, the actual prefix
  reaching the failing state, an empty loop and `where.state_key` of that
  state with its recorded locus and cause. Snapshot and record-sample
  controls keep their existing observed-arm forms and outcomes.

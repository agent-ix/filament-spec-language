---
id: TC-1418
title: "A directly solved assignment keeps the successors and counts its candidates"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: verifies
---
# TC-1418: A directly solved assignment keeps the successors and counts its candidates

## Description

Verify that an eligible deterministic assignment generates and counts only
the candidates its solved value admits, keeps the successor set, candidate
order, findings and stops of the enumeration, and that every ineligible form
enumerates. Scope: FR-120-AC-29 to FR-120-AC-33 and FR-120-AC-43.

## Test Procedure

Steps 1 to 4 are integration tests in `fsl-eval/tests/it/` through
`ModelSystem::new` and `explore_model`, over TC-471's compile path and the
`Cell` fixture of FR-120-AC-29 (`a`, `b: Int[0, 99]`), each case a model with its one operation, because the budget counts a whole expansion. The charge of an
expansion is read as the smallest `max_candidates` under which it
completes, found by bisection; no counter is exposed. Step 5 is the
`fsl-bench` smallest-size test of the `mc/frame_candidates` axis, which
QSL-1906 creates; it cannot run before that ticket lands, and steps 1 to 4
do not depend on it.

1. `swap()` from `a` 3, `b` 5; read the successors and the charge.
2. `step()` with `post A { self.a = pre(self.a) + 1 }` and with the
   reference clause `(self.a = pre(self.a) + 1) = true`: compare the successor sets of state
   keys, effects and findings, read both charges, explore both to depth 3,
   and run both with `max_candidates` 300.
3. Each ineligible form of FR-120-AC-31, including the `deletes` frame, with
   `max_candidates` 1,000; then the out-of-domain value case; then
   `post A { self.a = pre(self.b) }` with `post C { self.b > 0 }` and with
   `post C { self.b * 1 > 0 }`, reading each charge and comparing each
   successor set with the enumeration's.
4. `self.a = pre(self.succ())` from `a` 3, `b` 5, where the query `succ()`'s
   precondition `self.b != 5` is false, and the zero candidate-visit bound
   case, each against its `(...) = true` reference form.
5. The `mc/frame_candidates` axis's smallest-size test over both forms.
6. FR-120-AC-43: the `fsl-eval` lib test
   `the_solver_evaluation_is_charged_to_the_shared_evaluation_meter` (the
   solver's evaluation is charged to the shared evaluation meter, and to a fresh
   one when none is shared), and the `tests/it` plan test
   `a_decimal_charge_past_the_field_type_has_no_successor_and_no_finding` over
   the o2 `Battery` with only `charge` available and the goal `hour` 1: from
   `soc` 0.50 the plan is `charge`, from 0.90 the search is infeasible with
   no finding and no stop. The o2 plan of FSpec FR-810-AC-2 is checked by
   `plan_search_solves_a_decimal_assignment_to_a_field`.

Tag each test `#[trace("TC-1418", "FR-120-AC-n")]`.

## Expected Results

- Step 1: one successor (`a` 5, `b` 3); charge 2: it completes with 2 and
  stops with `MaxCandidates` with 1.
- Step 2: 100 successors equal as key sets to the reference form's, with
  equal identities, effects and findings; charges 101 and 10,001; equal
  explorations to depth 3; the solved form completes at 300 and the
  reference stops with `MaxCandidates`.
- Step 3: each ineligible form stops with `MaxCandidates`; the out-of-domain
  value gives no successor, no finding and charge 1.
- Step 4: each result equals its reference form's: the `ContractUndetermined`
  finding with the same candidate-visit count, and the search-limit stop with
  its setting and position.
- Step 5: charges 2 and 101 solved, 10,001 enumerated for each, and equal
  successor sets; no timing is asserted.
- Step 6: one successor (0.75) from 0.50; no successor and no finding from
  0.90, the expansion not stopped; the o2 plan of FSpec FR-810-AC-2 is unchanged.

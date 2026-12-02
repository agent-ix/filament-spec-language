---
id: TC-554
title: "An undefined mapping row or history update refutes a refinement and replays"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-138
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-141
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-142
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-145
    type: verifies
---
# TC-554: An undefined mapping row or history update refutes a refinement and replays

## Description

Verify that a history update that evaluates undefined refutes the
refinement with an `UndefinedEvaluation` counterexample ending at that
step, that an update whose value leaves its declared type stays
`MappingUndetermined`, and that replay reproduces the undefined value; and
that a contract conjunction with no value refutes the refinement, while a
refused one leaves it undecided.
TC-555 covers refused and incomplete rows and arguments.

Scope: FR-138-AC-5, FR-141-AC-6, FR-142-AC-8, FR-142-AC-9, FR-145-AC-5.

## Test Procedure

Fixture: FR-138's `RegisterHistory` with the `inv` update `(1 mod x) + 1`, and its
variant with the `writes` update; and, for step 5, FR-142-AC-9's `Counter`
refinement with `q(x) = 6 mod x` and `r(x) = convert<Int[0, 1]>(x)`.

1. Run `step_history` along `write(r, 1)` and along `write(r, 0)`.
2. Run `check_step` on `write(r, 0)` from the initial state; then, over the
   `writes` variant, on the second `write(r, 0)`.
3. Run `check_refinement` on both variants.
4. Replay the `inv` counterexample, then the same payload with its cause
   changed to `precondition-false`.
5. Run `check_refinement` over `Counter` with the concrete `peek`
   precondition `q(2 - self.value) >= 0`, then with the abstract `inc`
   precondition `q(1 - self.value) >= 0`; then with the refused preconditions
   `r(self.value) >= 0` on `peek` and `r(2 * self.value) >= 0` on `inc`.

Tag the tests `#[trace("TC-554", "<AC id>")]`.

## Expected Results

- Step 1: `inv` 1; then `MappingFailure::Undefined` naming `inv`, `r`, the
  step and `division-by-zero`, with the post-state still the concrete
  successor.
- Step 2: `Undefined` at position 1 naming the `inv` update and `r`; then
  `Undetermined(MappingUndetermined)`.
- Step 3: `Violated`, prefix `write(r, 0)`, `RefinementFailure::Undefined{position: 1, row: inv}`, `kind: UndefinedEvaluation`;
  `Undecided(MappingUndetermined)` for the `writes` variant.
- Step 4: `reproduced-with-evaluated-witness`; then `inconclusive`,
  `ReplayParity`.
- Step 5: for each undefined precondition, `Violated` with
  `kind: UndefinedEvaluation` and `RefinementFailure::UndefinedContract`
  naming the position and clause; for each refused one,
  `Undecided(UndecidedSuccessor)`.

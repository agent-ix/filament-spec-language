---
id: TC-555
title: "Mapping values stop at size bounds, undefined and undetermined outcomes keep their semantics, and reads are ordered"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-140
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-141
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-144
    type: verifies
---
# TC-555: Mapping values stop at size bounds, undefined and undetermined outcomes keep their semantics, and reads are ordered

## Description

Verify named value-bound stops in field rows, step-row arguments and abstract
operations; preserve undefined, refused and fault outcomes; and verify the
order of a step's reads. A reached bound produces the common `LimitReached`
stop without a partial state. Undefined mapping and argument values retain
their refinement counterexamples; refusals and unmapped values remain
undetermined.

Scope: FR-140-AC-5, FR-141-AC-7 to FR-141-AC-10, FR-144-AC-6.

## Test Procedure

Fixture: FR-139's `RingIsQueue`, and its variant with the function `g` and
the row `put -> enq(self.ring, g(self.index))` of FR-141-AC-7.

1. Run `map_state` at `head = 1`, `size = 2` with `value.integer_bits=0`.
2. Over the variant, run `check_step` on `put(1)` with receiver `s0` from the
   empty queue with `value.integer_bits=0` for its argument `self.ring`.
3. Settle the refinement item for step 1's run and for the variant, the
   variant after FR-145 replay. Then check FR-142-AC-9's `Counter` refinement
   whose concrete `peek` precondition `q(2 - self.value) >= 0` (`PeekPre`,
   `q(x) = 6 mod x`) has no value at a reachable state, and settle its item.
4. Inject a fault into `check_step`'s mapping, and pass it a swapped system.
5. Over `HeavyEnq` (FR-141-AC-9) with `value.integer_bits=8`, run `check_step` on `put(1)`, run FR-142's check, and settle the item; then repeat `check_step` with the row of FR-141-AC-7 and receiver `s0`, with `g` reaching a value bound, with an undefined post-state row `P`, and with a mapping fault injected into `P`.
6. Over `Reads` (FR-141-AC-10), run `check_step` for each choice of the receiver, arguments, post-history update and post-state row it lists, and once with a swapped system.

Tag the tests `#[trace("TC-555", "<AC id>")]`.

## Expected Results

- Step 1: a stop with the common `StopRecord` naming `value.integer_bits`
  and bound 0; no partial state.
- Step 2: the `g(0)` route is `Undefined` naming the argument, cause
  `division-by-zero`, and the engine's counterexample carries
  `RefinementFailure::Undefined{position: 1, row: put}`; the value-bound
  route returns `Stopped` with the common `StopRecord` naming
  `value.integer_bits` and bound 0, with no partial state.
- Step 3: `inconclusive`, `unsettled`, `Inconclusive(MappingUndetermined)`;
  `refuted`, `decisive-counterexample`, cause `UndefinedEvaluation`; for
  `PeekPre`, `refuted`, `decisive-counterexample`, cause
  `UndefinedEvaluation`, and only after FR-145 replay reproduces the undefined
  contract at the same position and clause.
- Step 4: `StepVerdict::Fault` for each; the item settles `failed`.
- Step 5: `Stopped` with the common `StopRecord` naming `value.integer_bits`
  and bound 8 at the abstract operation; FR-142 and settlement preserve the
  same stop and report `resource-incomplete`, never `TerminalValue::Failed`;
  `g(0)` remains `Undefined`, a reached value bound in `g` stops with the
  common record, undefined `P` is reported before abstract-operation
  evaluation, and the injected mapping fault returns `Fault`.
- Step 6: the verdicts of FR-141-AC-10, including the order between read groups (`R` before `A1`, `A1` before `P`, `A1` before `H`, `H` before `P`), the swapped system returning `Fault`.

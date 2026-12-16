---
id: TC-547
title: "The refinement product proves, refutes, leaves undetermined and stops the safety half"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-142
    type: verifies
---
# TC-547: The refinement product proves, refutes, leaves undetermined and stops the safety half

## Description

Verify `check_refinement`'s first phase over each fixture: exhaustive proof,
the canonical failing prefix with its `RefinementFailure`,
`MappingUndetermined`, limits and determinism.

Scope: FR-142-AC-1 to FR-142-AC-7.

## Test Procedure

Fixtures: `CasRefinesCounter`, the lost-update model and its `any` variant
(ADR-020 §8); `RegisterHistory` (FR-138); `Coin` (FR-141-AC-4);
`RingIsQueue` (FR-139).

1. Check `CasRefinesCounter`.
2. Check the lost-update model and its variant with both commit rows `->
   any`.
3. Check the compare-and-set model with concrete initial `value` 1, and with
   `commitA -> stutter`.
4. Check `RegisterHistory`, its broken update and its `writes` variant from
   checked source and from an admitted package emitted from that source.
5. Check `Coin` with `side` hidden and with `side = self.face`.
6. Check `RingIsQueue`, the broken `take` and FR-140-AC-3's `only`.
7. Check `CasRefinesCounter` with `max_states` 5, `max_depth` 2 and an
   already-cancelled `Cancel` handle; run step 2's two requests twice. Check
   `RegisterHistory` on both routes with `max_states` 2 and `max_transitions` 1,
   then repeat with an already-cancelled handle.

Tag the tests `#[trace("TC-547", "FR-142-AC-n")]`.

## Expected Results

- Step 1: `Holds{Exhaustive}`, 28 product states.
- Step 2: `Violated`, prefix `beginA`, `beginB`, `commitA`, `commitB`,
  `AbstractStepRejected{position: 4, inc(c), Postcondition}`; `Violated`,
  six-step prefix, `NoAbstractMatch{position: 6}`, `value` 2 to 1.
- Step 3: `InitialNotAbstract{initial: 0}`, empty prefix;
  `StutterChanged{position: 2}`.
- Step 4: `Holds{Exhaustive}`, 4 product states;
  `AbstractStepRejected{position: 1, write(r, 1), Postcondition}`;
  `Undecided(MappingUndetermined)` naming `writes`. Both routes produce equal
  counts, counterexamples and certified product positions.
- Step 5: `Holds{Exhaustive}`; `AbstractStepRejected{position: 2, show(c),
  Frame{…}}`.
- Step 6: `Holds{Exhaustive}`; `AbstractStepRejected{…, deq(r),
  Postcondition}`; `Violated` with a prefix ending at the first state with
  `size >= 1`, `RefinementFailure::Undefined` naming row `items`, and
  `kind: UndefinedEvaluation` naming `items` and `r`.
- Step 7: `Stopped{ResourceExhausted, {MaxStates, 5}}`; `BoundReached{depth: 2}`;
  `Stopped{Cancelled, None}`; equal outcomes and byte-equal counterexamples.
  Both `RegisterHistory` routes report the first denied bound as
  `Stopped{ResourceExhausted, {MaxTransitions, 1}}` and report cancellation as
  `Stopped{Cancelled, None}`. Each pair has equal counts.

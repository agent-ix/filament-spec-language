---
id: TC-622
title: "ModelSystem gives actions, step probabilities and rewards, and reports NotMarkov"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-187
    type: verifies
---
# TC-622: ModelSystem gives actions, step probabilities and rewards, and reports NotMarkov

## Description

Verify FR-187's `actions` and `weighted_steps` on `Service` and `Link`, `NotMarkov` on the `Health` variants, the reward non-negativity check, support-graph equality and the undefined contract an undecided successor carries.

Scope: FR-187-AC-1 to FR-187-AC-4, FR-187-AC-7 and FR-187-AC-8.

## Test Procedure

Fixtures: `Service` (ADR-024 §7.2); the `Link` model and workload `Even` of FR-187-AC-2; the two `Health` variants of FR-187-AC-3; the `refund` model of FR-187-AC-4.

1. `weighted_steps` on `Service` (with `Phase` as `Int[0, 2]`) at `phase = 1, attempts = 0` and at `phase = 0` under `Steady`.
2. `weighted_steps` and `actions` on `Link` at its initial state under `Even`, and at a delivered state.
3. `weighted_steps` and `actions` on each `Health` variant at its initial state.
4. Admit the `refund` model; compare positive-probability transitions with FR-120's successors over every state of `Service`.

5. A counter model with `inc` below 3 and a model with two postconditions on `inc`, one with no value at the candidate 3 and one refused there (`Int[0, 2]` holds 3 out of range), under a workload weighting `inc`: `actions` and `weighted_steps` at the state with value 2, with the undefined clause named first and named second; and with the refused postcondition alone.

Tag the tests `#[trace("TC-622", "FR-187-AC-n")]`.

## Expected Results

- Step 1: six steps with the probabilities of FR-187-AC-1 summing to 1 and `duration = d`; one `request` step with probability 1.
- Step 2: `9/20`, `1/20`, `2/5`, `1/10`; two actions with draws summing to 1; the stutter step with probability 1.
- Step 3: `NotMarkov` with 2 post-states and an action whose draws carry two successors; `NotMarkov` with 0 post-states.
- Step 4: `invalid_probabilistic_model`/`negative-reward` naming the operation, `refund` and `n = 0`; equal sets.
- Step 5: both calls return an `UndecidedSuccessor` whose `undefined` names the undefined clause, no guarded transition and division by zero, in either name order; with the refused postcondition alone, `undefined` is `None`.

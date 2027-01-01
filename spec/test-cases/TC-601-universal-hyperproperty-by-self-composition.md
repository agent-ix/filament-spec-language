---
id: TC-601
title: "EN-1 checks a universal hyperproperty over the self-composition product"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-176
    type: verifies
---
# TC-601: EN-1 checks a universal hyperproperty over the self-composition product

## Description

Verify HP-2 checking on ADR-023 §8.1, without `match`, with a vacuous match, with per-variable fairness, with terminal stutter, the pre-check, an undefined `match`, and determinism.

Scope: FR-176-AC-1 to FR-176-AC-5 and FR-176-AC-9.

## Test Procedure

Fixtures: §8.1's vaults; the vault with `reset` (FR-176-AC-3); a subject where `a` can reach a terminal state; a subject that alone exceeds `max_states`; `NonInterference` over the secure vault with FR-176-AC-4's added `match` conjunct.

1. `NonInterference` over leaky and secure, no reduction.
2. The clause without `match` over secure; the vacuous `match`.
3. The one-variable liveness clause with and without `fair { weak V::Vault::reset }`; the stutter-matching two-variable clause.
4. The over-limit subject; the undefined-`match` model; step 1's leaky request twice.
5. FR-176-AC-5's guarded secure vault with the undefined body, then with `NonInterference`'s body; replay the first counterexample.
6. `qsl5087_shared_position_identity_keeps_ordered_hyper_remainder`: hold all product components fixed, then independently reorder distinct trace rows and the binding tuple, change the alias partition, change one per-trace property state, and change the joint automaton state.
7. Over a fair joint SCC whose first trace has a two-edge cycle and whose second trace has a one-edge self-loop, reconstruct the two-step joint lasso and inspect each per-trace path at the shared loop entry.

Tag the tests `#[trace("TC-601", "FR-176-AC-n")]`.

## Expected Results

- Step 1: 10 states, `Violated` with the §8.1 `Lockstep` shape; 8 states, `Holds{Exhaustive}`.
- Step 2: `Violated`; `Undecided(VacuousMatch)`.
- Step 3: `Holds` and `Violated` with a `step(1)` loop; `a`'s stutter pairs only with `b`'s stutter.
- Step 4: `Stopped(ResourceExhausted, MaxStates)` before the product; `Violated` with an `Undefined` counterexample (FSpec FR-400), a path for `a` and for `b` ending at the first joint step whose `a` step is `step(0)`, cause `division-by-zero`; byte-equal counterexamples.
- Step 5: an `Undefined` counterexample at `trace_position` 0 whose locus is the body atom, which replays to `reproduced-with-evaluated-witness`; then one at the same tuple whose locus is `G` with `b`'s transition, naming `b` only.
- Step 6: each changed ordered component or binding tuple is a distinct shared position; the unchanged complete tuple compares equal.
- Step 7: both paths replay with two steps; the first uses its two-edge cycle and the second repeats its one-edge self-loop twice. Both split at the shared joint loop entry.

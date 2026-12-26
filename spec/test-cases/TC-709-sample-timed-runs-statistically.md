---
id: TC-709
title: "Timed runs sample with exact rational delays, measure timed events and replay"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-254
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-204
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-193
    type: verifies
---
# TC-709: Timed runs sample with exact rational delays, measure timed events and replay

## Description

Verify timed statistical measurement, exact delays on the `2^-q` grid, witness replay with draw recomputation, latency measures, regeneration, the exact route and time windows.

Scope: FR-254-AC-1 to FR-254-AC-19, FR-193-AC-7 and FR-204-AC-27, FR-204-AC-28, FR-204-AC-36, FR-204-AC-37, FR-204-AC-39, FR-204-AC-40, FR-204-AC-54, FR-204-AC-55, FR-204-AC-56 and FR-204-AC-57.

## Test Procedure

Fixtures: the stochastic `Rpc` variant and its `uniform` reply variant; a model that never regenerates; the strict-guard variant; the variant with no `delay` declaration on `timeout`; the `Lock` model (FR-237-AC-6) and its variants.

1. Measure `RareLate` over both variants, twice with one seed.
2. Inspect sampled delays, replay a witness, change one delay and replay; repeat with `q` 8.
3. Measure the latency, run the regenerative method on the non-regenerating model, and request `exact` evidence over the strict-guard variant; measure `RareLate` over the free-`timeout` variant; measure `RareLate` with `max_sample_steps` 1.
4. Sample the stochastic `Lock` variant.
5. Measure the claims of FR-254-AC-5 to FR-254-AC-9 with Okamoto, `alpha 0.4, beta 0.4, indifference 0.05` (`N = 184`) and seed 7, over these fixtures (one object `c: Call` with `phase: Int[0, 2]`, initially 0; `send` moves `phase` 0 to 1; each claim over `(c: M::Call)` on origin): `Send`, dense, `send` `discrete { 2 ms: 1 }`, `reply` moving 1 to 2 with `discrete { 10 ms: 1 }`, weight 1 each, and its variant with `reply` `discrete { 1 ms: 1 }`; `Idle`, `Send` without `reply`, and its variant with `send` at 5 ms; `Tick`, `time tick` on an operation `tick` (pre and post `phase = 2`) with period 2 ms, no `delay` declaration, weight 1 on `send` and `tick`.
6. Keep a witness of a claim over a one-object model whose one operation delays by `uniform[0 ms, 4 ms]`, sampled at `q` 2 with seed 424242, and replay it from its recorded draws; change its recorded delay to `3 ms` and replay; replay it with seed 424243; repeat at `q` 0.
7. Keep a witness over a timed subject whose step races two identities, replay it from its recorded draws, then change one recorded delay, and separately one recorded choice index, and replay each. Replay a race tied across two taken steps. Also replay a three-identity tie with equal weights in which the first pick disables one of the two remaining identities, leaving only one eligible for the next pick (FSpec FR-420-AC-8).
8. Measure the claims of FR-254-AC-11, FR-254-AC-12 and FR-254-AC-13 with step 5's method, settings and seed over `Wake`: `time Wake dense unit ms;`, one object `c: Call { phase: Int[0, 1], x: Clock }`, initially `phase = 0` and `x = 0`, `x` never reset, no time invariant; `go` moves `phase` 0 to 1 with `discrete { 1 ms: 1 }`, weight 1; each claim over `(c: M::Call)` on origin unless it states `on each` (FSpec TC-374 ST-20, ST-21, ST-22). Inspect the end of any run of trace 0 the sampler records, and check that record.

   Check the FR-254-AC-11 and AC-12 claims from source, emit the unit's package and read it with the strict reader; emit variants with the parts and constraints written in another order and with `1000 ms` for `1 s`, and with another comparison and another bound; check the refused variants of FR-254-AC-15, AC-18 and AC-19 (a bit place, a case place and a tick model), including the mixed population-clock predicate's first-read locus and the admitted own-clock predicate with a data-only traversal; and analyze a clock-reading claim from the emitted package (FR-254-AC-14 to AC-16). Then emit the verification plans of a unit whose plan names a clock-reading claim, and run `analyze` naming one (FR-254-AC-17).

9. Decide the time-window claims of FR-204-AC-27 over `Send` with `reward cost on M::Call::send = 1;` and `reward cost on M::Call::reply = 3;`, and its variant with `reply` `discrete { 3 ms: 1 }`, with exact evidence, and measure the same claims as in step 5; then decide the claims of FR-204-AC-28, FR-204-AC-36 and FR-204-AC-37 over their variants, and the claims of FR-204-AC-39 under every scheduler. For each claim the table gives the exact result; a sampled estimate that disagrees with the exact value is a defect.

| Claim (each `on origin`, `over (c: M::Call)`) | Fixture | Exact |
| --- | --- | --- |
| `mean of (fraction holds(c.phase = 1) over [0 ms, 5 ms] weighted by cost) <= 0.25` | `Send` | `refuted`, 3/4 |
| the same `over [0 ms, 1 ms]` | `Send` | `proved`, 0 |
| the first claim | `reply` at 3 ms | `refuted`, 3/4 |
| `probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms <= 2]` | `Send` | `proved`, 1 |
| `probability >= 0.5 [accumulate cost from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms <= 4]` | `Send` | `proved`, 1 |
| `probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 11 ms <= 5]` | `Send` | `refuted`, 0 |
| `probability >= 0.5 [steps from holds(c.phase = 1) until holds(c.phase = 2) within 11 ms <= 5]` and its `accumulate cost` form | `Send` | `refuted`, 0 |
| the FR-204-AC-28, AC-36, AC-37 and AC-39 claims | their variants | as those criteria state |
| the FR-204-AC-57 claims | `Send`, `Fork`, `Choice`, and `Two` | as that criterion states |

Tag the tests `#[trace("TC-709", "FR-254-AC-n")]`, and step 7's `#[trace("TC-709", "FR-193-AC-7")]`. A step 8 test also carries the FSpec criterion it asserts, `#[trace("TC-709", "FR-254-AC-11", "FSpec-TC-374", "FSpec-FR-420-AC-20")]`, or the AC-12 and AC-21 pair, or the AC-13 and AC-22 pair. Step 9's tests carry `#[trace("TC-709", "FR-204-AC-27")]`, or AC-28, AC-36, AC-37 or AC-39; the AC-39 test also carries `FSpec-FR-421-AC-18`.

10. On `Send`, use one `M::Call` on-each instance, `send` at 2 ms with cost 1 and `reply` at 12 ms with cost 3, with the no-choice workload. Decide the three exact claims of FR-204-AC-57, each `on each (c: M::Call) when (c.phase = 1)`. The time window begins at the first activating position for the instance; the step leaving that position carries its reward even when it lands after the window horizon.

Also decide the `Fork` variant: one `M::Call` begins in phase 0; equally weighted workload operations `activate` and `skip` each take 1 ms, moving phase 0 to 1 and phase 0 to 2 respectively; `reply` moves phase 1 to 2 at 1 ms. The claim `probability >= 0.75 [steps from holds(c.phase = 1) until holds(c.phase = 2) within 10 ms <= 1]`, read `on each (c: M::Call) when (c.phase = 1)`, conditions on activation. The `skip` branch does not activate and must not contribute a zero to its value.

At the reset-process producer/checker unit boundary, use `Choice`: one shared pre-activation action selects between activation roots with post values 0 and 1, and a waiting self-loop makes improper waiting possible. Verify the minimum is 0 and the maximum is 1, and that each selected policy has a progress rank. This gives scheduler-choice evidence without widening the end-to-end timed-window route beyond FR-204-AC-37. Separately, serialize two `Send` roots with distinct `M::Call` identities and values 1/4 and 3/4; verify codec values stay associated with the matching identity, the checker root mapper preserves those values, and duplicate identities are rejected.

Also decide the `Two` variant with two `M::Call` instances: `c` begins at phase 0 with `late = false`, and `d` begins at phase 1 with `late = true`. Under the same no-choice `Send` workload, `c` activates after its `send` at 2 ms while `d` activates at the initial position. Decide `mean of (fraction holds(c.late = true) over [0 ms, 5 ms] weighted by cost) <= 0.9`, read `on each (c: M::Call) when (c.phase = 1)`. Verify the result is `refuted`, exact value 1, and the full analyze certificate has two distinct instance identities with conditional reset values 0 and 1 attached to the later and initial activation roots respectively.

| Claim | Exact |
| --- | --- |
| `mean of (fraction holds(c.phase = 1) over [0 ms, 5 ms] weighted by cost) <= 0.25` | `refuted`, 1 |
| `probability >= 0.5 [steps from holds(c.phase = 1) until holds(c.phase = 2) within 10 ms <= 1]` | `proved`, 1 |
| `probability >= 0.5 [accumulate cost from holds(c.phase = 1) until holds(c.phase = 2) within 10 ms <= 3]` | `proved`, 1 |
| `probability >= 0.75 [steps from holds(c.phase = 1) until holds(c.phase = 2) within 10 ms <= 1]` on `Fork` | `proved`, 1 conditional on activation (the activation probability is 1/2; the unactivated half is excluded) |
| weighted fraction of `late` over 5 ms on `Choice`, bound `>= 0.5` | `refuted`, minimum 0 |
| weighted fraction of `late` over 5 ms on `Choice`, bound `<= 0.5` | `refuted`, maximum 1 |
| `Two` with two `M::Call` instances | `refuted`, exact value 1; full analyze certificate preserves separate identities, activation positions, and conditional values 0 and 1 |

Step 10's end-to-end and reset-process tests carry `#[trace("TC-709", "FR-204-AC-57")]`.

## Expected Results

- Step 1: `measured`, `Rejected`, `q` 64 in the basis; `measured`, `Accepted`; equal verdicts.
- Step 2: exact rationals; replay and draw recomputation succeed; recomputation fails; basis records 8 and delays lie on the grid's rounded images.
- Step 3: per-sample time-stamp differences; `incomplete`, `limit-reached` naming `statistical.max_cycle_steps`; `unsupported`; `unsupported`, `NotStochastic` naming the state after `send` and `timeout`; `Incomplete(LimitReached{limit, value, setting})` naming `max_sample_steps` and 1.
- Step 4: the `eventually` claim has estimate 1 and settles `Rejected`; the mean of the fraction counts the locked run as 0: estimate 0, settles `Accepted`, no `time-locked-sample` result (FSpec FR-420-AC-19).
- Step 5: the estimates, decisions and `NotStochasticIdleTail` states FR-254-AC-5 to FR-254-AC-9 state.
- Step 6: the step records the delay `2 ms` (`k = 2`, `u = 1/2`) and replays `Reproduced` with no sampler run; the `3 ms` copy and the seed-424243 replay (recomputed `k = 0`, delay `0 ms`) each settle `Inconclusive(ReplayParity)`; at `q` 0 the recomputed delay is `0 ms` with no choice index, and the replay settles `Inconclusive(ReplayParity)`.
- Step 7: the step records both racers' delay draws at consecutive choice indices. The recorded witness replays `Reproduced`. Each changed copy settles `Inconclusive(ReplayParity)`. A tied race records every delay and tie-break draw on its first taken step. In the three-identity tie, only the first pick consumes a tie-break draw. The remaining eligible identity fires at the same instant with probability 1 and no draw. Both tied races replay `Reproduced`.
- Step 8: by hand, the positions are stamped 0 (`x = 0`) and 1 ms (`x = 1 ms`, the idle tail's first), and `x >= 2 ms` holds only at stutter positions stamped 2 ms or later. The `elapsed` claim is a quantile, conditioned on activation: the empty completion is not counted, and a completion with a stutter position at 2 ms is counted and censored. Each FR-254-AC-11 claim settles at trace 0 with one typed stop, `Unsupported(NotStochasticIdleTail{state})` or `Incomplete(IdleTailUndecided{state, reason: ClockPredicate})`, `state` the timed state just after `go`; the test asserts the stop EN-4 takes, by its typed cause. None settles `measured`, and no sample is read as a window that never starts. A recorded run of trace 0 ends `idle-tail`, never `complete`, since `x >= 2 ms` can still start its window at a stutter position of the idle tail, and the record checker reads it so (FSpec FR-410 "Sampled witness"). The FR-254-AC-12 claims settle `Accepted`, estimates 1 and 0; the `elapsed` claim's witnesses end `idle-tail`. The FR-254-AC-13 `on each` claim is refused at checking `unsupported_construct`/`not-yet-implemented` (`TimedNotChecked{ClockReadingPredicate}`) at the read `k.x`, never `UnknownField`; the unit emits no package, so no sample is drawn and no item settles. Note (not an expected result; sampling it is tracked in QSL-3703): by hand, the empty completion is not activated, and one with a stutter position at 2 ms is activated with its event false.
  The FR-254-AC-14 package holds the `clock_predicate` nodes that criterion states, with equal predicate and claim ids across the reordered and respelled variants and other ids for another comparison or bound; each FR-254-AC-15, AC-18 and AC-19 variant is refused with its stated cause, at the read where it is `not-yet-implemented`, and emits nothing; the package analysis of FR-254-AC-16 is typed pending and its `analyze` run writes no item; the plan emission and the `analyze` run of FR-254-AC-17 are refused.
- Step 9: the exact words and values of the table, each verdict with a `time-window-measure` certificate FR-921 accepts; each FR-204-AC-27 claim's sampled estimate equals its exact value; no item settles `unsupported` or `not-yet-implemented` except FR-204-AC-37's pending stops (FR-204-AC-28's zero-weight window settles `refuted` with cause `undefined-evaluation`); AC-37's fairness-set and mixed-delay claims settle `incomplete`, route unavailable.
- Step 10: the values and verdicts in FR-204-AC-57's table; every `Send` window starts at 2 ms and its instance clock is reset there; the fraction counts `reply`'s cost 3 on the step leaving the activating position. On `Fork`, only the 1/2 activation branch is in the denominator and the conditional value is 1; treating the non-activating branch as zero yields an incorrect value of 1/2 and fails the claim. The producer/checker reset test uses one shared free-delay MDP action before activation roots with post values 0 and 1; its minimum and maximum are 0 and 1, and its waiting self-loop is excluded by the selected policy's progress rank. An end-to-end free-delay window remains pending under FR-204-AC-37. The root codec/checker test preserves values 1/4 and 3/4 on separate canonical instance identities and rejects duplicate identity rows. The `Two` analysis preserves separate root identities; `c` activates after `send` at 2 ms with value 0 and `d` activates initially with value 1. The statistical `on each` time-window form remains refused by FR-875-AC-5.

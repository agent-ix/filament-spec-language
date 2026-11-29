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

Scope: FR-254-AC-1 to FR-254-AC-10, FR-193-AC-7, FR-204-AC-27 and FR-204-AC-28.

## Test Procedure

Fixtures: the stochastic `Rpc` variant and its `uniform` reply variant; a model that never regenerates; the strict-guard variant; the variant with no `delay` declaration on `timeout`; the `Lock` model (FR-237-AC-6) and its variants.

1. Measure `RareLate` over both variants, twice with one seed.
2. Inspect sampled delays, replay a witness, change one delay and replay; repeat with `q` 8.
3. Measure the latency, run the regenerative method on the non-regenerating model, and request `exact` evidence over the strict-guard variant; measure `RareLate` over the free-`timeout` variant; measure `RareLate` with `max_sample_steps` 1.
4. Sample the stochastic `Lock` variant.
5. Measure the claims of FR-254-AC-5 to FR-254-AC-9 with Okamoto, `alpha 0.4, beta 0.4, indifference 0.05` (`N = 184`) and seed 7, over these fixtures (one object `c: Call` with `phase: Int[0, 2]`, initially 0; `send` moves `phase` 0 to 1; each claim over `(c: M::Call)` on origin): `Send`, dense, `send` `discrete { 2 ms: 1 }`, `reply` moving 1 to 2 with `discrete { 10 ms: 1 }`, weight 1 each, and its variant with `reply` `discrete { 1 ms: 1 }`; `Idle`, `Send` without `reply`, and its variant with `send` at 5 ms; `Tick`, `time tick` on an operation `tick` (pre and post `phase = 2`) with period 2 ms, no `delay` declaration, weight 1 on `send` and `tick`.
6. Keep a witness of a claim over a one-object model whose one operation delays by `uniform[0 ms, 4 ms]`, sampled at `q` 2 with seed 424242, and replay it from its recorded draws; change its recorded delay to `3 ms` and replay; replay it with seed 424243; repeat at `q` 0.
7. Keep a witness over a timed subject whose step races two identities, replay it from its recorded draws, then change one recorded delay, and separately one recorded choice index, and replay each; replay a race tied across two taken steps, and one whose middle tied pick is no longer enabled.
8. Decide the time-window claims of FR-204-AC-27 over `Send` with `reward cost on M::Call::send = 1;` and `reward cost on M::Call::reply = 3;`, and its variant with `reply` `discrete { 3 ms: 1 }`, with exact evidence, and measure the same claims as in step 5; then decide the claims of FR-204-AC-28 over its `retry` variants. For each claim the table gives the exact result; a sampled estimate that disagrees with the exact value is a defect.

| Claim (each `on origin`, `over (c: M::Call)`) | Fixture | Exact |
| --- | --- | --- |
| `mean of (fraction holds(c.phase = 1) over [0 ms, 5 ms] weighted by cost) <= 0.25` | `Send` | `refuted`, 3/4 |
| the same `over [0 ms, 1 ms]` | `Send` | `proved`, 0 |
| the first claim | `reply` at 3 ms | `refuted`, 3/4 |
| `probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms <= 2]` | `Send` | `proved`, 1 |
| `probability >= 0.5 [accumulate cost from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms <= 4]` | `Send` | `proved`, 1 |
| `probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 11 ms <= 5]` | `Send` | `refuted`, 0 |
| `probability >= 0.5 [steps from holds(c.phase = 1) until holds(c.phase = 2) within 11 ms <= 5]` and its `accumulate cost` form | `Send` | `refuted`, 0 |
| the FR-204-AC-28 claims | its `retry` variants | as FR-204-AC-28 states |

Tag the tests `#[trace("TC-709", "FR-254-AC-n")]`, step 7's `#[trace("TC-709", "FR-193-AC-7")]`, and step 8's `#[trace("TC-709", "FR-204-AC-27")]` or `"FR-204-AC-28"`.

## Expected Results

- Step 1: `measured`, `Rejected`, `q` 64 in the basis; `measured`, `Accepted`; equal verdicts.
- Step 2: exact rationals; replay and draw recomputation succeed; recomputation fails; basis records 8 and delays lie on the grid's rounded images.
- Step 3: per-sample time-stamp differences; `incomplete`, `limit-reached` naming `statistical.max_cycle_steps`; `unsupported`; `unsupported`, `NotStochastic` naming the state after `send` and `timeout`; `Incomplete(LimitReached{limit, value, setting})` naming `max_sample_steps` and 1.
- Step 4: the `eventually` claim has estimate 1 and settles `Rejected`; the mean of the fraction counts the locked run as 0: estimate 0, settles `Accepted`, no `time-locked-sample` result (FSpec FR-420-AC-19).
- Step 5: the estimates, decisions and `NotStochasticIdleTail` states FR-254-AC-5 to FR-254-AC-9 state.
- Step 6: the step records the delay `2 ms` (`k = 2`, `u = 1/2`) and replays `Reproduced` with no sampler run; the `3 ms` copy and the seed-424243 replay (recomputed `k = 0`, delay `0 ms`) each settle `Inconclusive(ReplayParity)`; at `q` 0 the recomputed delay is `0 ms` with no choice index, and the replay settles `Inconclusive(ReplayParity)`.
- Step 7: the step records both racers' delay draws at consecutive choice indices; the recorded witness replays `Reproduced`; each changed copy settles `Inconclusive(ReplayParity)`. A tied race records every delay and tie-break draw on its first taken step and none on the later tied steps, including when a middle pick is not taken, and replays `Reproduced`.
- Step 8: the exact words and values of the table, each verdict with a `time-window-measure` certificate FR-921 accepts; no item settles `unsupported` or `not-yet-implemented` except FR-204-AC-28's zero-weight window.

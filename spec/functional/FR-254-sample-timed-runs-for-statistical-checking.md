---
id: FR-254
title: "Sample timed runs for statistical checking"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-026
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-026
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-231
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-234
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-193
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-237
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-253
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-038
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-416
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-875
    type: depends_on
---
# FR-254: Sample timed runs for statistical checking

## Description

The statistical engine EN-4 SHALL sample a stochastic timed model by
repeating the race (FR-253) from the initial state, with every delay an
exact rational drawn on a grid of `2^-q` in the uniform value, and read
timed events and measures over the samples (ADR-026 SS-1 to SS-7). A
`measured` verdict is a measurement of the quantised model and records `q`.
A sampled witness replays through `replay_sampled_witness` (FR-193), which applies FR-237's timed steps and recomputes each draw. Exact probabilistic
checking over a timed model routes to EN-5.

## Use case

A verification operator asks whether a late reply has probability at most
1%, the 99th percentile of reply latency, and the fraction of time a
server is available. Each estimate comes with its confidence and the grid
`q`, and any sample can be replayed exactly.

## Inputs

- A probabilistic claim over a stochastic timed subject, its workload, a
  seed, the method settings of the statistical design (its ST-8), and
  `TimedSampling { q: u32, max_sample_steps: u64 }`: `q`, the grid
  exponent, default 64, a caller-set method parameter; `max_sample_steps`,
  the steps one sample may take before passing its horizon, default
  16_777_216 (2^24), an ADR-014 B-5 budget.

## Outputs

- The statistical design's `measured` verdict, with `q` in its basis, or
  its `undecided`, `incomplete` and `unsupported` dispositions; sampled witnesses
  carrying their delays and draws.

## Behavior

- **Events and measures.** Under the timed profile, an event SHALL be a
  `BoundedWindow` formula on origin, decided by the positions with time
  stamp up to its horizon. A measure `within h` under `model-time` SHALL
  take `h` as a time quantity. `elapsed from holds(A) until holds(B) within
  h` SHALL be the time-stamp difference of the two positions. `weighted by
  delay` SHALL weight each position by the delay of the step that leaves
  it.
- **Time windows.** For a time horizon `h`, EN-4 SHALL read the window FSpec
  FR-407 "Time windows" states: every position from the activating one whose
  stamp is at most `h` after it, inclusive, each step's post-state its own
  position, several at one stamp included; a delay and the instant `h` add
  none. This holds for a formula, a `fraction`, `steps` and `accumulate`: an
  unweighted fraction is the positions where `P` holds over the positions in the window,
  never over `h + 1`, and the positions of `accumulate` and `steps` are
  positions of the window. No form with a time horizon SHALL be read with a
  step horizon.
- **Elapsed clock.** For `elapsed from holds(A) until holds(B) within h`,
  EN-4 SHALL start the elapsed time at the first position at or after the
  activating one where `A` holds, with no limit on reaching it, and censor as
  FSpec FR-407 "Elapsed" states (FSpec FR-753).
- **Step rewards.** Each sampled timed step SHALL carry its rewards. Under
  `weighted by R`, EN-4 SHALL draw the step that leaves a window position even
  when it lands after the window's end, weigh the position by its reward and
  add no position for it.
- **Tick subjects.** Under a `time tick` source EN-4 SHALL run no race and
  dispose no identity as free: it takes the statistical design's untimed step
  (FSpec FR-420 "Tick subjects") and stamps each position with the period
  times the tick-operation steps up to it.
- **Idle tail under a tick source.** Where a `time tick` sample reaches an
  idle tail before its window ends, EN-4 SHALL read the terminal stutter
  positions stamped within the window.
- **Idle tail under dense time.** Where a `time dense` sample reaches an idle
  tail before its window ends, EN-4 SHALL decide the sample's reading over
  every completion of FSpec FR-420 "Windows on an idle tail", by the tests
  stated there, never by trying chosen values of `m`.
- **Clock-reading predicate.** S3 SHALL check a claim predicate that reads a
  clock field of the claim's `over` object, at any position that takes a state
  predicate, as a disjunction of parts, each a data predicate over that object
  and a conjunction of atomic clock constraints on its clocks (FR-230 "Clock
  constraints and guards").
- A checked package SHALL carry that predicate as the `clock_predicate`
  expression of FSpec FR-322 "Clock-reading predicate expression", its
  constraints listed by the timed model's root.
- S3 SHALL refuse a disjunct that constrains no clock,
  `unsupported_construct`/`expression-form`: FSpec FR-322's part holds at
  least one constraint.
- S3 SHALL refuse `unsupported_construct`/`not-yet-implemented` a clock read
  that it writes no package form for: in a `holds` atom of a temporal formula
  or in a claim without `over`; and, in a claim with `over`, through a
  population binder, a reference, a collection or a presence, and in a
  predicate that writes `self`.
- A claim predicate SHALL read only an own, unguarded clock place of the
  `over` object, in a model whose source is `time dense` (FR-230 "Clocks and
  resets"). S3 SHALL refuse these clock shapes, each emitting no package: a
  claim over a `time tick` model that reads a clock, at the model's time
  declaration, `invalid_timed_model`/`clock-without-dense-time` (FR-230;
  the package field carries no span, STD-493), since the unit stops at that
  refusal and the claim has no read to refuse; and a claim that reads a bit
  place (an `Option<Clock>` field) or a case place (a union case's `Clock`
  payload) of the object, `unsupported_construct`/`not-yet-implemented` at the
  read.
- **Clock-reading start.** If a `time dense` sample reaches an idle tail
  before its window has started, and "a `when` guard or an `elapsed`
  measure's `A` that reads a clock can still start it at a stutter position
  of the idle tail" (FSpec FR-410 "Sampled witness"), then EN-4 SHALL start
  the window of each completion at the first stutter position where the
  guard or `A` holds, read a completion that starts none as not activated,
  and decide the reading over every completion (FSpec FR-420 "Windows on an
  idle tail").
- EN-4 SHALL NOT end such a sample as a window that never starts: its run
  ends `idle-tail` (FSpec FR-410), never `complete`.
- A quiescent run whose clock-reading `when` guard or `elapsed` `A` can never
  hold at a stutter position of the idle tail has no window to start, and
  its run ends `complete`: "no step is drawn and none of the above holds"
  (FSpec FR-410 "Sampled witness").
- Where EN-4 cannot yet decide whether a clock-reading guard or `A` can
  still start the window, it MAY take the `Incomplete(IdleTailUndecided{state,
  reason: ClockPredicate})` stop of "Undecided completions" below instead of
  either end.
- For an `on each` claim (a `when` guard), until QSL-3703 S3 SHALL refuse a
  guard that reads a clock at the read, `unsupported_construct`/`not-yet-implemented`;
  FR-875 "Profile boundary" then governs a timed on-each claim.
- Where all completions give one reading, EN-4 SHALL settle the sample with
  that reading.
- If two completions give different readings, then EN-4 SHALL stop the run at
  the first such sample in trace-index order and settle the item
  `Unsupported(NotStochasticIdleTail{state})`, `state` the idle tail's first
  timed state (FR-253; wire `not-stochastic` with `state` and `idle_tail` true, no
  `identity`, FSpec FR-331).
- **Undecided completions.** Where EN-4 cannot yet decide a timed formula,
  or a form whose predicate or `when` guard reads a clock, over every
  completion of a dense idle tail, EN-4 MAY stop the run at that sample and
  settle the item `Incomplete(IdleTailUndecided{state, reason})` (FR-253;
  FSpec FR-420 "Undecided completions").
- That stop SHALL give no reading, verdict or `unsupported`, and satisfies no
  criterion that states one; the acceptance criteria below are unchanged by
  it.
- If deciding the completions reaches a request limit, then EN-4 SHALL settle
  the item `Incomplete(LimitReached{limit, value, setting})` naming it.
- A release whose EN-4 takes the `IdleTailUndecided` stop SHALL name it in its
  release notes (QSL-3447).
- **Given delays only.** Over a `time dense` subject, if an identity with a
  free delay (FR-253) races at a sampled timed state, then EN-4 SHALL settle
  the item `unsupported`, `NotStochastic{state, identity}`, at the first such
  state.
- **Draws.** A `discrete` draw SHALL select by exact integer weights. A
  `uniform`, `uniform[a, b]` or `exponential` draw SHALL take a uniform value `u` on a grid
  of `2^-q` from the generator and return the conditioned inverse
  distribution function at `u`, computed by the statistical design's
  rational method, an exact rational. Only an `exponential` delay is then
  rounded up to a multiple of `2^-q` of the model's unit; a `uniform` or
  `uniform[a, b]` delay is never rounded (FSpec FR-420 "Delay from the grid
  value"). Each delay draw and each tie-break that draws SHALL take the
  step's next choice index; a choice over one item, such as a window of one
  point holding all its distribution's mass, draws nothing and takes no
  index (FSpec's sampler definition, "Choices within a step").
- **Draw derivation.** A draw SHALL be a function of its choice point alone:
  the seed `s`, the trace index `t`, the step `n` and the choice index `c`.
  Draw `d` of that choice has the preimage that is the RFC 8785 (JCS)
  encoding of `{"choice":"c","draw":"d","seed":"s","step":"n","trace":"t"}`,
  each value a decimal string, and its digest is the SHA-256 of that encoding
  read as a 256-bit big-endian integer. A grid value `u` at exponent `q` uses
  draw 0 alone: `u = (digest mod 2^q) / 2^q` for `1 <= q <= 256`, and `u = 0`
  at `q = 0`, with no draw and no choice index; only a `uniform`,
  `uniform[a, b]` or `exponential` delay over a window of positive length
  takes a grid value, while a `discrete` delay, and a uniform one over a
  window made only of points, is FR-188's weighted choice, which draws and
  takes its choice index at every `q` (FSpec FR-420). FSpec's sampler definition reads the big-endian concatenation of
  draws 0, 1, … modulo `2^q` for `q > 256`, which EN-4 does not implement; if a
  delay draw has `q > 256`, then EN-4 SHALL settle the item `unsupported`,
  `NotStochastic{state, identity}` at the first such draw, so a `q > 256`
  request has no draw to replay. A weighted choice of two or more
  items scales its positive weights to integers by the least common multiple of
  their denominators (FR-188), with total `N`, and takes
  draws 0, 1, … in turn until a digest `v` is below `N · ⌊2^256 / N⌋`, then
  selects the item whose cumulative scaled weight interval holds `v mod N`; a
  one-item choice selects item 0 and computes no digest. The delay from `u` is
  FSpec FR-420's "Delay from the grid value": the lower bound `S` of the `e^-x`
  bounds, survival floored to 96 significant bits except for a single unbounded
  window, the upper bound of `ln(1/s)`, the excluded-end rule and, for
  `exponential`, the rounding up to a multiple of `2^-q` that FR-420 states.
- **Replay of draws.** A sampled witness SHALL record each step's draws in
  consumption order (the delay draw of every identity that raced, the losers
  included, with its choice index or none where it drew nothing, and each
  tie-break's selected item with its choice index), each step's rewards (one
  entry per reward its operation declares, in bytewise name order, and none
  on a stutter step), and how the run ended: a crossing step, a time-lock
  with its state and time stamp, a dense idle tail, or a window read in full
  (`complete`), as FSpec FR-410 "Sampled witness" states. Every draw of a race
  (each racing identity's delay draw and each tie-break that consumes a
  choice) belongs to
  the race's one step: EN-4 SHALL record it on the first step the race
  takes, at that step's index, and SHALL record no draw on a later tied step
  of the race. A long-run walk over a timed subject has no window; EN-4 SHALL
  record its undefined witness's end as `complete`, since the walk draws no
  step from its last position. Its replay SHALL use the recorded draws
  and run no sampler. Replay SHALL still re-derive each draw from the
  recorded seed, trace index, step, choice index and `q` by the derivation
  above and compare it with the recorded draw; a difference settles
  `Inconclusive(ReplayParity)`. A recorded value is never trusted, so one
  changed delay, a losing racer's as well as the winner's, fails the
  recomputation.
- A sample SHALL end when its next position's time stamp passes the end of
  its window, or at an idle tail. The window ends its time horizon after the
  activating position's stamp, and for `elapsed` after the stamp of the first
  position where `A` holds.
- If a sample reaches a local time-lock before its horizon, where delay is
  bounded and no identity races (one whose non-empty window holds no mass of
  its distribution does not race, FSpec FR-420), or where no
  positive delay is admissible and no transition identity is enabled, then
  the sample ends there, and EN-4 SHALL read it as FSpec FR-416 "How claims
  read a time-lock" states: an event not yet met is not met, an `always` that
  the positions read satisfy holds, and an uncompleted measure is censored.
  A fraction or long-run sample that reaches the time-lock counts 0, in
  numerator and denominator, as FSpec FR-420-AC-19 and FR-421-AC-14 state,
  and settles no `time-locked-sample` cause. The time-lock-freedom item
  reports the time-lock.
- **Budgets.** If a sample takes more than `max_sample_steps` steps without
  passing its horizon, then EN-4 SHALL stop the run as the statistical
  design's budgets state, naming `max_sample_steps`, its value and the
  request member that raises it; every budget and `q` SHALL be a caller-set value with a
  published default.
- **Regeneration.** The regenerative method SHALL cut a run at each return
  to the initial discrete state with every clock 0; a model that never
  returns SHALL stop when a cycle reaches `max_cycle_steps` and settle
  `incomplete`, `limit-reached` naming `statistical.max_cycle_steps`, as
  ADR-024 ST-7 does.
- **Witnesses.** A sampled witness SHALL carry each step's delay and draws and replay
  through `replay_sampled_witness` (FR-193) over the checked subject the sampler
  ran over, with no recompile since S4 does not emit a timed package that has a
  workload, applying FR-237's timed steps (delay admissibility, enabledness,
  successor selection, resets and time invariants), plus recomputation of each draw from the seed, trace index,
  step, choice index and `q`.
- **Exact route.** The request writer SHALL route a request for `exact`
  evidence over a timed subject to EN-5, whose route (ADR-038,
  ADR-028 TA-1, TA-2) decides which constraints and delay distributions it admits.
- EN-4 SHALL compute the verdict as a function of the claim, the subject,
  the workload, the seed and the settings.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-254-AC-1 | `RareLate` (`probability <= 0.01 [eventually[0 ms, 3 ms] holds(c.late)]`) over FR-253-AC-1's model, whose exact event probability is `1/20`, settles `measured`, `Rejected`, with `q` 64 in its basis; with `reply` under `uniform` it settles `measured`, `Accepted`. Two runs with one seed give equal verdicts. | Test (TC-709) |
| FR-254-AC-2 | Every sampled delay is an exact rational; a sampled witness replays through `replay_sampled_witness` (FR-193) with FR-237's timed steps, and its draws recompute from the seed; the same witness with one delay changed fails draw recomputation. With `q` 8, the basis records 8 and each sampled `uniform` or `exponential` delay equals the rounded-up conditioned inverse distribution function at a multiple of `2^-8`. | Test (TC-709) |
| FR-254-AC-3 | `elapsed from holds(c.phase = Waiting) until holds(c.phase != Waiting) within 3 ms` reads each sample's time-stamp difference; a model that never returns to its initial discrete state with every clock 0 settles `incomplete`, `limit-reached` naming `statistical.max_cycle_steps` under the regenerative method; an `exact` request over the strict-guard `Rpc` variant is decided over clock regions (FR-204), never admitted as untimed. `RareLate` with no `delay` declaration on `timeout` settles `unsupported`, `NotStochastic`, naming the state just after `send` and `timeout`. `RareLate` with `max_sample_steps` 1 stops `Incomplete(LimitReached{limit, value, setting})` naming `max_sample_steps`, 1 and `statistical.max_sample_steps` (FR-255's engine table). | Test (TC-709) |
| FR-254-AC-4 | A stochastic `Lock` variant (one object `c` with `phase: {A, B}` and a clock `x` never reset; `go` moves `A` to `B`, with `delay Lock::go ~ discrete { 1/2 ms: 1 };`; `time invariant when phase = B { x <= 1 ms }`; no operation enabled in `B`) samples `go` at `1/2` and delays to `(B, x = 1)`, where no positive delay is admissible and no identity is enabled, and each sample ends there: `probability <= 0.5 [eventually[0 ms, 2 ms] holds(c.phase = B)]` has estimate 1, the position stamped `1/2` ms being in `B`, and settles `Rejected`; `mean of (fraction holds(c.phase = B) over [0 ms, 2 ms]) <= 0.5` counts the locked run as 0, so its estimate is 0 and it settles `Accepted` (FSpec FR-420-AC-19). | Test (TC-709) |
| FR-254-AC-5 | On TC-709's `Send` fixture (`send` at 2 ms, `reply` 10 ms later), `mean of (fraction holds(c.phase = 1) over [0, 5 ms]) <= 0.25` reads the positions stamped 0 and 2 ms and settles `Rejected` with estimate `1/2`; with `reward cost` 1 on `send` and 3 on `reply`, the `weighted by cost` form settles `Rejected` with estimate `3/4`, reading the reward of the `reply` step that lands at 12 ms. | Test (TC-709) |
| FR-254-AC-6 | On TC-709's `Tick` fixture (`time tick`, period 2 ms), `mean of (fraction holds(c.phase = 1) over [0, 5 ms]) <= 0.25` reads the positions stamped 0, 0, 2 and 4 ms and settles `Rejected` with estimate `3/4`; `probability >= 0.5 [eventually[3 ms, 5 ms] holds(c.phase = 1)]` settles `Accepted` with estimate 1, and with `[3 ms, 3 ms]` `Rejected` with estimate 0. No item is `NotStochastic`. | Test (TC-709) |
| FR-254-AC-7 | On TC-709's `Idle` fixture (`send` at 2 ms, then an idle tail), each is decided, as every completion gives one reading: `probability >= 0.5 [fraction holds(c.phase = 1) over [0, 5 ms] >= rational(2, 5)]` estimate 1, `Accepted`; the same with `<= rational(2, 5)` estimate 0, `Rejected`; `mean of (fraction holds(c.phase = 0 or c.phase = 1) over [0, 5 ms]) <= 0.25` estimate 1, `Rejected`; `mean of (fraction holds(c.phase = 2) over [0, 5 ms]) <= 0.25` estimate 0, `Accepted`; with `reward cost` 1 on `send`, `mean of (fraction holds(c.phase = 1) over [0, 5 ms] weighted by cost) <= 0.25` estimate 0, `Accepted`; `probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 1) within 5 ms >= 2]` estimate 0, `Rejected`; `probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 5 ms <= 3]` censored, estimate 0, `Rejected`; `probability >= 0.5 [eventually[3 ms, 5 ms] holds(c.phase = 0)]` estimate 0, `Rejected`; `probability >= 0.5 [always[3 ms, 5 ms] holds(c.phase = 1)]` estimate 1, `Accepted`. | Test (TC-709) |
| FR-254-AC-8 | On the `Idle` fixture, each of these settles `Unsupported(NotStochasticIdleTail{state})`, `state` the timed state just after `send` (wire `not-stochastic` with `idle_tail` true and no `identity`): `mean of (fraction holds(c.phase = 1) over [0, 5 ms]) <= 0.25` (values `(1 + m)/(2 + m)`); `probability >= 0.5 [fraction holds(c.phase = 1) over [0, 5 ms] <= rational(3, 5)]` (true at `m = 0`, false for large `m`); `probability >= 0.5 [eventually[3 ms, 5 ms] holds(c.phase = 1)]` (false with no stutter position, true with one at 4 ms). With `send` at 5 ms the first claim settles `Rejected` with estimate `1/2`. | Test (TC-709) |
| FR-254-AC-9 | `elapsed` starts at the first `A`. On TC-709's `Send` fixture (`phase` 1 first at 2 ms, 2 first at 12 ms), `probability >= 0.5 [elapsed from holds(c.phase = 1) until holds(c.phase = 2) within 10 ms <= 10 ms]` settles `Accepted` with estimate 1 (elapsed `12 - 2 = 10`), and with `within 9 ms <= 9 ms` it is censored, estimate 0, `Rejected`. On the `Send` variant whose `reply` is `discrete { 1 ms: 1 }`, `probability >= 0.5 [elapsed from holds(c.phase = 1) until holds(c.phase = 2) within 1 ms <= 1 ms]` settles `Accepted` with estimate 1 (elapsed `3 - 2 = 1`), though `A` first holds later than `h`. | Test (TC-709) |
| FR-254-AC-10 | A witness over `uniform[0 ms, 4 ms]` records each step's delay, and replay with the recorded draws runs no sampler. At `q` 2, seed 424242, trace 0, step 0, choice 0, the draw-0 digest mod `2^2` is `k = 2`, so `u = 1/2` and the delay is `4 ms · 2/4 = 2 ms`; the recorded witness replays `Reproduced`. The same witness with its delay changed to `3 ms` fails recomputation `Inconclusive(ReplayParity)`, and so does the same witness with seed 424243, whose recomputed `k` is 0 and delay `0 ms`. At `q` 0 the recomputed `u` is 0 and the delay `0 ms`, which takes no choice index (`uniform[0 ms, 4 ms]` has a window of positive length; a `discrete` delay keeps its index at `q` 0), so the recorded draw (choice 0, `2 ms`) settles `Inconclusive(ReplayParity)` too. | Test (TC-709) |
| FR-254-AC-11 | On TC-709's `Wake` fixture (`go` at 1 ms, then an idle tail at `phase = 1`, `x = 1 ms`, `x` never reset), each of these claims, whose predicate reads a clock, has a reading that differs between completions and settles at trace 0 either `Unsupported(NotStochasticIdleTail{state})` or `Incomplete(IdleTailUndecided{state, reason: ClockPredicate})`, `state` the timed state just after `go`, and never a `measured` verdict: `quantile 0.5 of (elapsed from holds(c.x >= 2 ms) until holds(c.phase = 0) within 2 ms) <= 1 ms` (conditioned on activation: not counted with no stutter position, counted and censored with one at 2 ms or later); and `mean of (fraction holds(c.x >= 2 ms) over [0 ms, 4 ms]) <= 0.25` (0 with no stutter position, `1/3` with one at 3 ms) (FSpec FR-420-AC-20). | Test (TC-709) |
| FR-254-AC-12 | On TC-709's `Wake` fixture, each of these claims, whose predicate reads a clock, has the same reading on every completion and is decided: `probability >= 0.5 [elapsed from holds(c.x >= 1 ms) until holds(c.phase = 1) within 2 ms <= 1 ms]` (elapsed 0 at the idle tail's first position) settles `Accepted` with estimate 1; `mean of (fraction holds(c.x >= 2 ms) over [0 ms, 1 ms]) <= 0.25` (the empty choice the only completion, value 0) settles `Accepted` with estimate 0 (FSpec FR-420-AC-21). | Test (TC-709) |
| FR-254-AC-13 | On TC-709's `Wake` fixture, `probability >= 0.5 [eventually[0 ms, 1 ms] holds(k.phase = 0)]` under `on each (k: M::Call) when (k.x >= 2 ms)`, whose `when` guard reads a clock, is refused at checking `unsupported_construct`/`not-yet-implemented` (`TimedNotChecked{ClockReadingPredicate}`) at the read `k.x`, never `UnknownField`; the unit emits no package, so no sample is drawn and no item settles (FSpec FR-420-AC-22). Sampling it, with the idle-tail stops of FR-254-AC-11 and never a `measured` verdict, is tracked in QSL-3703 (FR-875 "Profile boundary"). | Test (TC-709) |
| FR-254-AC-14 | On TC-709's `Wake` fixture, each claim of FR-254-AC-11 and FR-254-AC-12 is checked from source with no refusal, and its sampled item takes the reading those criteria state. The unit's package holds one `clock_predicate` expression for each distinct clock-reading predicate, each part naming its data predicate (`true` where it reads no data) and `clock_constraint` nodes that the `timed_model` root lists, and the strict package reader admits it. Writing a predicate's parts or constraints in another order, or `1000 ms` for `1 s`, leaves the `clock_predicate` and claim node ids unchanged; another comparison or another bound gives another `clock_predicate` id and another claim id (FSpec FR-640-AC-14, TC-353 PF-30). | Test (TC-709) |
| FR-254-AC-15 | On `Wake`, a claim predicate with a disjunct that constrains no clock (`c.x >= 2 ms or c.phase = 0`) is refused at checking `unsupported_construct`/`expression-form`; a clock read in a `holds` atom of a temporal formula, and one in a claim written without `over`, are each refused `unsupported_construct`/`not-yet-implemented` at the read; each refused unit emits no package. | Test (TC-709) |
| FR-254-AC-16 | The analysis of a clock-reading claim read from a checked package settles a typed pending result, never a verdict or a measurement (FSpec TC-353 PF-34): an `analyze` run over the package naming the claim is refused `unsupported_construct`/`not-yet-implemented`, writing no item. | Test (TC-709) |
| FR-254-AC-17 | No output names a clock-reading claim's node that its package does not hold: emitting verification plans for a unit whose plan names such a claim, and an `analyze` run whose items name one, are each refused `unsupported_construct`/`not-yet-implemented`, writing no plan and no item. | Test (TC-709) |
| FR-254-AC-18 | On `Wake` with `Call` also holding `ts: Timer [0, 2]` (`Timer.x: Clock`), `other: Call` and `v: Option<Clock>`, a claim over `(c: M::Call)` is refused at checking `unsupported_construct`/`not-yet-implemented` at the read, emitting no package, for each predicate that reads: through a population binder (`exists(d in M::calls: d.x >= 2 ms)`, alone or beside a read of `c`), a reference (`c.other.x`), a collection (`exists(t in c.ts: t.x >= 2 ms)`), a presence of its own or of another object's clock (`present(c.v)`, `present(c.other.v)`), or a clock in a predicate that writes `self`. The mixed predicate `c.x >= 1 ms and exists(d in M::calls: d.x >= 2 ms)` is refused at its first clock read `c.x`; a traversal whose body reads only data does not by itself make an own-clock predicate unsupported. | Test (TC-709) |
| FR-254-AC-19 | On `Wake` with `Call` also holding `v: Option<Clock>` and `p: Phase` (`union Phase { Armed(Clock), Idle }`), a claim over `(c: M::Call)` is refused at checking `unsupported_construct`/`not-yet-implemented` at the read, emitting no package, for a predicate that reads a bit place (`present(c.v) and value(c.v) >= 1 ms`, `present(c.v) and c.x >= 1 ms`, or `c.v != absent and value(c.v) >= 1 ms`) and for one that reads a case place (`present(c.p.Armed) and value(c.p.Armed) >= 1 ms`). A claim over `Wake` declared `time M tick M::Call::tick period 5 ms unit ms` that reads `c.x` is refused `invalid_timed_model`/`clock-without-dense-time` at the time declaration (FR-230; the package field has no span, STD-493), the only refusal, emitting no package, so it has no `not-yet-implemented` read. | Test (TC-709) |

## Dependencies

- ADR-026 §10 SS-1 to SS-7.
- [FR-231](FR-231-read-a-timed-subject-s-behaviours-as-timed-traces.md),
  [FR-234](FR-234-check-timed-intervals-and-classify-timed-property-forms.md),
  [FR-193](FR-193-keep-and-replay-sampled-witnesses.md),
  [FR-237](FR-237-replay-a-timed-counterexample.md),
  [FR-253](FR-253-check-delay-distributions-and-define-the-race.md).
- The statistical design (ADR-024 PF-1 to PF-6, ST-1 to ST-9, SV-1 to
  SV-8) and the exact probabilistic engine (ADR-028), which this extends and
  routes to.

## References

- FSpec half: FSpec FR-420 (Linear STD-139) owns timed events and
  measures, free delays, the sampler's delay draws on the `2^-q` grid, tick
  subjects and windows on an idle tail
  (ADR-026 OV-8); FSpec FR-407 owns time windows; FSpec FR-408 (Linear STD-137) owns the
  statistical methods.

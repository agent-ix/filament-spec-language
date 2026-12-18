---
id: FR-189
title: "Decide a probabilistic claim by statistical model checking (EN-4)"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-022
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-021
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-024
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-075
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-186
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-187
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-125
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-188
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-280
    type: references
  - target: ix://agent-ix/filament-specification/FR-410
    type: references
---
# FR-189: Decide a probabilistic claim by statistical model checking (EN-4)

## Description

FSL's `statistical` module in layer A, crate `fsl-analyze` (ADR-029
CB-3), SHALL decide a probabilistic claim under
a workload by sampling behaviours with FR-188's sampler, deciding the
claim's event or measure on each sample with the layer-5 evaluator (ADR-018
SM-1), and deciding the claim from the counts with the method the request
names: Okamoto's fixed-sample bound, Wald's sequential probability ratio
test or the exact binomial (Clopper–Pearson) test (ADR-024 ST-1 to ST-6,
ST-9 to ST-11), or the regenerative method for a
long-run fraction (FR-190). It runs at stage S6c over E10 after
`simulation`. Every count, estimate, threshold and interval end SHALL be an
exact rational, so the decision is a function of the counts alone.

## Use case

A verification operator requests ADR-024 §7.2's `P95` claim with the
sequential method. EN-4 samples behaviours of `Service` under `Steady`,
evaluates `M <= 5 ms` on each, and stops when the log-likelihood sum crosses
a threshold. It returns Accepted with the sample count, and the same request
returns the same result on every platform.

## Inputs

```rust
pub struct StatisticalRequest<'a> {
    pub subject: ModelSubject<'a>,                  // FR-125
    pub claim: &'a CheckedProbabilisticClaim,       // FR-186, scheduler Workload, confidence Some
    pub method: StatisticalMethod,
    pub seed: u64,
    pub audit_samples: Option<u64>,                 // phase 2, FR-1055; statistical.audit_samples; explicit positive count required for every backend
    pub sampler: DefinitionRef,                     // checked by identity: filament.simulation.sampler/v1 (FR-188)
    pub limits: StatisticalLimits,                  // FR-191
    pub max_witnesses: u32,                         // FR-193; default 8
    pub workers: usize,                             // FR-191 "Workers": setting `statistical.workers`, default 1
    pub execution: Option<ExecutionPlanRequest>,     // FR-1054; strict interpreter when absent
}
pub enum StatisticalMethod { Okamoto, Sprt, ClopperPearson, Regenerative { min_cycles: u64 } }

pub fn check_statistical(
    request: StatisticalRequest<'_>,
    cancel: &Cancel,                    // FR-276
) -> Result<StatisticalOutcome, StatisticalRefusal>;
```

The phase-2 backend seam uses this existing request for the caller's
interpreter-audit sample count. `audit_samples` is not a budget and enters
neither the probabilistic claim nor its obligation identity. Every request,
including an interpreter-only request, requires an explicit positive count;
omission and zero are typed request refusals before any sample draw. An
interpreter-only run with a positive count performs no duplicate evaluation.
Its valid counts, refusal precedence and deterministic selection are
[FR-1055](FR-1055-keep-certificate-checks-and-replay-on-the-interpreter.md).
No numeric default or existing-source implementation is implied.

`execution` is engine-control metadata, not a statistical method, budget,
claim input or obligation-identity input. When absent, EN-4 uses a strict
interpreter primary. When present, its primary is strict and its optional
single alternate is attempted only after an eligible typed preflight refusal,
before any sample draw or semantic debit. A semantic admission refusal,
prepare Limit, Cancelled or Fault stops the run without trying the alternate.
The outer analyze item reports the requested plan, primary refusal when one
occurred, and actual selected plan separately from the measured result.

## Outputs

```rust
pub enum StatisticalOutcome {
    Completed(StatisticalVerdict),                  // FR-192
    Stopped { stop: StatisticalStop, partial: StatisticalBasis,
              provenance: StatisticalProvenance },
    Unsupported { cause: UnsupportedCause, provenance: StatisticalProvenance },
}                                                   // cause: NotMarkov, TotalAboveDrawRange
pub enum StatisticalStop {                          // FR-191; ADR-024 SV-4
    Limit { limit: StatisticalLimit, value: u64 },  // setting `statistical.<member>`
    PreflightLimit { limit: StatisticalLimit, value: u64, required: u64 }, // fixed N known before drawing
    Expansion(ExpansionStop),                       // FR-120; its own limit, value, setting
    Cancelled(CancelCause),                         // FR-276
}
pub struct TestResult { pub index: u32, pub initial: u32, pub binding: Option<Binding>,
    pub decision: Decision, pub estimate: Option<Rational>, pub interval: Option<(Rational, Rational)>,
    pub quantile: Option<MeasureValue>,         // a quantile claim's nearest-rank quantile of the counted samples
    pub samples: u64, pub draws: u64,
    pub undefined: Option<UndefinedEvaluation> }   // ADR-024 SV-11; `where` names the sample
pub enum MeasureValue { Value(Rational), Censored }  // a quantity's Rational is in the reward unit, which FR-186 normalizes the threshold into (FSpec FR-410)
pub enum Decision { Accepted, Rejected, Undecided(UndecidedCause) }
pub enum UndecidedCause { IndifferenceRegion, UndecidedSuccessor }
```

`StatisticalRefusal` holds FR-120's `AdmissionFailure`, FR-151's `SymmetryRefusal` for a malformed symmetry declaration, FR-101's
`RequiresBound`, `ConflictingIdentity` and `GeneratorMismatch`, `EveryScheduler` for a claim `under every scheduler` and
`MissingConfidence` for a claim without confidence parameters,
`NoInitialState` for a subject whose `initial` list is empty, `NoInstance` for
a claim whose `over` type has no admitted instance (FR-125), `TooManyTests`
for more tests than a test index counts, `TraceIndexRange` when `max_draws · m`
overflows the trace index of Okamoto, SPRT or Clopper–Pearson (the regenerative test `j` uses
trace index `j` alone, so the method never raises it), `ConfidenceBeyondPrecision` when `min(α', β')` has
no normal-quantile bound for the regenerative method, `FractionForEvent` for a
fraction a Bernoulli test cannot take, `Internal` for a broken exact-arithmetic
invariant,
`ExactOnlyForm` for a claim form only EN-5 decides (FSpec FR-411, ADR-028
XF-5), or `NotStatistical` for a method
the claim's form does not admit (FR-190, SPRT and Clopper–Pearson below).

## Behavior

### Tests

- EN-4 SHALL run one statistical test per (initial state, `over` binding)
  pair of the subject, `m` tests in all, in subject order, and use
  `α' = α/m` and `β' = β/m` for each (Bonferroni).
- **Symmetry.** Under a symmetry declaration whose form EN-4 admits (ADR-021 SYM-2; EN-4 does not check SYM-4's closure of the initial states, since it merges only pairs it was given), when
  the workload and every random parameter's distribution are invariant under
  its group, EN-4 SHALL run one test per orbit of (initial state, binding)
  pairs, on the least pair in key order, and `m` SHALL count orbits.

  Note: workload weights are per operation, and a random parameter's support
  value is never a reference (FR-185 Random parameters, FR-185-AC-9), so a
  workload or a distribution cannot treat one object of a type differently
  from another; both conditions hold for every declaration EN-4 admits.
- Sample `i` of test `j` SHALL use trace index `i · m + j` and start at test
  `j`'s initial state.

### Per sample

- EN-4 SHALL sample at most `h + 1` positions for an event or bounded measure
  of step horizon or window `h` (FR-188; a time horizon is read as FR-254
  states, which bounds no position count by `h`), and evaluate the event, or the measure and
  its comparison, with the layer-5 evaluator over those positions. A bounded
  event stops when its monitor decides, and closes at a terminal model state
  with the profile's false extension (ADR-018 SM-4, FR-126). A measure stops
  at its end `b`. A weighted fraction draws `h + 1` steps, since the step that
  leaves a position weighs it.
- An `accumulate` or `steps` measure under a probability bound that never
  activates on a sample SHALL count that sample on the side that violates the
  bound, since ADR-024 PF-3's probability is over every behaviour.
- A weighted fraction whose window has total weight 0 SHALL evaluate
  `Undefined` by division by zero at the window's last position.
- A claim predicate whose read is refused with no value undefined SHALL end
  the run as the `PredicateRefused` refusal, as FR-196 does for EN-5.
- An `accumulate` or `steps` measure SHALL find the first activation
  position `a <= h` and the first `b`, `a <= b <= h`, where the end
  predicate holds, and sum the reward of the steps into positions `a + 1` to
  `b`. A sample with no `a` is not activated; one with `a` and no `b` is
  censored and exceeds every finite threshold.
- For a quantile claim, a sample that is not activated SHALL be drawn and
  not counted: it advances the trace index and counts toward `max_draws`,
  never toward the sample count or the SPRT sum. A quantile claim SHALL be
  decided as the probability bound of ADR-024 PF-4: `quantile q of M <= c`
  as `Pr(M <= c | activated) >= q`, and `quantile q of M >= c` as the strict bound
  `Pr(M < c | activated) < q`. The tests SHALL decide the strict bound as
  `<= q`, whose boundary lies inside the indifference region.
- For a quantile claim, a test that has an estimate SHALL also set `quantile`
  to the empirical nearest-rank quantile of its counted samples: the
  `⌈q · n⌉`-th smallest of the `n` counted samples, a censored sample
  ordered after every finite value. A quantity-typed `M` gives a `Value`
  holding the magnitude in the unit of the claim's threshold `c` (FSpec FR-410).
- When the rank `⌈q · n⌉` lies among the censored samples, the test's
  `quantile` SHALL be `Censored`.
- A test of any other claim form, and a quantile test with no estimate, SHALL
  have `quantile` absent.
- The decision of a test SHALL NOT read `quantile`.

### Quantity-valued measures

For a checked reward of type `Quantity<u>`, each finite measure value is an
exact `Rational` magnitude in the reward's declared unit `u`. The
`MeasureValue::Value(Rational)` variant stores that magnitude and has no
separate unit member. Its caller interprets the value using the checked reward
type in the request; a sampled witness uses the same checked reward type from
the model subject. FR-186 normalizes the threshold into that reward unit, so
the result also satisfies FSpec FR-410's threshold-unit rule. EN-4 SHALL keep
the magnitude in `u` and SHALL NOT convert it to a base unit. A quantity
operand written in another unit enters the checked measure only through the
explicit conversion required by FSpec FR-142.

The canonical finite magnitude is an exact `Rational` in lowest terms: its
denominator is positive, its numerator and denominator have gcd 1, and only
the numerator carries a sign. An integer magnitude uses denominator 1 and zero
is `0/1`; no floating-point approximation is used. For example, the canonical
magnitude of `1.50 ms` is `3/2` in the `ms` unit. `MeasureValue` carries the
unit through the checked claim's reward type rather than adding a second unit
member to `Value(Rational)`. FR-120's existing typed quantity encoding remains
the encoding for state and transition values; EN-4's statistical result keeps
the rational magnitude paired with its checked claim context. A `Censored`
value has no finite magnitude, while its checked claim still supplies the unit
context.

The checked S3 claim is the boundary for unit refusals: a threshold of another
dimension refuses `ill_typed`/`unit-mismatch` under FR-186, and a random
parameter support value that is not of the declared `Quantity<u>` type,
including one written in a different unit, refuses `value-outside-type` under
FR-185. These refusals occur before EN-4 draws a sample. EN-4 SHALL decide a
well-typed quantity claim normally; a quantity type alone is not an
unsupported condition.

- If the event, the measure or its comparison evaluates `Undefined` on a
  sample, then EN-4 SHALL decide that test Rejected at once, stop the
  run, as FSpec FR-408 does, and set the test's `undefined` to
  `UndefinedEvaluation{where, cause}`, `where` naming the test index, the
  trace index and the position at which the claim evaluated undefined
  (ADR-024 SV-11, ADR-018 UE-1).

### Methods

- EN-4 SHALL implement FSpec FR-408's fixed-sample method (Okamoto) and
  sequential method (SPRT) over each test's `α'`, `β'` and the claim's
  `ι`, with FR-408's rational bounds, conservative rounding and two-sum
  SPRT decision, in exact rationals, so the decision is a function of the
  counts alone.
- EN-4 SHALL implement FSpec FR-408's exact binomial method
  (Clopper–Pearson, ADR-024 ST-11): it SHALL draw Okamoto's `N` counted
  samples, decide each test from the binomial tails `G(k, θ)` and `L(k, θ)`
  of its `k` holding samples against `β'` and `α'` with FR-408's binary
  floating tail bounds, deciding only on a tail's upper bound, and report the
  outward Clopper–Pearson interval found by 64 bisection halvings. A test
  undecided by it SHALL carry the cause `IndifferenceRegion`. Each tail
  evaluation SHALL charge its `N + 1` terms to the clause meter.
- A request naming the Clopper–Pearson method for a mean of a fraction or a
  long-run fraction SHALL be refused as `NotStatistical`, as FR-408 states.
- EN-4 SHALL decide a mean of a fraction by the fixed-sample method over
  the sample mean of the fraction. A request naming the sequential method
  for it SHALL be refused as `NotStatistical`, as FR-408 states. If the sampler
  returns an event sample for a mean-of-fraction claim, then EN-4 SHALL count
  it as the fraction 1 when the event holds and 0 when it does not.

### Decision and stops

- The claim SHALL be Accepted when every test accepts, Rejected when any
  test rejects, and Undecided otherwise. The verdict SHALL keep each test's
  result.
- A test's `estimate` SHALL be `Some` once its method's estimate is defined
  and `None` before: for Okamoto, SPRT and Clopper–Pearson the fraction of counted samples on
  which the event holds, defined after one counted sample; for a mean of a
  fraction the sample mean, defined after one counted sample; for the
  regenerative method `Σ Y_k / Σ L_k` (FR-190), defined once `Σ L_k > 0`.
- A test's `interval` SHALL be present for Okamoto, Clopper–Pearson and the
  regenerative method once an estimate is defined, and absent for SPRT and for a test that
  ended before its method decided.
- For each test, its **margin** SHALL be the estimate minus `θ` for a claim
  bounded below by `θ` (`>= θ`) and `θ` minus the estimate for a claim
  bounded above (`<= θ`, and the strict reduced bound `< q` of a quantile
  `>= c` claim, treated as an upper bound); a test with no estimate has the
  worst margin.
- The **least favourable test** of a verdict SHALL be the test with the worst
  decision (Rejected, then Undecided, then Accepted), the smallest margin
  among tests of that decision, and the lowest index among equal margins.
  FR-192 reports its `estimate`, `interval` and `quantile`.
- EN-4 SHALL take a claim's instances, and its instancing outcomes in their
  order, from `ModelSystem::claim_instances` (FR-125 "Instancing"):
  `RequiresBound`, then `NoInitialState`, then a conflicting identity, then
  `NoInstance`. A claim with no `over` has one instance, with no bound object.
- EN-4 SHALL decide the refusals that read only the claim and the method,
  `EveryScheduler`, `ExactOnlyForm`, `MissingConfidence` and
  `NotStatistical`, before any instancing outcome, so such a request over a
  subject with no instance reports that refusal. A refusal that counts the
  tests (`TooManyTests`, `TraceIndexRange`, `ConfidenceBeyondPrecision`)
  follows instancing.
- If the subject's `initial` list is empty, then EN-4 SHALL refuse with
  `StatisticalRefusal::NoInitialState`; if the subject has an initial state
  and the claim's `over` type has no admitted instance, then EN-4 SHALL refuse
  with `StatisticalRefusal::NoInstance`. FR-192 settles each `inconclusive`
  with its own cause, so an empty product is never Accepted.
- If a test rejects on an undefined sample and stops the run, then the
  verdict SHALL keep the results of the tests that finished before it and the
  rejecting test's own result, and no result for a test that did not start.
- While a quantile test has counted no sample (every drawn sample was not
  activated), EN-4 SHALL NOT decide it; FR-191's `max_draws` ends the run.
- A contract conjunction that has no value (ADR-018 UE-6) during a sampled
  step SHALL end that test Rejected with the undefined contract; a contract
  conjunction that was refused SHALL end that test Undecided with
  `UndecidedSuccessor`.
- A `SampleStop::NotMarkov` SHALL return `Unsupported{cause: NotMarkov{…}}`; an
  `ExpansionStop` SHALL return `Stopped` with `StatisticalStop::Expansion`; a
  budget reached SHALL return `Stopped` with `StatisticalStop::Limit` naming
  it (FR-191).
- If a sample stops with `SampleStop::TotalAboveDrawRange`, then the run
  SHALL stop and return `Unsupported{cause: TotalAboveDrawRange{total}}`, which
  FR-192 settles as `unsupported` with the kebab-case cause
  `total-above-draw-range{total}`, `total` a decimal string (FSpec
  FR-181-AC-14, FR-331).
- If a sample stops with `SampleStop::GeneratorMismatch`, then EN-4 SHALL
  refuse with `StatisticalRefusal`'s `GeneratorMismatch`. A refusal carries no
  provenance, including one raised after draws: it is a function of the
  request, so repeating the request reproduces it.
- The outcome SHALL be a function of the subject, the claim, the method,
  `min_cycles`, the seed, the sampler and the limits.
- The EN-4 provider manifest SHALL be the one FR-280 states, and EN-4 SHALL
  register through FR-075.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-189-AC-1 | `P95` (ADR-024 §7.2) with Okamoto runs one test of `N = 23,026` samples, each of at most 11 positions, and settles `Completed` Accepted with an interval of half-width `1/100` whose lower end is at least `19/20`; the same claim at `<= 2 ms` settles Rejected with an interval whose upper end is below `19/20`. With SPRT, at `5 ms` it settles Accepted and at `2 ms` Rejected, each with a sample count below 23,026. | Test (TC-624) |
| FR-189-AC-2 | The Okamoto sample count is computed exactly with conservative rounding: `N = 23,026` for `α = β = 1/100`, `ι = 1/100`, `m = 1`, and `N = 26,492` for `m = 2`. The SPRT thresholds for `α' = β' = 1/100` are rationals `T+ >= ln 100` and `T- <= -ln 100` within FSpec's stated precision of them. Two runs with the same request give equal outcomes. | Test (TC-624) |
| FR-189-AC-3 | A two-initial-state variant of `Service` runs `m = 2` tests, each with `α' = β' = 1/200`, sample `i` of test `j` at trace index `2i + j`. A variant with two symmetric servers under an admitted symmetry declaration runs `m = 1`, with a workload that weights each of its operations equally and with one whose operation weights differ from one another. | Test (TC-624) |
| FR-189-AC-4 | A quantile claim over a variant of `Service` whose `request` sets `phase = Busy` with probability `1/2` (a random parameter) and otherwise stays `Idle` counts only activated samples: with Okamoto the result has `samples = 23,026` and `draws > samples`. A censored sample (no `Done` within the window) counts as exceeding the threshold. `quantile 0.5 of (M) >= 3` (`M` is a placeholder for the claim's parenthesised measure) reduces to the event `M < 3` with the strict bound `< 1/2`; over a variant where `M` is 1 or 3 with probability 1/2 each, `Pr(M < 3) = 1/2`, so the reduced bound is false, as the claim is (its 1/2-quantile is 1). | Test (TC-624) |
| FR-189-AC-5 | The ADR-024 §7.1 `NoFault` claim with Okamoto at `indifference 0.0005` computes `N = 9,210,341`. A `Health` variant with a non-unique post-state returns `Unsupported` with cause `NotMarkov`; a variant with a refused contract conjunction settles that test Undecided, `UndecidedSuccessor`, and one whose conjunction has no value settles it Rejected with the undefined contract (FR-189-AC-21); a `mean of` claim with SPRT is refused `NotStatistical`. | Test (TC-624) |
| FR-189-AC-6 | Over a `Coin` model (object `c` with `v: Int[0, 1]`, initially 0, in a population `coins` bounded to 1; operation `drop(b: Int[0, 1])` with `random Coin::drop(b) ~ { 0: 1, 1: 1 };` and postcondition `count(o in M::coins where true) = b`, so that `drop` with `b = 0` deletes the coin; workload weight `drop` 1) and the claim `probability >= 0.5 [ always[0,3] holds(c.v = 0) ]` over `(c: M::Coin)` with `alpha 0.01, beta 0.01, indifference 0.1`, Okamoto and seed 7, the test decides Rejected at the first sample in trace-index order whose path takes `drop` with `b = 0`, draws no further sample, and carries `UndefinedEvaluation` naming that sample's test index 0, its trace index and the first position after a `drop` with `b = 0`, cause `absent-key`; the claim settles `Completed` Rejected. | Test (TC-640) |
| FR-189-AC-7 | Over a `Wide` model (object `w` with `v: Boolean`, initially false; operation `spin(x: Boolean)` with `random Wide::spin(x) ~ { true: 1, false: 115792089237316195423570985008687907853269984665640564039457584007913129639936 };` (that decimal is 2^256) and postcondition `self.v = x`; workload weight `spin` 1) and the claim `probability >= 0.5 [ always[0,3] holds(w.v or not w.v) ]` with `alpha 0.01, beta 0.01, indifference 0.1`, one initial state so `m = 1`, Okamoto and seed 7, the run stops at the first sample and returns `Unsupported` with cause `TotalAboveDrawRange{total}` and `total` `2^256 + 1`; the claim settles `unsupported` with cause `total-above-draw-range` and `total` `"115792089237316195423570985008687907853269984665640564039457584007913129639937"` (FSpec TC-354 SM-09). | Test (TC-624) |
| FR-189-AC-8 | Through the `ClaimSampler` seam, with a stub whose undefined sample is `Undefined` at position 0 with cause `division-by-zero`, over the claim `probability >= 1/2` with `indifference 0.1` and Okamoto: when the first sample is undefined, the one test is Rejected with `estimate` `None`, `samples` 0 and `undefined` naming test 0, trace index 0, position 0; the verdict is Rejected and its `estimate` is `None`. With two tests, one per initial state, where test 0 samples a true event and test 1 is undefined, test 0's Accepted result is kept beside test 1's Rejected one and the verdict is Rejected. | Test (TC-624) |
| FR-189-AC-9 | Over `Service` with the claim `P95` and Okamoto, a test ended by an undefined second sample (the second sample's event evaluated undefined) has `estimate` the first sample's value (`0` or `1`) and no `interval`; a decided Okamoto test has an `interval` and an SPRT test has none; a mean-of-fraction test ended the same way has the first sample as its estimate; and a regenerative `LongRun` test that ends before its first positive-weight cycle has `estimate` `None`. | Test (TC-624) |
| FR-189-AC-10 | Through the `BehaviourSampler` seam, with the SPRT method over a claim `>= 19/20` (so no Okamoto sample count applies), tests with these (decision, estimate) pairs give the verdict's `estimate` of: Rejected `9/10` and Rejected `4/5` the test at `4/5`; Rejected `9/10` and Rejected `9/10` the test at index 0; Accepted `97/100` and Rejected with no estimate (test 1, since an undefined test stops the run) the test with no estimate; Undecided `19/20` and Accepted `99/100` the Undecided test; Accepted `97/100` and Accepted `99/100` the test at `97/100`; for a claim `<= 1/20` Accepted `1/100` and Accepted `3/100` the test at `3/100`; for a quantile `>= 3` claim reduced to `< 1/2` with estimates `2/5` and `9/20` the test at `9/20`. | Test (TC-624) |
| FR-189-AC-11 | A request whose subject has an empty `initial` list is refused `NoInitialState`, and FR-192 settles it `inconclusive` with the cause `no-initial-state`; it is never Accepted. | Test (TC-624) |
| FR-189-AC-12 | The activation variant of FR-189-AC-4 with the activation probability 0 and `max_draws` 1,000 stops `MaxDraws` with 0 samples counted and no decision. | Test (TC-624) |
| FR-189-AC-13 | A sampler stub that returns event samples for a mean-of-fraction claim with Okamoto, `θ = 1/2`, `α = β = 1/3` and `ι = 2/5` and a non-strict bound (a strict `Below` bound on a mean of a fraction is refused `StrictBound`) (so `N = ⌈ln 3 / (2ι²)⌉ = ⌈3.43⌉ = 4`), 3 holding of the 4 counted, gives the estimate `3/4` and no refusal. | Test (TC-624) |
| FR-189-AC-14 | A regenerative request over two tests with `max_draws` `u64::MAX` is not refused `TraceIndexRange`, and the same `max_draws` under Okamoto with two tests is. | Test (TC-624) |
| FR-189-AC-15 | Through the `BehaviourSampler` seam, a quantile `<= 3` claim at `q = 1/2` over 4 counted samples (the stub ends the test after exactly 4 counted samples) with `M` values 1, 3, 2, 5 gives the test `quantile` `Value(2)`; at `q = 9/10` with the samples 1, 3, 2 and one censored sample, the rank `⌈36/10⌉ = 4` lies among the censored samples and `quantile` is `Censored`; at `q = 1/2` the same samples give `Value(2)`. With `M` of type `Quantity<ms>`, threshold `3 ms` and samples `1 ms`, `3 ms`, `2 ms`, `5 ms` at `q = 1/2`, the test quantile is `Value(2)` interpreted in `ms` by the checked reward type and canonically stored as `2/1`; it is not `1/500 s`. In another run with `q = 1/2` and samples `1 ms`, `1.50 ms`, `2 ms`, `5 ms`, the quantile is `Value(3/2)`; replacing `1.50 ms` with the equivalent `rational(3, 2) ms` gives the same exact rational value. With a quantity reward whose unit is `ms`, a threshold of `0.005 s` reaches EN-4 as `5 ms` under FR-186's exact conversion rule. A `1 s` support value for a `Quantity<ms>` parameter is refused `value-outside-type` as FR-185-AC-8 requires, and a threshold `5 m` for the time reward is refused `ill_typed`/`unit-mismatch` as FR-186-AC-2 requires, each before EN-4 draws a sample. A `P95` probability-bound test and a quantile test that has no estimate, because it counted no sample, have `quantile` absent. | Test (TC-624) |
| FR-189-AC-16 | A sampler stub that returns `k` holding samples of `N = 231` for a claim `probability >= 9/10` with `α = β = 1/100`, `ι = 1/10` and `m = 1`, under `StatisticalMethod::ClopperPearson`, settles the test Accepted at `k` = 231 and 219, Undecided (`IndifferenceRegion`) at 218 and 197, and Rejected at 196 and 184, while `Okamoto` on the same stub accepts only at 231 and rejects only at 184; at `k = 219` the exact Clopper–Pearson ends, each truncated after 20 digits, are `0.90351472792271070929…` (lower) and `0.97621175445884490995…` (upper), and the reported lower end is at most the exact lower end and within `2^-64` of it, and the reported upper end at least the exact upper end and within `2^-64` of it, and the basis records `ClopperPearson` with coverage `FiniteSample`. A mean-of-fraction claim and a long-run fraction claim with `ClopperPearson` refuse `NotStatistical` before any sample is drawn. | Test (TC-624) |
| FR-189-AC-17 | Over AC-6's `Coin` model and claim `over (c: M::Coin)`, with the universe of `coins` `[k]` and one initial state that holds no object, the request is refused `NoInstance` before any sample is drawn, and FR-192 settles it `inconclusive` with the cause `no-instance`, never Accepted. With the same universe and an empty `initial` list it is refused `NoInitialState`, not `NoInstance`. | Test (TC-624) |
| FR-189-AC-18 | Over AC-17's `Coin` claim with an empty `initial` list and no universe for `coins`, the request is refused `RequiresBound` naming it, never `NoInitialState`. | Test (TC-624) |
| FR-189-AC-19 | Over FR-125-AC-13's records, an `Animal` under `c` in `animals` and a `Dog` under `c` in `dogs`, a claim over `Animal` is refused `conflicting-identity` naming `c` and both types before any sample is drawn, with no terminal result; with the universe of a third overlapping population removed it is refused `RequiresBound`. | Test (TC-624) |
| FR-189-AC-20 | A claim under every scheduler over an empty `initial` list is refused `EveryScheduler`, not `NoInitialState`. | Test (TC-624) |
| FR-189-AC-21 | Over the `Cell` model whose `inc` precondition `undefined_remainder(1 - self.v) >= 0` has no value at the reachable state `v = 1`: a sampled walk that reaches that state (ADR-018 UE-6) settles the claim `Rejected` with an undefined evaluation whose locus is the contract clause `CanInc`, even when the claim `always[0,2] holds(c.v >= 0)` reads only positions that are defined; the walk stops at the undefined conjunction (`SampleStop::UndefinedContract`). A refused conjunction stays an undecided successor. A timed window stays undecided (QSL-3546). | Test (TC-624) |

## Dependencies

- ADR-024 ST-1 to ST-6, ST-9, ST-10, RX-1, RP-1; ADR-011 §1 and §6.1 (S6c,
  E10, layer A) as ADR-024 and ADR-029 CB-3 amend them; ADR-018 SM-1.
- [FR-075](FR-075-compute-candidates-from-registered-backends.md),
  [FR-186](FR-186-check-probabilistic-claim-forms-at-s3.md),
  [FR-187](FR-187-give-model-transitions-step-probabilities-and-rewards.md),
  [FR-188](FR-188-draw-weighted-choices-with-the-fspec-sampler.md),
  [FR-120](FR-120-simulate-a-checked-package-s-state-family.md),
  [FR-280](FR-280-serve-the-driver-s-lower-generate-and-prove-operations.md)
  (EN-4's provider manifest).
- FR-190 adds the regenerative method, FR-191 the limits and
  reproducibility, FR-192 settlement, FR-193 sampled witnesses.

## References

- FSpec half, which owns the normative statistical methods and the rational
  bounds for logarithms, square roots and normal quantiles: FSpec FR-408
  (Linear STD-137), and FSpec FR-410's statistical result and quantity-unit
  context.
- Owning ticket: Linear QSL-371.

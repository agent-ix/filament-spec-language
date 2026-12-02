---
id: FR-922
title: "Certify strict-clock verdicts over clock regions"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-023
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-204
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-920
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-921
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-752
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-038
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-421
    type: depends_on
---
# FR-922: Certify strict-clock verdicts over clock regions

## Description

When a guard, time invariant, timed interval or elapsed comparison of a timed
claim is strict, EN-5 SHALL decide the claim over the region MDP (FR-204
Admission), certify it with a `route: "region"` document (FR-920), and the
checker SHALL rebuild the region MDP itself (FR-921). The digital MDP gives a
wrong value once a constraint is strict: a guard `x > 1` excludes the delay 1
that digital clocks would take, so the strict case has its own route and its
own certificate.

When FR-204 Admission "Route" does not give a claim the digital MDP, EN-5
SHALL decide it over the region MDP in the same way, with a `route: "region"`
document, even when every constraint is closed (FR-204-AC-26, ADR-038).

## Use case

With `send` guarded `self.x > 1 ms`, `Retx`'s best scheduler sends just after
each 1 ms, fitting three attempts, not four, in 4 ms. The maximum is
`999/1000`, which the region MDP attains; the digital value `9999/10000` is
unsound, and the checker rejects a certificate that states it.

## Inputs

- A timed claim with a strict constraint and EN-5's region result.

## Outputs

- A `route: "region"` document, or for an expected-elapsed form a
  boundary-region one; FR-921's check result.

## Behavior

- Except for the proved reset-position projection below, the region MDP's
  states SHALL be FR-920's region keys. A delay move SHALL
  go from a region to its time successor and be admissible when the time
  invariants hold on the successor and the state is not urgent; a discrete
  move SHALL apply its guard to the region, which decides each
  diagonal-free constraint exactly, and a reset SHALL set the clock's integer
  part to the scaled reset value and its fraction to `"0"`.
- An infimum or supremum that no dense scheduler attains (a delay "just
  after 1 ms") SHALL be certified as an unattained bound: the certificate
  states the value and `attained: false`. FR-203's comparison of a value with a
  threshold applies, with the strictness decided by attainment: an attained
  value `v` meets `<= c`, `< c`, `>= c` and `> c` as FR-203 compares `v` with
  `c`; an unattained supremum `S` meets "at most S" and "less than S" and fails
  "at least S" and "greater than S"; an unattained infimum `I` meets "at least
  I" and "greater than I" and fails "at most I" and "less than I". A
  refutation at or beyond the bound carries any concrete run; a refutation
  strictly inside `(I, S)` carries a concrete run whose recomputed value
  crosses the threshold.
- A refutation of an expected-elapsed claim SHALL carry a finite induced
  Markov chain: states with exact rational clock valuations, for each state
  its chosen exact rational delay and its branches (target state, exact
  rational probability), and the claimed value of the initial state. The
  checker SHALL rebuild the chain through the timed system's own delay, guard
  and reset semantics, require each stated target to equal the recomputed one,
  solve the chain's expected elapsed time itself in exact rationals, and
  compare the solved value with the threshold under the claim's strictness. A
  chain with one branch of probability 1 per state and no cycle is the path
  case. A chain beyond a limit settles `incomplete` through `LimitReached`
  naming the setting.
- Expected-elapsed forms SHALL use boundary-region keys: the region MDP's
  states paired with corners, each delay edge carrying the exact elapsed time
  between corners, whose minimum and maximum are the dense infimum and
  supremum.
- A claim whose reason for the region route is a strict constraint
  (`Region(Strict)` in the route admission table) SHALL be decided by the
  region product when its form is a plain deadline event (FR-196-AC-22; the
  digital product with the region successor), an expected elapsed time
  (boundary regions above) or an elapsed quantile over free delays, and for
  every other form (an elapsed measure over given delays, a labelled formula)
  by the grid walk below. The grid-walk verdict is only as sound as the dense
  oracle rows that pin it. A strict claim with a second cause takes the grid
  walk only for these causes, which `STRICT_GRID_WALK` declares as data: a
  time-lock, another formula, a single window not opening at zero, and
  another elapsed measure. The region route's clock unit SHALL be the plain
  LCD of the model's clock constants and of the time constants the claim
  compares with a clock (a deadline bound, an elapsed window, a quantile
  threshold); an expected-value threshold is compared with the solved value as
  an exact rational and SHALL NOT refine the unit (the region count is linear
  in the unit, so a threshold of `3.999 ms` over constants 1 and 2 would build
  4002 regions per discrete state where `4 ms` builds 6).

  The strict two-clock subject A (FR-922-AC-4) pins strictness alone. Every
  other strict claim with a second cause (mixed
  delays, fairness, an unweighted time fraction, a delay weight, a later
  position) takes that cause's outcome, `incomplete` or declined. A nested
  timed window (a timed `eventually` or `always` whose operand is another,
  nested to any depth over one state predicate) has its own cause, built over
  free or given delays under every scheduler, closed or strict. A single
  window not opening at zero is additionally built over given delays under a
  workload, with the same actual-position semantics (FR-204-AC-47). A given
  race advances once by its least drawn delay and orders minimum ties by the
  scheduler or workload; delay passage is no predicate position. On the walk
  every bounded-window formula other
  than a plain deadline event is read by FR-196's window monitor: a delay of
  one grid tick advances each obligation clock and reads no predicate. The
  walk represents a window state's region only while its live clocks, model
  and obligation clocks together, hold fewer distinct fractional parts than
  the grid's subdivisions less one, so that a later position can still take
  a fraction of its own; the checker refuses a document whose product
  reaches an undecided window state at that bound rather than certify an
  inexact walk. The time-lock rows read a locked run as FSpec FR-416 "How
  claims read a time-lock" states (ADR-038 RL-7):
  `row_3468_time_lock_closed_early_routes` and
  `row_3468_time_lock_closed_later_routes` are live.
- Remaining gaps against ADR-038 RL-3 (a walk over a finer grid settles no
  exact probabilistic timed claim), each a grid walk on this head: the window
  monitor's obligation-clock walk (QSL-4210); the checker's plain-deadline
  walk, the producer's default-branch walk and the idle-ready/idle-delayed
  walk of a form with no tail rule (QSL-4211). No wrong verdict is known on
  them; a wrong verdict there is a defect closed by those tickets, and the
  grid walk is not checked against the dense oracle for a claim outside the
  oracle rows.
- EN-5 SHALL build a region product only within three limits, each a setting
  of FR-255: `exact_prob.max_clocks` (the clock count, default 10 clocks),
  `exact_prob.max_clock_scale` (the plain LCD scale of the
  constraint constants, default 1048576 ticks per base unit) and
  `exact_prob.max_clock_cap` (the largest constraint constant, default 1048576
  ticks). A subject over one of them SHALL settle `incomplete` through
  `LimitReached`, naming that setting and its bound, before any state is built
  and never as a verdict. The clock count is the model's clocks plus the
  obligation clocks the claim adds, checked at every product state: for a
  window monitor, the distinct obligation clocks of that state's residual.
- The checker SHALL refuse `ObjectiveMismatch` for a digital document over a
  claim the region route decides (FR-204 Admission "Route"), and for a region
  document over a claim the digital route decides.

### Strict long-run endpoint realization

For [FR-204](FR-204-check-probabilistic-timed-automata-through-digital-clocks.md)'s
class R, the region route SHALL use
[FR-196](FR-196-build-the-probabilistic-product.md)'s finite reset-position
endpoint projection, not raw subdivision states or a finer clock grid. The
producer and checker SHALL establish the whole interval law before using its
one-sided closure endpoint. A different singleton boundary law remains a
separate choice.

An excluded stationary delay does not establish nonattainment of a long-run
bound. The producer SHALL certify a strict endpoint through
[FR-920](FR-920-emit-a-timed-product-probability-certificate.md)'s defined
history recipe; [FR-921](FR-921-check-a-timed-product-certificate-without-the-engine.md)
independently establishes feasibility and its ratio limit. A concrete
refutation SHALL replay actual legal rational delays and recompute the
induced chain's recurrent ratios. The ordinary expected-elapsed attainment
and witness rules above remain unchanged.

### General corner primitives

The General long-run graph SHALL retain the actual region separately from its
closure corner. On the current live coordinate family, a zero-duration
primitive goes only to the actual immediate time successor, preserving a
corner common to both regions. A unit-duration primitive stays in the same
actual region and advances every unsaturated corner coordinate by exactly one;
saturated coordinates remain at their canonical closure boundary `cap-1`.
Both endpoints must be corners of that region. Saturated-only and empty-live
plateaus therefore retain positive-duration self-loops. Neither primitive is
an actual source observation. Source invariants, urgency, commitment and
predicate-position rules remain separate required admission conditions.

Closing guards before establishing the actual region relation is forbidden:
from `0 < x < y < 1`, a corner `(1,1)` does not permit an operation requiring
`x = y = 1`, because no legal delay reaches that actual region. Producer and
checker SHALL derive these primitive relations independently with their
existing region owners, without a second clock kernel or endpoint clamping.

A discrete post SHALL map the actual region and its corner on the newly live
coordinate family. Every carry reads the old coordinate family simultaneously;
the qualified reset constants then override their destinations. Removing or
duplicating coordinates SHALL densely renumber the surviving fractional
classes while preserving their order and ties. A saturated copied coordinate
remains saturated only where the destination cap is no greater than its source
cap, and its corner uses the destination's own `cap-1`. A larger destination cap
cannot recover an age discarded by saturation. A newly live coordinate without
a qualified old-coordinate source or reset cannot be invented as zero.

### U0 elapsed correspondence and selected-side attainment

For [FR-198](FR-198-decide-unbounded-reachability-and-expected-rewards.md)'s
U0 profile, EN-5 and the independent checker SHALL each establish that every
pretarget corner/control fragment between actual operation positions has the
same complete identity/draw/post law and total elapsed reward as the reset
root kernel's interval closure endpoints. The fragment's guards and laws are
read on the actual symbolic region, not its closure corner; a distinct
singleton law is not substituted for the interval law.

All unsaturated model clocks start together at zero after every operation.
A live applying upper-bound clock stays unsaturated throughout legal
pretarget waiting and fixes each compatible nonnegative corner difference.
Its differences telescope to the total operation delay. Internal delay
steps advance the ordered punctual/open cells even when their corner reward
is zero; no all-saturated pretarget self-successor is legal under the active
bound. Actual operation edges keep the original draw probability, cost zero
elapsed, and apply effective full resets after carries. Pure delay creates
no target observation. Both sides SHALL authenticate these facts on their
own complete construction before accepting numeric U0 evidence; a passing
representative, chosen path or selected policy is insufficient.

For the exact reset-root endpoint value vector V, a legal action is tight
when its total elapsed plus expected successor V equals V at its root.
EN-5 and the checker SHALL establish attainment over all included-endpoint
tight actions: start with all roots and targets, then repeatedly remove a
non-target root with no such action whose entire positive support remains
retained. The original initial root attains exactly when it remains. The
uniform all-policy properness bound ensures that a retained tight policy
reaches target almost surely and telescopes to V. Conversely, an attaining
history-dependent or randomized policy has zero expected nonnegative
Bellman slack (reverse the slack for maximum), so its reachable support
supplies a retained set. A same-law interval has elapsed slope one; a tight
legal delay is its appropriate included endpoint, not a missed interior
choice. Another included tight action may attain a value first found through
an excluded endpoint.

This U0 increment SHALL certify only the selected attained side, through the
existing ordinary document; it adds no attainment member or strict MeanTime
threshold syntax. A selected unattained side SHALL retain the existing
unbuilt fairness-region stop with no numeric verdict or accepted document.
The general unattained-bound and strict-comparison obligations above remain
required and unfinished for that side. An attainment scan stopped by limits
or cancellation retains its actual stop, not a finding of nonattainment.
Existing [FR-921](FR-921-check-a-timed-product-certificate-without-the-engine.md)
identity, route, completeness and arithmetic checks and the concrete witness
rules above continue to apply.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-922-AC-1 | `Retx` with the guard `self.x > 1 ms` over every scheduler: `Deadline` at 0.99 settles `proved`, `ExactValue{99/100}`, with a `region` document the checker accepts; `Max` (`probability <= 0.999`) settles `proved`, `ExactValue{999/1000}`, with a `region` document the checker accepts. | Test (TC-2491) |
| FR-922-AC-2 | AC-1's `Deadline` document with `route` set to `"digital"` is refused `ObjectiveMismatch`; the `Max` `exact` certificate with every value replaced by the corresponding value of the `>= 1 ms` guard's digital product, initial value `9999/10000`, is rejected `InequalityFails`, and the tampered item settles `inconclusive`, `CertificateRejected`. | Test (TC-2491) |
| FR-922-AC-3 | `MeanTime` with the guard `self.x > 1 ms` settles its maximum `20/9 ms` with a `boundary-region` document the checker accepts; the minimum is the infimum `10/9 ms`. | Test (TC-2491) |
| FR-922-AC-4 | On the subjects below the region MDP states the dense values, derived by hand for dense time and not by any grid. Subject A: clocks `x` and `y`; `first` is guarded `self.phase = 0 and self.x > 0 ms and self.x < 1 ms`, sets `phase` 1 and resets `x`; `third` is guarded `self.phase = 1 and self.x < 1 ms and self.y > 1 ms` and sets `late`; `y <= 3 ms` while `phase < 2`. Over every scheduler `eventually[0 ms, 4 ms] holds(late)` has maximum 1 (`first` at 0.5 ms, `third` at 1.2 ms) and minimum 0 (`third` never taken): `probability <= 0.999`, `probability <= 0.5` and `probability >= 0.001` each settle `refuted`. Subject B: `first` is guarded `self.x > 0 ms`, `third` as before, with `y < 1 ms` while `phase = 0` and `x < 1 ms` while `phase = 1`, so time diverges only through `third`: `probability >= 0.5` settles `proved`, `ExactValue{1}`. Subject C is B with `x <= 1 ms` in the guard of `third` and in the invariant, with the same result. | Test (TC-2491) |
| FR-922-AC-5 | With subject B's expected elapsed time (infimum 1 ms, supremum 2 ms, neither attained): "at most 2 ms", "less than 2 ms", "at least 1 ms" and "greater than 1 ms" settle `proved`; "at least 2 ms", "greater than 2 ms", "at most 1 ms" and "less than 1 ms" settle `refuted`. | Test (TC-2491) |
| FR-922-AC-6 | A refutation of an expected-elapsed claim carries a finite chain with exact rational delays and probabilities and its value; the checker accepts it only if its own recomputation of that value violates the claim. | Test (TC-2491) |
| FR-922-AC-7 | The checker recomputes the value of a refuting chain from the replayed chain alone; a chain whose stated value differs from the recomputed one, whose branch probabilities do not sum to 1, or whose stated state differs from the replayed state is refused. | Test (TC-2491) |
| FR-922-AC-8 | `Retx` with the guard `self.x > 1 ms` and `exact_prob.max_clocks` below its clock count settles `incomplete`, `LimitReached` naming `exact_prob.max_clocks` and its bound; with the bound equal to its clock count the claim builds and settles as in AC-1. The same holds for `exact_prob.max_clock_scale` against the plain LCD scale and `exact_prob.max_clock_cap` against the largest constraint constant. | Test (TC-2491) |
| FR-922-AC-9 | Over a subject whose one `step` sets `late` and runs after 2 ms and no later than 3 ms (guard `self.x > 2 ms` with the invariant `self.x <= 3 ms`, so it can run anywhere in (2, 3] ms) or at exactly 3 ms (guard `self.x >= 3 ms`), the public product builder builds the nested window `always[0 ms, 0 ms] eventually[2 ms, 2 ms] holds(not c.late)` with FR-196's window monitor, and the product's minimum at the initial state is `0`: position 0 is the only position at 0 ms and no position is at 2 ms (FSpec FR-416). It never gives the value `1` that reading a position at the 2 ms instant inside the delay would give. | Test (TC-2491) |
| FR-922-AC-10 | The checker walks a window claim only while its live clocks, model and obligation clocks together, hold fewer distinct fractional parts than `WINDOW_CLOCKS` (10) plus one: a state with 10 is walked and a state with 11 (ten model clocks with distinct fractions and the claim's obligation clock) is refused (`Unsupported`), never certified inexactly. `WINDOW_CLOCKS` is the checker's own limit, never read from the document or from `exact_prob.max_clocks`. With `exact_prob.max_clocks` raised above 10, a window claim whose product reaches such a state is built by the producer but settles without a verdict (neither `proved` nor `refuted`), while the same claim over nine clocks settles with its value. | Test (TC-2491) |
| FR-922-AC-11 | A singleton endpoint with a different post/draw law is not substituted for an interval's one-sided closure action. A fixed witness outside a strict guard is rejected; an honest rational interior policy whose recomputed ratio crosses the threshold is accepted. | Test |
| FR-922-AC-12 | In FR-204-AC-41, A delays tending to 1 from above and B=1 realize the long-run lower value 1/2 under the reset-epsilon recipe; A=3,B=1 realize maximum 3/4 under fixed/v1. The accepted bound is not classified unattained solely because a stationary A=1 is excluded. | Test |
| FR-922-AC-13 | In the region 0<x<y<1, the unit primitive maps corner (0,0) to (1,1), rejects (0,1) as a unit source, and preserves the actual region label. The zero primitive from (1,1) reaches only 0<x<1,y=1, never x=y=1. For a mixed saturated/open region only the open coordinate advances; saturated-only and empty-live regions retain unit self-loops. Invalid corners, mismatched dimensions and arithmetic overflow cannot create a primitive. Producer and independent checker satisfy the hand-computed cases. | Test |
| FR-922-AC-14 | A simultaneous swap of two open coordinates preserves their opposite order and swaps their corner coordinates; deleting a fraction class renumbers the survivor to class1. A reset overrides a carry and a freshly live reset coordinate has fraction0. Copying a saturated source to a smaller-cap destination uses that destination's cap-1 corner; copying it to a larger-cap destination, an uninitialized live coordinate, an invalid source corner or a mismatched map refuses. Producer and independent checker derive these post images separately. | Test |
| FR-922-AC-15 | In the two-clock `Reset` of FR-198-AC-11, change the send window to 1<x<=2 ms. The macro elapsed infimum is 2 ms and supremum 4 ms. Each side's pretarget corner fragments advance region order, including zero-reward corner steps, and their elapsed sums equal the tracking-clock endpoint delay; full operation resets return both corners to zero. No zero-cost control cycle, invented target position or zero-cost operation is accepted. The attained maximum can be certified with the unchanged ordinary document; the selected unattained minimum retains the unbuilt fairness-region stop. | Test |
| FR-922-AC-16 | In AC-15's strict-only fixture the legal-tight scan finds the minimum 2 ms unattained and maximum 4 ms attained; schedules choosing delay 1+epsilon have expectation 2+2epsilon, demonstrating the infimum without an unattained certificate in the current format. Add an identity enabled exactly at x=1 with the same 1/2 success law and full resets: minimum 2 ms is now attained and can be independently certified, even if the optimizer first examines the excluded endpoint of the original identity. Removing that legal identity restores the selected-minimum incomplete stop. No new field or `<`/`>` claim syntax is introduced, and a stopped scan is not classified as unattained. | Test |

## Dependencies

- [FR-204](FR-204-check-probabilistic-timed-automata-through-digital-clocks.md)
  Admission (strict constraints); FSpec FR-752.

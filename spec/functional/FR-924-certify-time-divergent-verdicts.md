---
id: FR-924
title: "Certify verdicts over time-divergent behaviours"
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
  - target: ix://agent-ix/filament-spec-language/ADR-026
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-753
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-038
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-416
    type: depends_on
---
# FR-924: Certify verdicts over time-divergent behaviours

## Description

EN-5 SHALL decide a timed claim over the time-divergent behaviours only
(FR-204 Admission, zero-delay cycles and time-locks) and certify it in
`timed-product/v1`; the checker SHALL find the zero-time end components and
the time-locks itself and apply FR-201's conditions to the product in which
each such component is one state with only its exits.

## Use case

`Retx` gains an operation `toggle` that is always enabled, takes no time and
flips `retried`. A scheduler that toggles forever at time 0 never delivers,
so the plain minimum condition would accept the value 0. That scheduler is
Zeno and not a behaviour; over the time-divergent schedulers the minimum of
`Deadline` stays `99/100`. The checker finds the toggle pairs, requires one
value per pair equal to its best exit, and rejects the Zeno certificate.

## Inputs

- A timed claim and EN-5's result.

## Outputs

- A `timed-product/v1` document; FR-921's check result.

## Behavior

- A zero-time action SHALL be one whose every outcome takes no time: a
  discrete move, a `WorkloadResolve`, a race won at delay 0, `IdleObserve`
  or `EnterIdleTail` (whose target is decided, so it is never inside a
  component). The checker SHALL compute, by its own end-component
  decomposition, the maximal end components of the rebuilt product whose
  actions are all zero-time and whose states are undecided.
- All states of such a component SHALL carry one value. Its exits are the
  enabled actions at its states that are not actions of the component. For
  a minimum the value SHALL equal the least exit value, for a maximum the
  greatest, for an expected elapsed time the same with each exit's reward,
  and ranks SHALL be checked with the component as one state. Actions that
  stay in the component neither bound the value nor give progress.
- On the region route a positive-time action does not by itself make time
  diverge: a loop that resets one clock and delays it into a region below
  another clock's fraction returns to the same regions while the total delay
  converges. The checker SHALL apply the Alur–Dill progress condition: an end
  component is progressive when, for every clock entry of the key (the
  deadline and elapsed clocks included), an action of the component resets it,
  a delay of the component takes it across an integer boundary, or it is at
  its cap at a state of the component. Every maximal end component that is not
  progressive SHALL be checked as a zero-time component above, with one value
  and its exits; a progressive end component SHALL keep FR-201's plain
  conditions, because a scheduler may stay in it forever with time diverging.
  On the digital route every delay adds a whole unit, so every end component
  that holds a delay is progressive and only zero-time components collapse.
  The progress condition was chosen over a unit tick clock in the region key
  because it needs no extra key member and leaves digital keys unchanged.
- In a bounded-window product (FR-204 "Form shapes"), every residual is
  decided once time passes the formula's horizon, so a behaviour that stays
  in undecided states forever is Zeno. There the checker SHALL check every
  maximal end component whose states are all undecided as a zero-time
  component above, whatever its delays, in place of the progress condition
  (FR-196 "Idle tail of a timed window monitor", item 7).
- A component with no exit, and a state with no admissible delay and no
  enabled discrete move, SHALL be a time-lock: a terminal state, read for the
  objective as FSpec FR-416 "How claims read a time-lock" states: value 0 for
  an event not yet met, value 1 for an `always` that the positions read
  satisfy, and an expected-until whose target the run has not reached is
  +infinity (FSpec FR-407).

### Reset-position long-run progress

For [FR-204](FR-204-check-probabilistic-timed-automata-through-digital-clocks.md)'s
class R, the checker SHALL establish progress on
[FR-196](FR-196-build-the-probabilistic-product.md)'s actual three-stage
projection. With delta=tau/3 it SHALL derive q_R=0, q_B=-2*delta and
q_D=-delta. Each internal R-to-B edge has total elapsed d>=tau and
`d+q_B-q_R>=delta`; each B-to-D and D-to-R has zero elapsed and q increase
delta. All chance outcomes of B have the same q_D, so this holds in
conditional expectation as well. The potentials are bounded on the finite
checked graph. Finite bias and this drift give the transversality argument of
[ADR-038](../decisions/ADR-038-one-timed-run-layer-and-route-admission.md).

The checker SHALL NOT apply this stage-count proof to raw d=0 moves,
arbitrarily fine delay subdivision, extra pending loops or terminal idle
observations. It SHALL classify terminal payoff/flow-to-lock choices under
the existing lock and idle-tail meaning. R's positive per-operation premise
does not replace the general almost-sure divergence rule or authorize
dropping an authored zero-time operation. Failure of that staged premise
leaves the required general route unavailable as FR-204 states.

### Numerical elapsed-policy progress

When a finite elapsed graph contains schedulable zero-time policies, the
producer SHALL distinguish those policies from the original source's locks.
It SHALL retain their exits and establish positive elapsed in every reachable
bottom class of a selected finite sharp controller. A zero-time tight action
at every state alone does not establish this progress. A closed zero-time
graph that the source has not classified as locked SHALL NOT be assigned a
lock value by the numerical optimizer.

For the General envelope, actual-observation recurrence and authored fairness
SHALL be established on the accepting covered component. The gain-optimal
transported core may omit observations or fairness visits, but every recurrent
core class retains positive elapsed and the common component gain. A positive
full-component cover SHALL produce finite controllers satisfying observation,
fairness and elapsed progress and converging to that gain. Each controller's
positive elapsed rate is established before its geometric error budget is
chosen. A component with no observation-preserving recurrent cover offers only
its original exits; a virtual wait loop alone supplies no stay value. This is
the component/core distinction of FSpec FR-725-AC-22.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-924-AC-1 | `Retx` (guard `self.x >= 1 ms`, reset) with `toggle` (pre `true`, post `self.retried = not self.retried`): `Deadline` at 0.99 over every scheduler settles `proved`, `ExactValue{99/100}`, with a document the checker accepts in which the two states of each toggle pair carry one value; `Max` settles `ExactValue{9999/10000}`. | Test (TC-2493) |
| FR-924-AC-2 | AC-1's `Deadline` item, every certificate value strictly between 0 and 1 set to 0 (the toggle-forever value), settles `inconclusive`, `CertificateRejected`, rule `InequalityFails` at a state of a toggle component. | Test (TC-2493) |
| FR-924-AC-3 | `probabilistic MeanLow using inf on M over (c: M::Call) under every scheduler on origin { expected elapsed until holds(c.late) >= 1 ms }` over `Retx` settles `proved` on the minimum `10/9 ms`; the item whose `exact` certificate has the initial value set to `1 ms` (the retry cycle, which holds delays, read as taking no time) settles `inconclusive`, `CertificateRejected`, rule `InequalityFails`. | Test (TC-2493) |
| FR-924-AC-4 | The `Retx` variant whose `send` has no guard and no reset (FR-204-AC-16): `Deadline` settles `proved`, `ExactValue{1}`, with a document the checker accepts, no component made transient, because every action leaves its zero-time cycle with positive probability. | Test (TC-2493) |
| FR-924-AC-5 | `Retx` under `One` with `delay M::Call::send ~ discrete { 5 ms: 1 };` (FR-204-AC-17) is time-locked at its initial state: `UnderMax` (`probability <= 0.999`) settles `proved`, `ExactValue{0}`, with a document the checker accepts; the item with that state's value set to 1 settles `inconclusive`, `CertificateRejected`, rule `InequalityFails`. | Test (TC-2493) |
| FR-924-AC-6 | `Retx` (guard `self.x >= 1 ms`, reset) with a second clock `y` and an operation `again`, guarded `not self.late and self.y < 1 ms` and setting `self.y = 0 ms`, whose strict guard selects the region route: `Deadline` at 0.99 over every scheduler settles `proved`, `ExactValue{99/100}`, with an accepted `region` certificate. The loop "reset `y`, delay into `0 < frac(y) < frac(x)`, reset `y`" crosses no integer for `x` and is not progressive; the item whose `exact` certificate has every value strictly between 0 and 1 set to 0 settles `inconclusive`, `CertificateRejected`, rule `InequalityFails`. | Test (TC-2493) |
| FR-924-AC-7 | On the checked R/B/D/R expansion, q=(0,-2*tau/3,-tau/3) gives drift at least tau/3 on every internal edge, with elapsed charged only to R/B. An added zero-duration subdivision self-edge or pending loop fails this construction rather than falsely passing progress. | Test |
| FR-924-AC-8 | Terminal idle observations are not counted as positive-time operation stages; lock payoffs remain 0. Adding a schedulable zero-time operation prevents the R premise and cannot be hidden as a delay subdivision. | Test |
| FR-924-AC-9 | FR-199-AC-9's zero-self choices are not selected as sharp elapsed policies, and FR-199-AC-10's zero MEC is routed through its stochastic exit without a stay value. The corresponding closed zero graph retains no-progress nonadmission until independently classified by the source. | Test |
| FR-924-AC-10 | A General accepting component has a positive elapsed, actual-operation/qualified-idle observation and authored-fairness cover. Its transported positive-elapsed optimal core may omit observations or fairness; independently derived finite covered controllers approach the common gain, each with a positive elapsed rate established before choosing geometric perturbations. The Timer-return cycles with true N and false1 retain upper envelope1 as N grows; the one-way quiescent clock-P source with no return retains lower=upper0. A wait-only component without a recurrent observation cover offers its original exits and no stay value. Infinite accounting waits, redraws or zero-only policies cannot stand in for source observations or physical locks. The fair density-zero excursion of FR-204-AC-51 retains envelope1. | Test |

## Dependencies

- [FR-204](FR-204-check-probabilistic-timed-automata-through-digital-clocks.md)
  Admission; ADR-026 TS-4, TS-5, TD-2; FSpec FR-753.

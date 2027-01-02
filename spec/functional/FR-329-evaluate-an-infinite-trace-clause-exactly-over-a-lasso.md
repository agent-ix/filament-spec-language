---
id: FR-329
title: "Evaluate an infinite-trace clause exactly over a fair lasso"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-033
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-014
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-027
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-101
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-123
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-125
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-327
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-161
    type: depends_on
---
# FR-329: Evaluate an infinite-trace clause exactly over a fair lasso

## Description

When the TemporalTrace evaluator (FR-327) evaluates a clause under
`filament.temporal.infinite-trace/v1` over a lasso, it SHALL first check the
lasso against the clause's fairness set, refuse a lasso that is not an
admitted trace, and evaluate a fair lasso exactly (ADR-014 §5 A-4). It SHALL
read positions past the represented lasso by ADR-018 SM-8, including past
operators and interval operators (IV-2). This lasso evaluation is the
semantics that the model checker's refutations are replayed through
(ADR-018 SM-1, SM-7). Under a bounded profile, the evaluator SHALL read a
lasso in one case only: a `Lasso::Model` over a protocol subject whose loop
has no counted step (ADR-027 PB-3), with the same exact evaluation and the
interval distance the protocol counts, and SHALL refuse every other lasso.

## Use case

An engineer has a lasso-shaped counterexample from a tool, or a recorded
run that settles into a loop, and an infinite-trace claim with a
"once ... before" condition. The evaluator decides the claim on that lasso
exactly, including a past condition that looks back into the prefix, and
refuses a lasso that the claim's fairness premise excludes, so an unfair
loop is never reported as a violation.

## Inputs

- A `CheckedTemporalClause` under infinite-trace (FR-326, FR-123), with its
  fairness set; or one under a bounded profile, read only over a zero-counted
  protocol lasso (Behavior, "Bounded-profile clause over a zero-counted
  loop").
- A lasso, one of:
  - `Lasso::Observed{prefix: Vec<Observation>, loop: Vec<Observation>}`:
    FR-106-admitted observations;
  - `Lasso::Model{subject, initial, prefix: Vec<ModelStep>, loop:
    Vec<ModelStep>}`: a model subject (FR-125), the index of an initial
    state, and steps as FR-128 states them (transition identity and
    post-state).
- The `over` binding, caller-owned evaluation value/search/live-frame/storage
  bounds, the finite operation deadline and the caller's `Cancel` handle.
  Temporal node-position visits use their discrete S6a-owned
  `temporal_evidence.evaluation_steps` count (ADR-014 TR-5).

## Outputs

- `Completed(true)` (`tested`, evidence for this lasso only);
  `Completed(false)` (violation) with the `TemporalPosition` of the first
  activation that evaluated false; `Undefined` (violation) as FR-327
  states, reading every unrolled position; or `Incomplete` with the common
  `StopRecord` and no truth value.
- A refusal `invalid_runtime_input`/`invalid-value`, with no truth value,
  for a malformed lasso, or a `Lasso::Model` that is unfair.
- A refusal `unsupported_construct`/`expression-form`, with no truth value,
  for a lasso under a bounded profile other than a zero-counted protocol
  lasso.
- `MissingFairnessPremise{constraint}` (O-16 unsupported), with no truth
  value, for a `Lasso::Observed` and a non-empty fairness set.

## Behavior

### Lasso shape

- A lasso SHALL be a prefix of `n >= 0` positions and a loop of `L >= 1`
  positions; position `n + L` re-enters position `n`. When `L = 0`, the
  evaluator SHALL refuse `invalid_runtime_input`/`invalid-value`.
- For `Lasso::Model`, the evaluator SHALL reconstruct each position by
  re-executing its step through FR-120's `ModelSystem` with FR-101 `replay`
  from the named initial state, as FR-128 does, and SHALL refuse
  `invalid_runtime_input`/`invalid-value` when the loop's last post-state is
  not the loop's entry state or a step's transition is not enabled.

### Fairness

- For a `Lasso::Model`, the evaluator SHALL decide whether the lasso is
  fair for each constraint of the clause's fairness set, of either kind, by
  FSpec FR-362's lasso rule, reading a constraint as taken at a loop step
  whose transition identity belongs to it (ADR-018 FA-1) and as enabled at
  a loop position where ADR-018 FA-2 holds, computed through FR-120's
  `ModelSystem`.
- When the lasso is unfair for any constraint of the clause's fairness set,
  the evaluator SHALL refuse `invalid_runtime_input`/`invalid-value`, naming
  the constraint.
- When the clause's fairness set is non-empty and the lasso is
  `Lasso::Observed`, the evaluator SHALL return
  `MissingFairnessPremise{constraint}` naming the first constraint of the
  checked fairness set, and SHALL evaluate no formula: observations carry
  no transition identity or enabledness, so the fairness premise is missing
  (FSpec FR-362, wire cause `unsupported_projection`/
  `missing-fairness-premise`). It maps to O-16 unsupported.

### Exact evaluation (ADR-018 SM-8)

- State reads SHALL wrap: position `p >= n` reads the observation of
  position `n + ((p - n) mod L)`.
- The evaluator SHALL compute each subformula's past reach `R`: 0 for an
  atom; the largest operand reach for a Boolean or future operator; `R + b`
  for a past interval operator with upper bound `b`, taking the larger
  operand reach for `since[a,b]` and `triggered[a,b]`; the largest operand
  reach plus `L` for an unbounded `once`, `historically`, `since` or
  `triggered`; and the largest operand reach plus `a + L` for a past
  `[a,*]` operator.
- It SHALL unroll the loop `m = ceil(R(φ) / L) + 1` times, evaluate every
  subformula over the `n + m × L` unrolled positions with past operators
  reading back to position 0 and atoms false before it, and read a
  subformula at a position past the unrolled positions at the last unrolled
  loop copy congruent to it modulo `L`.
- Future interval operators SHALL have FSpec FR-091's offset meaning over
  the infinite lasso; every future position exists, so no closed-boundary
  rule applies (ADR-018 IV-2). An `[a,*]` operator SHALL have the limit of
  that meaning: `p until[a,*] q` holds when `q` holds at some `j >= i+a` and
  `p` at every `k` with `i+a <= k < j`, and `p since[a,*] q` holds when `q`
  holds at some `j <= i-a` and `p` at every `k` with `j < k <= i-a`.
- The evaluator SHALL increment its discrete `temporal_evidence.evaluation_steps`
  count once per (node, position) visit. Reaching that bound, a value/search/
  storage bound, the finite deadline or cancellation SHALL return the common
  `StopRecord` and no truth value; no shared work total is exposed.

### Bounded-profile clause over a zero-counted loop

- Under a bounded profile, the evaluator SHALL read a lasso only when the
  lasso is a `Lasso::Model` over a protocol subject (ADR-027) and no step of
  its loop, and no step that closes the loop, is counted (ADR-027 PB-3: an
  operation, event, send or receive, or the terminal stutter step). For a
  checked protocol request this exception SHALL be carried by the C5
  `CompleteLoopObservation` and its checker-issued
  `ZeroCountProtocolAdmission` (FR-1097-AC-11), bound to that request and
  complete loop including closure. The evaluator SHALL NOT infer the
  exception from a single edge's uncounted flag.
- The first visit to the loop entry SHALL retain its original incoming
  observation. Each later pass SHALL read the closing transition and its own
  child at that entry. An equal cycle key does not replace the closing
  step's observation with the entry's incoming stem observation.
- Under a bounded profile, the evaluator SHALL refuse every other lasso with
  `unsupported_construct`/`expression-form` (`LassoUnderBoundedProfile`),
  with no truth value: every `Lasso::Observed` (an observation carries no
  step kind, so its steps are all counted), every `Lasso::Model` over a model
  subject (every step of which is counted, ADR-027 PB-3), and every
  `Lasso::Model` over a protocol subject whose loop has a counted step.
- FR-217 states the replay of a protocol lasso under a bounded profile whose
  loop has a counted step (the evaluator's refusal above settles it with no
  truth value there).
- A protocol-subject `Lasso::Model` is the lasso of FR-217: the evaluator
  SHALL rebuild each position by re-executing its step through
  `ProtocolSystem` (ADR-027 TS-1, PX-2) with FR-101 `replay` from the named initial
  state, steps being protocol transition identities with post-states,
  and SHALL refuse `invalid_runtime_input`/`invalid-value` when the loop's
  last post-state is not its entry state or a step is not enabled. The loop's
  last post-state is its entry state when the two have equal cycle keys for
  the clause's item (FR-205, "Cycle key"): a delivery index the clause does
  not read is compared canonically, and one it reads is compared as it is. A
  loop that duplicates on a channel whose delivery index the clause reads
  therefore never closes and is refused here; the item's only evidence over
  such loops is EN-1's bounded result (FR-205). The evaluator SHALL check
  that every step is enabled and that the loop closes before it checks
  fairness, so a loop that does not close is refused naming the step and
  never as unfair naming a constraint. A caller
  builds this lasso through FR-217's replay entry; the evaluator's own
  `Lasso::Model` input names a model subject (FR-125).
- The loop of a zero-counted lasso keeps the interval distance constant: the
  distance from a position before or in the loop to any later position
  reached through the loop does not grow.
- For `eventually[a, b] p` with `a >= 1` at an activation from which only the
  zero-counted loop remains, the evaluator SHALL evaluate the clause false,
  because no position lies at a distance in `[a, b]`. It reads positions by
  this FR's exact evaluation (SM-8 wrap, past reach and unrolling) with an
  interval measured in counted steps.
- The scheduler constraints of a protocol subject (ADR-027 PA-3, FR-212) apply
  to a bounded clause over such a lasso, as they do to an infinite-trace
  clause (FR-338): the evaluator SHALL read a scheduler constraint as taken at
  a loop step and enabled at a loop position by ADR-027 PA-2. A bounded clause
  carries no user fairness constraint (FR-123).
- When the zero-counted lasso is unfair for a scheduler constraint, the
  evaluator SHALL refuse `invalid_runtime_input`/`invalid-value`, naming the
  constraint. A protocol that declares `scheduling adversarial` has no
  scheduler constraint, so every zero-counted lasso is fair.
- When a fair zero-counted lasso leaves a bounded interval clause unmet, the
  evaluator SHALL return `Completed(false)` at the first activation that
  evaluated false, which is the non-progress refutation FR-338 returns.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-329-AC-1 | On the observed lasso with an empty prefix and loop `a.versionNumber` 0, 1, 2 (ADR-018 §6): `always eventually (holds(a.versionNumber = 0) and once[1,1] holds(a.versionNumber = 2))` is `Completed(true)`; `always eventually holds(a.versionNumber = 2)` is `Completed(true)`; `eventually always holds(a.versionNumber = 0)` is `Completed(false)` at position 0. | Test (TC-839) |
| FR-329-AC-2 | On the observed lasso with prefix `a.versionNumber` 5 and loop 0, 1, 2: `always (holds(a.versionNumber = 0) implies once holds(a.versionNumber = 5))` is `Completed(true)`, although no loop position holds 5; `always (holds(a.versionNumber = 0) implies once[1,1] holds(a.versionNumber = 2))` is `Completed(false)` at position 0, because position 1 reads position 0. | Test (TC-839) |
| FR-329-AC-3 | A lasso with an empty loop refuses `invalid_runtime_input`/`invalid-value`. A `Lasso::Model` whose last loop post-state differs from its entry state refuses the same way. | Test (TC-839) |
| FR-329-AC-4 | On ADR-018 §6's three-step `upd(a)` lasso as `Lasso::Model`, `always eventually holds(b.versionNumber = 2)` under `fair weak attemptUpdate` is `Completed(false)` at position 0; under `fair weak each attemptUpdate` it refuses `invalid_runtime_input`/`invalid-value` naming the constraint (`upd(b)` is enabled throughout the loop and never taken). | Test (TC-839) |
| FR-329-AC-5 | AC-1's first clause with `temporal_evidence.evaluation_steps` one visit below the required count returns `Incomplete` with the common `StopRecord` naming the temporal setting, bound and next required visit, and no truth value. | Test (TC-839) |
| FR-329-AC-6 | On the observed `Counter` lasso (the record subject `c: Counter`, attribute `level`) with an empty prefix and loop `c.level` 0, 1, 2, the clause checked by the temporal family alone (S3 would refuse its condition's integer `/`) and its letter supplied by the test, which reads a zero divisor as undefined with cause `division-by-zero`, `always eventually holds(2 / (2 - c.level) = 2)` returns `Undefined{where: 2, cause: division-by-zero}`, category violation. | Test (TC-847) |
| FR-329-AC-7 | The same clause with `fair weak attemptUpdate` over the lasso as `Lasso::Observed` returns `MissingFairnessPremise` naming `fair weak whole attemptUpdate`, O-16 unsupported, and evaluates no position; with an empty fairness set over the same observed lasso it is `Completed(false)` at position 0. | Test (TC-848) |
| FR-329-AC-8 | Over a fair protocol-subject lasso (a `repeat` around a `parallel` whose loop is only `fork` and `join` steps), entered at interval distance 0, built through FR-217's replay, under a bounded profile: with `p` false at every position, `eventually[1,1] holds(p)` `on origin` is `Completed(false)` at position 0; with `p` true at position 0, `eventually[0,1] holds(p)` is `Completed(true)`; with `p` true only at a loop position, at distance 0, `eventually[0,1] holds(p)` is `Completed(true)`. | Test (TC-839) |
| FR-329-AC-9 | Under a bounded profile, a `Lasso::Observed`, a `Lasso::Model` over a model subject, and a protocol-subject `Lasso::Model` whose loop has one counted step each refuse `unsupported_construct`/`expression-form` and return no truth value; FR-217-AC-7 states the replay of the last. | Test (TC-839) |
| FR-329-AC-10 | Fixture: FR-205-AC-10's `Echo` protocol with `p` the atom `c.v = 1`, false at every position, under a bounded profile; the protocol lasso, built through FR-217's replay, has prefix `send(Snd)` and loop `duplicate(ch, delivery 0)`, `lose(ch, delivery 0)`, whose last post-state has delivery 1 queued and `next-delivery` 2 and so a `ProtocolKey` different from the entry's but an equal cycle key (FR-205). The root thread rests at `Rcv`, enabled at every loop position and taken at none, so over the default package (the payload carrying its scheduler constraints) the lasso is unfair and refuses `invalid_runtime_input`/`invalid-value` naming the root's scheduler constraint, with no truth value. Against the package that declares `scheduling adversarial` the same lasso is fair and `eventually[1,1] holds(p)` is `Completed(false)` at position 0. Adverse check: comparing the loop by `ProtocolKey` refuses both as a loop that does not close, which is a different refusal (naming the loop's last step, no constraint named, no truth value against the adversarial package), because closure is checked before fairness. | Test (TC-839) |
| FR-329-AC-11 | Read case. AC-10's lasso, for the clause `eventually[1,1] (holds(p) and holds(filament::protocol::delivery(Echo::Rcv) = none))` (FSpec FR-828), which puts `Echo::ch` in its delivery read set (FR-205) and whose truth equals AC-10's at every position because `p` is false everywhere, refuses `invalid_runtime_input`/`invalid-value` as a loop that does not close, naming the loop's last step, against the default and the adversarial package, and names no scheduler constraint. The same lasso for `eventually[1,1] (holds(p) and holds(filament::protocol::message(Echo::Rcv) = none))`, which holds no delivery read, closes on cycle keys and reaches the fairness check, as AC-10 states. | Test (TC-839) |

## Dependencies

- ADR-014 §5 A-4 (amended in place with the fairness reading of an observed
  lasso); ADR-018 §2 SM-1, SM-7, SM-8; §4 FA-1 to FA-3; §11 IV-2.
- [FR-327](FR-327-evaluate-a-temporal-clause-over-a-finite-trace.md),
  [FR-123](FR-123-check-fairness-and-interval-operators-of-infinite-trace-clauses.md),
  [FR-125](FR-125-read-a-model-subject-s-behaviours-as-temporal-traces.md),
  [FR-120](FR-120-simulate-a-checked-package-s-state-family.md),
  [FR-101](FR-101-explore-finite-models-with-canonical-order-and-the-fspec-sampler.md).
- FSpec FR-161-AC-4 and AC-5 (lasso meaning; fairness filters traces
  before evaluation), FR-091, FR-362 (the missing fairness premise).

## References

- Linear QSL-384 (spec ticket); QSL-43 (implementation).
- FSpec FR-362 (fairness, the missing fairness premise) and FR-367
  (interval operators): Linear STD-131 (QS-4, QS-10 (a), QS-13).

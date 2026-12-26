---
id: FR-327
title: "Evaluate a temporal clause over a finite trace at S6a, with typed positions and bounded visits"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-033
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-014
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-106
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-107
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-326
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-090
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-091
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-092
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-330
    type: references
---
# FR-327: Evaluate a temporal clause over a finite trace at S6a, with typed positions and bounded visits

## Description

The layer-5 TemporalTrace evaluator SHALL evaluate a checked temporal clause
(FR-326) over a trace of observations, addressing positions by
`TemporalPosition` (ADR-014 TR-2) and applying the temporal stage's finite
visit bound. Under a bounded profile it SHALL evaluate a closed finite trace with
the profile's own meaning and closed-boundary rule (ADR-018 SM-1), and a
protocol lasso whose loop has no counted step as FR-329 states. The
infinite-trace profile's readings of a finite prefix and of a lasso are
FR-328 and FR-329. This evaluator is the one definition of a temporal
formula's truth on a trace that replay, monitors and the model checker use
(ADR-018 SM-1).

## Use case

An operator holds a recorded run of a system as a few observations and wants
to know whether a bounded response property held on it. The evaluator
decides it exactly, names the first position where it failed, and stops
with a typed incomplete result, never a guess, when a configured value,
storage, visit or deadline bound is reached.

## Inputs

- A `CheckedTemporalClause` (FR-326) and the checked package.
- A `TemporalTrace`: a non-empty `Vec<Observation>` of FR-106-admitted
  observations, position 0 first, each with its anchor, read as a closed
  trace; and, for an infinite-trace lasso, a loop start (FR-329).
- The binding of the clause's `over` parameter.
- Caller-supplied value and storage limits and the temporal stage's finite
  visit count.

## Outputs

- `TemporalPosition(u64)`: a zero-based index into the represented trace,
  prefix first, then loop.
- An evaluation outcome: `Completed(true)`; `Completed(false)` with the
  `TemporalPosition` of the first activation that evaluated false;
  `Undefined(UndefinedEvaluation{where, cause})` with `where` a
  `TemporalPosition`; `InsufficientData{where, atom, count, min_count}`
  with `where` a `TemporalPosition`, `atom` the window aggregate atom's
  locus in the clause (as FR-330 names an undefined atom's), and `count` and
  `min_count` the atom's `u64` values (FR-194); or a typed stop naming its
  setting, bound, needed amount and locus.
- `TemporalPosition` encodes into `fsl_replay::TracePosition` as decimal
  ASCII with no leading zero, `0` for position zero.

## Behavior

### Positions

- The evaluator SHALL address each position of the represented trace by
  `TemporalPosition`, and only the TemporalTrace evaluate hook SHALL decode
  a `TracePosition` into one.
- When a `TracePosition` is not decimal ASCII, has a leading zero, or exceeds
  `u64`, decoding SHALL refuse `invalid_runtime_input`/`invalid-value`.
- When a decoded position lies outside the represented trace, reconstruction
  SHALL refuse `invalid_runtime_input`/`invalid-value`.

### Bounded-profile evaluation

A clause under `filament.temporal.timestamped-event.finite-window/v1` reads stamped
positions and is evaluated by FR-501, not by the false-extension rules below.
Its outcomes add `Pending { where, deadline }` and `Indeterminate { where,
reason }` to this section's outcomes; `Pending` maps to the category pending (FR-285) and
`Indeterminate` to the category indeterminate (exit 11, FR-285) with its reason as the cause,
and neither is a truth value.

- A `holds` atom SHALL evaluate through the one clause evaluator (FR-107)
  over the observation at its position.
- Each interval operator SHALL have FSpec FR-091's offset meaning (future)
  or FR-092's (past) under the selected profile.
- Under a false-extension profile, a position an interval operator reads after the last position of
  the trace SHALL read every atomic predicate as false and every constant
  unchanged (FSpec FR-090).
- A past interval operator `[a,b]` whose offset reaches before position 0
  SHALL read the pre-origin extension of FSpec FR-092: every atomic predicate
  false, every constant unchanged, and Boolean and past operators evaluated
  there from those values. A pre-origin offset is never skipped, so
  `once[1,1] not holds(p)` is true at position 0 and `historically[0,2]
  holds(p)` is false at positions 0 and 1 whatever `p` is. The unbounded and
  lower-bounded past operators of the infinite-trace profile range over
  positions 0 through `i - a` only (FSpec FR-161, FR-367). A position the
  pre-origin extension supplies evaluates no atom.
- The clause SHALL be evaluated at position 0 for activation `on origin`,
  and at every activating position for activation `on each`. The outcome
  SHALL be `Completed(true)` when every activation evaluates true, and
  otherwise `Completed(false)` naming the first activation in position
  order that evaluated false. The named position is the activation's own,
  not the position where an atom of its formula fails: an `Undefined` or a
  refused condition names the position of its atom (below), and the position
  where a deciding atom of a `Completed(false)` fails is the `decisive`
  information's (FR-330).

### Observed-position root

The event-position observed-position root admitted by FR-326 SHALL read its
`holds` at each actual observation, in absolute position order. Closure
contributes no observations or atom readings. On a closed nonempty trace it
SHALL complete true if all readings are true. The first false reading SHALL
complete false at activation 0 with the actual deciding position and atom.
The rules below still govern an undefined or refused reading and its priority
against an earlier false reading. FR-504 governs progress and FR-643 governs
successive online breaches.

### Undefined evaluation

- At each position the clause reads, the evaluator SHALL read the clause's
  letter, the value of every atom of the clause there (ADR-018 UE-1). An
  activation `on origin` under a bounded profile SHALL read positions 0 to
  its horizon; every other clause SHALL read every represented position.
  A position a false-extension profile supplies after the trace SHALL
  evaluate no atom.
- When an atom evaluates `Undefined` at a position the clause reads (a
  window's `insufficient-data` excluded, below), the
  evaluator SHALL return `Undefined(UndefinedEvaluation{where, cause})`,
  `where` the first such position and `cause` the `UndefinedRecord` of the
  first such atom in clause-node order, in place of a truth value. An
  activation that evaluates false at an earlier position SHALL be returned
  instead: the claim fails at the first refuting position.
- `Undefined` SHALL map to the O-16 category violation, with cause
  `UndefinedEvaluation`: a claim that is not defined on the trace does not
  hold on it.
- A window aggregate atom that has no value because its window lacks data
  (`insufficient-data{count, min_count}`, FSpec FR-414) is not an undefined
  evaluation. An activation that reads such an atom at any position it
  reads has no truth value, even when another position it reads is false,
  and even when another atom of the same letter at that position is false:
  the letter at a position is the value of every atom there (ADR-018 UE-1),
  so an atom with no value leaves the letter with none, as an undefined atom
  does, and no Boolean connective reads a truth value from it;
  the evaluator SHALL record it and SHALL continue with the clause's other
  activations, so insufficient data never hides a decisive result:
  - A false activation, an undefined atom and a refused condition SHALL be
    returned by the rules of this section and the next, in evaluation
    order (position order, and clause-node order among the atoms of one
    position), whether or not an activation before them lacked data. At one
    position, an atom that is undefined or refused decides the result over
    an atom there that is short of data, in either clause-node order.
  - Only when evaluation completes with none of these, and at least one
    activation lacked data, SHALL the evaluator return
    `InsufficientData{where, atom, count, min_count}`, `where` the first
    position, in evaluation order, at which an atom was short of data and
    `atom` the first such atom there in clause-node order, in place of a
    truth value.
  - Positions read after an activation that lacked data count toward the same
    temporal-stage visit bound. If the next visit exceeds that bound, the
    evaluator returns its typed stop and no truth value.
- `InsufficientData` SHALL map to the O-16 category `undefined` with cause
  `insufficient-data{count, min_count}`, never `UndefinedEvaluation` and
  never violation (FSpec FR-414): the trace lacks the data to decide the
  claim, so it neither holds nor fails on it.

A finite recorded timed trace is the exception (FR-642): it is read position by
position, the first violation or undefined value reached decides the clause,
and an activation already decided true reads no later position. An undefined
atom at such a position does not make the clause undefined.

### Refused condition

- When the S6a evaluation of a `holds` condition at a position the clause
  reads is a refusal (a kernel `Outcome::Refused` or a family
  `FamilyResult::Refused`), the evaluator SHALL stop at that atom and
  return the refused condition, its position and that evaluation, in
  place of a truth value. The rule holds for every profile and trace shape
  the evaluator reads, FR-328's prefix and FR-329's lasso included. An
  activation that evaluates false, and an atom that evaluates undefined,
  at an earlier position in the evaluation order SHALL be returned
  instead; an earlier atom short of data SHALL NOT be (Undefined
  evaluation).
- A refused condition SHALL keep its refusal's FR-096 record (code, cause,
  fields and the atom's locus) and its O-16 category: it is a refusal of
  the run, neither an undefined evaluation nor an internal fault. The
  kernel `Refusal::CheckedInvariant` is the exception: the evaluator SHALL
  return it as a refused condition like any other refusal, and FR-330
  reports that refused condition as an internal failure, as FR-100 maps
  it.

### Visit bounds

- The evaluator SHALL count each evaluation of a temporal operator or `holds`
  atom at one position as one temporal-stage visit.
- If the next visit would exceed the configured visit bound, the evaluator
  SHALL stop before evaluating that node and return a typed stop naming the
  setting, bound, needed count and position. No truth value is returned.

### Results

- `Completed(false)` SHALL map to the O-16 category violation and
  `Completed(true)` to `tested`, evidence for this trace only; neither is
  `proved` (ADR-014 §8).

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-327-AC-1 | Over the closed `Counter` trace with `c.value` 0, 1, 2 under event-position false-extension, `on origin`: `eventually[0,2] holds(c.value = 2)` is `Completed(true)`; `eventually[0,1] holds(c.value = 2)` is `Completed(false)` at position 0; `always[0,3] holds(c.value <= 2)` is `Completed(false)` (position 3 is past closure); `always[0,3] not holds(c.value > 2)` is `Completed(true)`. | Test (TC-837) |
| FR-327-AC-2 | Over the same trace, `always[0,0] holds(c.value <= 1)` with activation `on each` is `Completed(false)` at position 2. | Test (TC-837) |
| FR-327-AC-3 | `TracePosition` `0` and `2` decode to positions 0 and 2; `02`, `-1`, the empty string and `18446744073709551616` refuse `invalid_runtime_input`/`invalid-value`; position `3` on the three-position trace refuses `invalid_runtime_input`/`invalid-value` at reconstruction. Position 12 encodes as `12`. | Test (TC-837) |
| FR-327-AC-4 | Over AC-1's trace, `eventually[0,2] holds(c.value = 2)` `on origin` makes 4 visits: the `eventually` node at position 0 and the `holds` atom at positions 0, 1 and 2. A temporal visit bound of 3 returns a typed stop at the fourth visit and no truth value; a bound of 4 returns `Completed(true)`. | Test (TC-837) |
| FR-327-AC-5 | Over the closed trace of the record subject `c: Counter` (attribute `level`) with `c.level` 0, 1, 2 under event-position false-extension, each clause checked by the temporal family alone, as the package check runs it before it types `holds` conditions, and its letter supplied by the test, which reads a zero divisor as undefined with cause `division-by-zero`: `always[0,2] holds(2 / (2 - c.level) >= 1)` `on origin` returns `Undefined{where: 2, cause: division-by-zero}`, category violation; `eventually[0,1] holds(2 / (2 - c.level) = 2)` reads positions 0 and 1 only and returns `Completed(true)`. S3 would refuse both conditions in a declared clause: an integer `/` with no `Rational` expected type is `ill_typed` (FR-100-AC-5, FR-109-AC-9). | Test (TC-847) |
| FR-327-AC-6 | Over AC-1's trace with a `holds` atom whose S6a evaluation is `Completed(true)` at position 0 and a kernel `Outcome::Refused(IntegerOutOfDomain)` at position 1, `always[0,2] holds(...)` `on origin` returns the refused condition at position 1 with the record `integer_out_of_domain`/`outside-domain`, its `expected` field and the atom's locus, category refusal, and no truth value; with the refusal at position 1 and a false atom at position 0 it returns `Completed(false)` at position 0; with `Refusal::CheckedInvariant` at position 1 it returns the refused condition at position 1 carrying `CheckedInvariant`, not a `TemporalRefusal::Fault`, and FR-330 reports it as `internal-failure`. The same atom under infinite-trace over the prefix (FR-328) and over the lasso with an empty prefix and loop 0, 1 (FR-329) returns the refused condition at position 1. | Test (TC-1160) |
| FR-327-AC-7 | Over the closed trace of the non-model subject `c: Counter` (a record with the attribute `level`, `Int[0, 9]`; FR-194 refuses a window aggregate over a model subject) with `c.level` 0, 1, 2 under event-position false-extension, each clause checked by the temporal family alone, as the package check runs it before it types `holds` conditions (S3 would refuse the possibly-zero `mod` conditions below, `unproved-nonzero`), and its `holds` atoms read by the test's letters, the window aggregates evaluated from the per-position samples the observation owner supplies (FR-516 "Window aggregate atoms"), with `A` the atom `count where holds(c.level != 2) over past[0, 0] min_count 1 >= 1` (true at positions 0 and 1, short of data at 2) and `B` the atom `count over past[0, 9] min_count 2 >= 1` (short of data at position 0, true at 1 and 2): `always[0,2] A` `on origin` returns `InsufficientData{where: 2, atom: A, count: 0, min_count: 1}`, category `undefined`, not a truth value and not `UndefinedEvaluation`; `always[0,0] (holds(c.level != 1) and A)` `on each` returns `Completed(false)` at position 1; `always[0,0] (holds(c.level != 2) and B)` `on each` returns `Completed(false)` at position 2, the later false activation winning over the earlier activation that lacked data; `always[0,0] (holds(3 mod (1 - c.level) >= 0) and A)` `on each` returns `Undefined(UndefinedEvaluation{where: 1, cause: division-by-zero})`; `always[0,0] (holds(3 mod (2 - c.level) >= 0) and B)` `on each` returns `UndefinedEvaluation` at position 2; `always[0,0] (holds(c.level <= 2) and B)` `on each` returns `InsufficientData{where: 0, atom: B, count: 1, min_count: 2}`, no activation being false; `always[0,2] (holds(c.level != 2) and B)` `on origin` returns `InsufficientData` at position 0, its one activation having no truth value. `always[0,0] (holds(c.level != 0) and B)` `on each` returns `InsufficientData{where: 0, atom: B, count: 1, min_count: 2}`, not `Completed(false)` at position 0: the false `holds` atom beside the short `B` in the one letter at position 0 does not make that activation false, and the activations at positions 1 and 2 are true. Over the one-position trace with `c.level` 2, `always[0,0] (holds(3 mod (2 - c.level) >= 0) and A)` and `always[0,0] (A and holds(3 mod (2 - c.level) >= 0))` `on each` each return `UndefinedEvaluation` at position 0. | Test (TC-847) |
| FR-327-AC-8 | Over AC-1's trace, `always[0,3] true` and `always[0,3] (true)` are `Completed(true)` (a temporal constant stays its authored value past closure and through a grouping node), while `always[0,3] holds(c.value <= 2)` is `Completed(false)` (AC-1): the constant and the `holds` atom are not folded. | Test (TC-837) |
| FR-327-AC-9 | Over AC-1's trace, `on origin`: `holds(c.value = 1) until[1,2] holds(c.value = 2)` is `Completed(true)` (the left operand is false at the anchor and required only between the lower bound and the witness), `holds(c.value = 1) until[1,2] holds(c.value = 3)` is `Completed(false)`, `holds(c.value = 9) release[1,2] holds(c.value <= 2)` is `Completed(true)` and `holds(c.value = 9) release[1,2] holds(c.value = 1)` is `Completed(false)`. | Test (TC-837) |
| FR-327-AC-10 | Over AC-1's trace, `holds(c.value = 1) implies once[1,1] holds(c.value = 0)` `on each` is `Completed(true)` (strong previous holds where the antecedent holds), and `holds(c.value = 1) implies once[1,1] holds(c.value = 5)` `on each` is `Completed(false)` at position 1. | Test (TC-837) |
| FR-327-AC-11 | Over AC-1's trace, `once[0,1] holds(c.value >= 0)` `on each` is `Completed(true)`, and `historically[0,1] holds(c.value >= 1)` `on each` is `Completed(false)` at position 0. | Test (TC-837) |
| FR-327-AC-12 | Over AC-1's trace, `holds(c.value >= 1) since[0,2] holds(c.value = 1)` `on each` has the outcome of `not (not holds(c.value >= 1) triggered[0,2] not holds(c.value = 1))` `on each`, and `release` equals its dual `not (not p until not q)` on AC-9's operands: the Boolean dual forms agree with `since`, `triggered`, `until` and `release`. | Test (TC-837) |
| FR-327-AC-13 | Over AC-1's trace, `eventually[0,1] not holds(c.value = 9)` `on origin` is `Completed(true)` and `eventually[0,1] holds(c.value = 9)` `on origin` is `Completed(false)` at position 0: negation is pointwise, not an untimed reading of the whole formula. | Test (TC-837) |
| FR-327-AC-14 | Over the closed `Counter` trace with `c.value` 1, 1, 1 under event-position false-extension, and over the same three positions as an infinite-trace prefix: `once[1,1] holds(c.value = 1)` `on origin` is false at position 0, `once[1,1] not holds(c.value = 1)` `on origin` is true, `historically[0,2] holds(c.value = 1)` read at position 1 is false, `historically[0,2] true` read at position 1 is true, and no atom is read at a pre-origin position; under infinite-trace the unbounded `historically holds(c.value = 1)` read at position 1 is true and `once[2,*] not holds(c.value = 1)` read at position 1 is false. | Test (TC-1544) |
| FR-327-AC-15 | Over the four-position finite trace of the record subject `c: Counter` (attribute `level`) with `c.level` 0, 1, 2, 3, each clause checked by the temporal family alone, as the package check runs it before it types `holds` conditions, and its letter supplied by the test, which reads a zero divisor as undefined with cause `division-by-zero`: `always holds(6 / (2 - c.level) >= 0)` under infinite-trace returns `Undefined{where: 2, cause: division-by-zero}`, having read positions 0, 1 and 2; `eventually[0,1] holds(6 / (2 - c.level) = 6)` under event-position false-extension, `on origin`, reads positions 0 and 1 only and returns `Completed(true)`. S3 would refuse both conditions in a declared clause: an integer `/` with no `Rational` expected type is `ill_typed` (FR-100-AC-5, FR-109-AC-9). | Test (TC-847) |
| FR-327-AC-16 | Under event-position false-extension, `always holds(c.value <= 2)` on origin over the record observations 0, 1, 2 completes true, while `always[0,3] holds(c.value <= 2)` completes false. The observed root over 0, 3, 4 completes false at activation 0 with the `holds` atom at actual position 1 as its decisive reading. | Test |

## Dependencies

- ADR-014 §3 TR-2 and TR-5, §5 A-4, §8; ADR-018 §2 SM-1.
- [FR-106](FR-106-admit-snapshots-and-invocations.md) (observations),
  [FR-107](FR-107-evaluate-state-clauses-at-s6a.md) (the one clause
  evaluator), [FR-326](FR-326-admit-temporal-operators-by-the-unit-s-temporal-profile.md).
- FSpec FR-090 (closed-boundary rules), FR-091, FR-092.

## References

- Linear QSL-384 (spec ticket); QSL-43 (implementation).
- FSpec FR-360 to FR-370: Linear STD-131.
- FSpec FR-414 (window aggregates: insufficient data is the O-16 `undefined`
  monitor category).

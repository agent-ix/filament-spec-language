---
id: FR-504
title: "Carry a watermark, completeness and scope closure on event-position and fixed-sample traces, and settle silent deadlines from them"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-033
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-043
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-327
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-330
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-501
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-502
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-094
    type: depends_on
---
# FR-504: Carry a watermark, completeness and scope closure on event-position and fixed-sample traces, and settle silent deadlines from them

## Description

`run_clause` (FR-330) SHALL accept, for a clause under
`filament.temporal.event-position.false-extension/v1` or
`filament.temporal.fixed-sample.false-extension/v1`, a finite trace together with a
progress assertion, and SHALL evaluate it with the progress rules of FR-043
"Progress, closure and settlement" (FR-043-AC-7, AC-8, AC-11): a fixed-sample
watermark advances the clock through a deadline with no business event, and an
event-position watermark is a retained premise that advances nothing. This is
the spine carrier for the legacy behavior FR-043-AC-11 and replaces the GAP that
the absence of a carrier left.

## Use case

A sampler records one sample at tick 0 and then goes quiet; its watermark later
reaches tick 3. The clause "p within 3 samples" is answered false at the
watermark with no further event. An event-ordered log with the same silence stays
pending, because event position does not advance in silence.

## Inputs

`TraceInput::Progressed { trace: Vec<DocumentRef>, progress, lower_boundary, binding }`
(FR-330), where `progress` holds:

- `watermark`: a non-negative integer `W`;
- `completeness`: `Complete { through }` (a non-negative integer) or `Incomplete`;
- `scope`: `Closed` or `Open`, the decision scope's closure;
- `execution`: `Closed` or `Open`, the surrounding execution's closure.

`lower_boundary` (`AuthoritativeOrigin` or `HistoryCutoff`) is a member of
`Progressed` beside `progress`, not a member of the progress assertion. The
progress assertion is the one value the ledger (FR-502) retains for both
`Progressed` and `Timestamped` traces, and the ledger's `ProgressAssertion`
excludes the boundary: the boundary describes the trace and not the observer's
progress, so it is not retained and never contradicts. `Timestamped` likewise
carries `lower_boundary` as its own member (FR-330, FR-501).

`Progressed` also carries a required `binding`, a `TraceBinding` that
the evaluator compares with the clause's profile and clock rows before it visits
any position (FR-522).

Position `i` of `trace` has coordinate `i`: under event-position the sequence
index, under fixed-sample the sample index. `Finite` without `progress` is
unchanged: FR-327 reads it as a closed complete trace from an authoritative
origin.

## Outputs

FR-501's outcomes and result report (`Completed`, `Pending`, `Indeterminate`,
basis, decision support, premises, result identity), with `Pending.deadline`
defined below. The result report is the clause run's finite-window report,
`ClauseRunReport::finite_window` (FR-330), and its `basis` is the basis this
requirement names: for an open-scope verdict settled through silent samples
it is `decisive-counterexample` or `decisive-witness`, because the verdict
holds for every continuation. The clause run report's top-level `basis`
stays FR-266's Temporal row, which describes the run as decided over the
supplied trace; the two members answer different questions and neither
replaces the other.

## Behavior

- **Seen horizon.** The **seen horizon** `S` SHALL be, under fixed-sample,
  `min(W, through)` when `completeness` is `Complete { through }` and `S = n - 1`
  (the last position) when it is `Incomplete`; under event-position, `S = n - 1`
  always, because the watermark does not advance the clock in silence (FSpec
  FR-094) and is only retained as a premise.
- **Silent samples (fixed-sample only).** The evaluator SHALL read samples `n` to
  `S` with no observation with every `holds` atom false and every constant unchanged, because a
  progress assertion advances sample ticks even when no business predicate is
  true. A silent sample is a fixed-sample watermark sample at which every
  `holds` atom is false. It is read for the clause's window but anchors no
  `on each` activation: a clock tick with no observation is not an observed
  event that fires the activation, so `on each` fires at the trace's own
  positions only. (`on origin` anchors at position 0 and is unaffected.)
- **Closed scope, complete input.** When `scope` is `Closed` and the input is
  complete (`Complete { through }` with `through >= S`), positions after `S` read
  by false extension and the clause is evaluated as FR-327 states, with the
  silent samples included; the basis is `closed-scope`.
- **Incomplete input.** When `completeness` is `Incomplete`, the evaluator SHALL
  NOT apply false extension even where `scope` is `Closed` (FR-043-AC-8) and SHALL
  return `Indeterminate { IncompleteInput }` where the verdict depends on a
  position after `S`.
- **Open scope.** When `scope` is `Open`, positions after `S` are an unknown
  continuation: the evaluator SHALL return a definite verdict only when every
  continuation preserves it (a `decisive-witness` or `decisive-counterexample`,
  which includes a window wholly inside `S`) and otherwise `Pending`. A fixed-sample
  `Pending` carries `deadline` = the anchor coordinate plus the clause's reach
  (FR-501 "Established window", margin 0), the least `W` that settles it; an
  event-position `Pending` carries `deadline` `NextEvent`, because only a further
  observation can resolve it.
- **Deadline participation.** A position at coordinate `D` participates when
  `W >= D` (fixed-sample); a position at `D + 1` does not.
- **Missing valuations and history.** The evaluator SHALL give a missing
  valuation a possibility set, as FR-501 "Verdicts" does.
- Position `i` of these traces has coordinate `i`, so no two positions share a
  coordinate and no atom has two valuations at one coordinate; the evaluator has
  no conflicting-valuation case for them.
- The `Indeterminate` of these traces SHALL carry the `instance` and
  `also_held_by` members of FR-501's `MissingValuation` reason for an
  instance-bound atom of an evidence call (FR-524).
- The evaluator SHALL return `Indeterminate` where no progress can resolve the
  verdict (fixed-sample: `W` has reached the anchor coordinate plus the reach;
  event-position: `scope` is `Closed`), and `Pending` otherwise. A past operator reaching before position 0 under
  `HistoryCutoff` SHALL return `Indeterminate { MissingHistory }` unless the
  verdict is already singleton; under `AuthoritativeOrigin` it reads as FR-327.
- **Consistency.** The evaluator SHALL refuse at stage `admit`,
  `invalid_runtime_input`/`invalid-value` a fixed-sample `watermark` below the
  last position's coordinate `n - 1`, and a `Complete { through }` below the
  coordinate of the last position it covers, and SHALL NOT shorten either
  silently.
- **Ledger.** FR-502 SHALL govern contradiction for these traces: watermark,
  completeness and closure are monotonic under one binding, and an event-position
  watermark that advances is retained and settles nothing.
- A `Lasso` or `Model` trace, and an infinite-trace clause over `Finite`, carry
  no progress, because a lasso is already the whole infinite behavior and a
  finite prefix under infinite-trace is `Pending` by construction (FR-328).
- When a request supplies `Progressed` for any of them, the evaluator SHALL
  refuse it at stage `admit`, `invalid_runtime_input`/`invalid-value`.

### Observed-position root

For the observed-position root defined by FR-326, the watermark SHALL remain
a premise and SHALL supply no position. The actual false atom decides the
root at activation 0 with its absolute position in the decision support.
An all-true open scope is pending with deadline `NextEvent`, including an
empty open prefix. A closed scope with no admitted position is refused as
an empty trace. An all-true incomplete closed scope is indeterminate with
reason `IncompleteInput`. A complete closed scope over a nonempty all-true
trace completes true with basis `closed-scope` when authenticated coverage
reaches from the authoritative origin, including through admitted carried
state. With a history cutoff and no such coverage, the result is
indeterminate with reason `MissingHistory`.
Its closure supplies no additional atom readings. The result identity and
progress ledger use the same checked clause, clock, observation identities,
and admitted progress as the other event-position readings.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-504-AC-1 | Fixed-sample clause `eventually[0,3] holds(p)` `on origin` over one position with `p` false: scope `Open`, `W` 0, `Complete { through: 0 }` is `Pending { where: 0, deadline: 3 }`; `W` 3, `Complete { through: 3 }` is `Completed(false)` with no new observation, and the report's finite-window report (`ClauseRunReport::finite_window`, FR-501's result report) has basis `decisive-counterexample`; scope `Closed` gives that report basis `closed-scope`. In both cases the report's own top-level `basis` is FR-266's `closed-scope`. | Test (TC-1299) |
| FR-504-AC-2 | The same clause and trace under event-position, scope `Open`, `W` 3, `Complete { through: 3 }` is `Pending { deadline: NextEvent }`, and the premises list `W` 3; with scope `Closed` and `Complete { through: 0 }` it is `Completed(false)` by FR-327's false extension. | Test (TC-1299) |
| FR-504-AC-3 | Fixed-sample, four positions with `p` true only at index 3, `eventually[0,3] holds(p)`, scope `Open`, `W` 3, `Complete { through: 3 }` is `Completed(true)`; with `p` true only at a fifth position (index 4) and `W` 4 it is `Completed(false)`. | Test (TC-1299) |
| FR-504-AC-4 | Fixed-sample, one position `p` true, scope `Closed`, `W` 5, `Incomplete`: `always[0,3] holds(p)` is `Indeterminate { IncompleteInput }` and not `Completed(true)`; the same with `Complete { through: 5 }` is `Completed(false)` (the silent samples read `p` false). | Test (TC-1299) |
| FR-504-AC-5 | Event-position, three positions, scope `Open`: `eventually[0,3] holds(p)` with `p` true at index 1 is `Completed(true)` with basis `decisive-witness`; `always[0,3] holds(p)` with `p` false at index 1 is `Completed(false)` with basis `decisive-counterexample`; `always[0,3] holds(p)` with `p` true at 0, 1, 2 is `Pending { deadline: NextEvent }`. | Test (TC-1299) |
| FR-504-AC-6 | Event-position, two positions, `once[0,2] holds(p)` `on each`, `p` false at both: `HistoryCutoff` gives `Indeterminate { MissingHistory }` with `where` 0 (the first activation in position order reaches before the trace), `AuthoritativeOrigin` gives `Completed(false)`. | Test (TC-1299) |
| FR-504-AC-7 | A `Finite` trace with no `progress` gives the outcomes of FR-327-AC-1 unchanged. A fixed-sample `Progressed` request over two positions with `watermark` 0, one over two positions with `Complete { through: 0 }`, and a `Progressed` request over a `Lasso`, a `Model` or an infinite-trace clause are each refused at stage `admit`, `invalid_runtime_input`/`invalid-value`. | Test (TC-1299) |
| FR-504-AC-8 | With a ledger, a fixed-sample request at `W` 3 followed by one at `W` 1 is refused `Watermark` (FR-502); an event-position request at `W` 3 followed by `W` 9 is accepted and its `Pending` outcome is unchanged. | Test (TC-1296, TC-1299) |
| FR-504-AC-9 | Fixed-sample, one position at index 0 with `p` true, `eventually[0,0] holds(p)` `on each`, scope `Closed`, `W` 3, `Complete { through: 3 }`: the outcome is `Completed(true)`, because the silent samples at indices 1 to 3 anchor no activation; an evaluator that anchored an activation at a silent sample would find `p` false there and return `Completed(false)`. With a second real position at index 1 with `p` false, the outcome is `Completed(false)` at position 1, the real position. | Test (TC-1299) |
| FR-504-AC-10 | The event-position observed-position root over an all-true record trace remains `Pending` with deadline `NextEvent` under open progress and a later watermark. It is `Indeterminate` under incomplete closed progress and completes true under complete closed progress, with decision support only at actual observations. A false reading at position 1 decides the origin activation under open progress, with the actual atom at position 1 as support. | Test |

## Dependencies

- FR-043-AC-7, AC-8, AC-11 (the legacy behavior), FR-327 (the closed-trace
  evaluator), FR-330 (the entry), FR-501 (verdict classes and report), FR-502
  (contradiction).
- FSpec FR-094 (a fixed-sample progress assertion advances sample ticks;
  event-position time does not advance in silence).

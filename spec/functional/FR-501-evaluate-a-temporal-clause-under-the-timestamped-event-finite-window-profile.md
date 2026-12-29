---
id: FR-501
title: "Evaluate a temporal clause under the timestamped-event finite-window profile at S6a, with definite verdicts on a closed complete window"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-931
    type: references
  - target: ix://agent-ix/filament-spec-language/US-033
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-014
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-026
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-043
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-106
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-251
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-326
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-327
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-330
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-090
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-091
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-092
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-094
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-160
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-640
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-966
    type: references
---
# FR-501: Evaluate a temporal clause under the timestamped-event finite-window profile at S6a, with definite verdicts on a closed complete window

## Description

The layer-5 TemporalTrace evaluator SHALL evaluate a checked temporal clause
(FR-326) selected under `filament.temporal.timestamped-event.finite-window/v1`
over a timestamped trace, and SHALL return a definite `Completed(true)` or
`Completed(false)` whenever the clause's window is closed and the evidence
through it is complete. It SHALL return `Pending` or `Indeterminate` only for
an obligation that is genuinely unresolved under FSpec FR-160's possibility
rules, the same rules every other temporal profile uses. The evaluator SHALL
NOT refuse this profile with `ProfileNotEvaluated` and SHALL NOT default any
finite-window case to unknown or not-evaluated by design. This requirement is
the spine successor of the legacy `src/temporal` finite-window behavior
(FR-043 "Operators", "Atoms, constants and boundaries", "Progress, closure and
settlement"; FR-043-AC-2, AC-8, AC-11) and states the definition FSpec's
profile text leaves to the evaluator (see "Required FSpec definition"). The
legacy `unavailable` basis is renamed `Indeterminate { MissingValuation }` and
the legacy single global anchor is replaced by FR-327's activation rule; both
renamings are accepted and no other legacy behavior is dropped (see "Result
report").

## Use case

An operator holds events stamped in milliseconds from a payment system and a
clause "every refund request is answered within 5 ms". The watermark has passed
the deadline and the recording is complete: the evaluator answers true or false
and names the first failing activation. While the watermark is short of the
deadline it answers pending, and when the closed recording still lacks a fact
that the answer depends on it says indeterminate and names the fact.

## Inputs

- A `CheckedTemporalClause` (FR-326) whose profile selection is
  `filament.temporal.timestamped-event.finite-window/v1`, the checked package and
  the binding of the clause's `over` parameter.
- A `TimestampedTrace`: a non-empty `Vec<TimestampedObservation>` in any
  order. Each holds an FR-106-admitted observation, its **stamp** (a
  non-negative integer count of ticks of the clock binding's declared timestamp
  unit) and an optional **order key** (an order-authority identity and a key
  within it). The evaluator reads the observations in **canonical order**
  ("Canonical order").
- A `TraceBinding` (FR-522): the profile, clock binding name and clock parameters
  the trace asserts.
- The trace's **progress**: a watermark `W` in ticks; a **completeness**
  assertion (`Complete { through }` with `through` a tick, or `Incomplete`);
  the decision scope's closure (`Closed` or `Open`); the surrounding
  execution's closure (`Closed` or `Open`); and the lower-boundary kind
  (`AuthoritativeOrigin` or `HistoryCutoff`). `through` MAY exceed `W`: a
  completeness assertion may run ahead of progress, and the activation is then
  established only when both conditions of "Established window" hold.
- The **cover** the trace input declares for its stamps: `Exact` (default; a
  stamp is the instant itself) or `Counter { uncertainty }` (a counter reading `k`
  covers the half-open interval `[k, k+1)` of the counter unit, widened to
  `[k-u, k+1+u)`; ADR-026 MN-2, FSpec FR-160). The checked clause's
  `TimestampedEvent` clock configuration carries the timestamp unit only, so the
  cover has no source in the package and comes from the request's trace input
  (FR-330); an input that omits it is `Exact`.
  A third cover, `Bounded { uncertainty }`, widens every point stamp `t` to
  the closed interval `[t-u, t+u]`, and a single observation MAY carry its own
  **interval stamp** `[earliest, latest]` with an open or closed flag at each
  end, which overrides the trace's cover for that observation ("Bounded cover
  and interval stamps").
- An optional **late-data cutoff**: `AllowedLateness { lateness }` or
  `FixedInstant { cutoff }`, in ticks, and on each observation an optional
  **arrival watermark**, the progress watermark at which it was admitted
  ("Late-data cutoff"). Their request-file spelling is the run request's
  timestamped trace member (FR-641).
- The configured temporal stage visit, value and storage bounds.

A trace with no positions SHALL be refused `invalid_runtime_input`/
`invalid-value` at stage `admit`, as FR-327 refuses it.

## Outputs

An evaluation outcome:

- `Completed(true)`; `Completed(false)` with the `TemporalPosition` of the
  first activation that evaluated false;
- `Pending { where, deadline }`: an activation whose verdict declared progress
  could still resolve, with `where` its anchor position and `deadline` the
  first tick whose establishment would resolve it;
- `Indeterminate { where, reason }`: the window is closed and the evidence still
  leaves the verdict open, with `reason` one of `MissingValuation { position,
  atom, instance, also_held_by }`, `ConflictingValuation { position, atom }`,
  `IncompleteInput`,
  `MissingHistory` or `StraddlesBound` (a counter cover straddling a bound,
  FSpec FR-160). `instance` and `also_held_by` are set only for an
  instance-bound atom of an evidence call (FR-524): `instance` is the assessed
  instance and `also_held_by` the other instances that hold a valuation of the
  atom at the position; both are empty otherwise, and FR-504's `Indeterminate`
  carries the same members;
- `Undefined` and `InsufficientData` as FR-327 states them;
- `Incomplete` naming the stage-local limit, setting, bound, required amount and
  diagnostic location, as FR-327 states it; and
- a refusal (below) in place of any of them.

### Result report

Every outcome other than a refusal is returned in a report that also carries,
as separate fields that no one field determines:

- the **basis**: `closed-scope` when the activation is established and the
  decision scope is `Closed`; `decisive-witness` (true) or
  `decisive-counterexample` (false) when the verdict is definite and the scope is
  `Open`, every admissible continuation preserving it; `unsettled` for `Pending`;
  `unavailable` for `Indeterminate`. A definite verdict on an activation that is
  not established is reported with `decisive-witness` or
  `decisive-counterexample` whatever the scope. Truth is absent for `unavailable`
  and a `Pending` carries no Boolean;
- the **decision support**: the set of `(position, atom)` pairs whose single
  valuation, flipped within its possibility set, or whose position, other than
  the anchor, removed from the trace, would change the lifted result of the first deciding activation
  (for `Pending` and `Indeterminate`, the pairs whose valuation would decide it);
- the **premises**: the decision-scope closure, the surrounding-execution
  closure, the assessment-execution disposition (`Completed` when the evaluator
  produced an outcome, `Failed` when it returned `Incomplete` or a refusal), the
  input completeness, the watermark, the lower-boundary kind, the clock cover and
  unit; these four dimensions are independent, so no input of one changes
  another;
- the **result identity**: a content identity over the checked clause identity,
  the profile, the clock unit and cover, every stamp, valuation and order key,
  the progress inputs and configured stage-local bounds. Equal inputs SHALL give one
  identity, and a change of the profile, unit, cover, any one of those inputs or a
  ceiling SHALL give a distinct identity, with the earlier result neither reused
  nor rewritten (FR-043-AC-13).

In each decision-support `(position, atom)` pair, both the source and
checked-package routes SHALL apply FR-283's atom rendering rule. The explicit
`Claim` occurrence, consuming slot and wire visit select the captured
expression occurrence and source region under FSpec FR-322's consuming-use
contract. Both routes SHALL give the exact whole caller text and that
selected use's region as locus, including repeated equal nodes and different
spellings of the same checked atom.

The report layer SHALL obtain caller text from `sources` by native source
reference; occurrence-source helpers supply the captured region and identity,
never text. Both routes SHALL preserve FR-283's
`SourceNotSupplied` refusal for a missing or wrong reference, short bytes or
split UTF-8 span at each text region read or actual selected locus. A handoff
provides no fallback text and rendering compiles no source. The differing-text
case SHALL retain the original verdict or refusal, basis and support positions
without an attribution refusal or new row. Source rank, order-based use
pairing, label-string deduplication and synthetic loci SHALL NOT select a use.
FR-931's TL atom IDs still follow first formula occurrence and checked atom
identity, not label equality; each caller use retains its exact text and locus.

The shared semantic catalog's `Category` holds `Pending` and `Indeterminate`, so
the FSL entry reads the label and the exit of these two outcomes from the catalog
and keeps no local mapping (FR-285).

`Pending` maps to the category pending and takes the exit of FR-285's
row for a supplied-trace clause pending when the trace ends (FR-283); this
requirement fixes no number for it. `Indeterminate` maps to the category indeterminate
with its `reason` as the cause: the trace lacks the data to decide the claim, so
it neither holds nor fails on it. Neither is `Completed(false)`, and neither is
a truth value. An `Indeterminate` exits 11, the code FR-285 gives the category,
which is neither the violation's 10 nor success's 0; in a multi-item outcome it
ranks below 10.

## Behavior

### Positions, anchor and eligible instants

- The evaluator SHALL address each position by `TemporalPosition` (FR-327). The
  **anchor** of an activation is the position at which FR-327's activation rule
  fires (`on origin`: position 0; `on each`: every position), and its tick is
  `t0` = that position's stamp.
- For a future operator with interval `[a,b]`, the evaluator SHALL treat a
  position `j` at or after the anchor in canonical order as **eligible** exactly when `stamp(j) - t0` lies in
  `[a,b]`; for a past operator, a position `j` at or before the anchor is
  eligible exactly when `t0 - stamp(j)` lies in `[a,b]`. Both endpoints are
  inclusive (FSpec FR-091, FR-092 timestamped rule). A position stamped exactly
  at `t0 + b` participates before settlement.
- Quantification SHALL range only over eligible positions. The evaluator SHALL
  add no synthetic atom after the window closes and SHALL NOT apply false
  extension (FSpec FR-090 profile table).
- `until` and `since` SHALL use the canonical order from the interval's lower
  bound to their witness and require the left operand at every eligible earlier
  position in that order; `release` and `triggered` are their Boolean duals.
  `once[1,1]` is strong previous. `not`, `and`, `or` and `implies` evaluate
  pointwise at each eligible position (FR-043 "Operators").
- When two positions that both participate in an order-sensitive operator share
  a stamp and either lacks an order key, or their keys come from different
  order authorities, or their keys come from one order authority and are
  equal, the evaluator SHALL refuse at stage `evaluate`
  `invalid_runtime_input`/`invalid-value` at the later position, and SHALL NOT
  substitute trace index, ingestion order or observation identity (FSpec
  FR-090-AC-4).
- Two positions of one stamp have a **usable order** exactly when both carry an
  order key, the keys come from one order authority and the keys differ. A key
  that repeats another key of its authority at the same stamp is not usable:
  the authority places both observations at one point of its sequence and so
  admits no order between them, and observation identity is a content
  identity, not a causal or sequence order (FSpec FR-090).

### Canonical order

- The evaluator SHALL order the observations before it visits any position by
  ascending stamp, then by ascending order-authority identity (an observation
  without an order key after every keyed one), then by ascending key within the
  authority, then by ascending observation identity (FR-106), which is a total
  order.
- The evaluator SHALL NOT consult the order in which the caller listed the
  observations.
- The outcome and the result identity SHALL NOT depend on the listed order.
- The `TemporalPosition` of an outcome (`where`, a failing position, the support)
  SHALL be the index of the observation in canonical order.
- The order of observations that share a stamp and lack a usable order (above),
  repeated keys of one authority included, SHALL NOT decide a verdict, because
  an order-sensitive operator refuses over such a pair. The observation-identity
  step of the canonical order fixes only the positions' indices, so that the
  outcome and the result identity do not depend on the listed order; it never
  orders a pair for an order-sensitive operator.

### Established window

- The clause's **future reach** `Hf` is the greatest sum of the upper bounds of
  its future operators (`eventually`, `always`, `until`, `release`) along any
  nesting path; a past operator (`once`, `historically`, `since`, `triggered`)
  contributes 0, because it reads only positions at or before the position it is
  evaluated at. A clause with no future operator has `Hf` 0. The **margin** `m`
  is `2u` under `Counter { uncertainty: u }` and 0 under `Exact`.
- An activation at tick `t0` is **established** exactly when the completeness
  assertion is `Complete { through }` with `through >= t0 + Hf + m` and
  `W >= t0 + Hf + m`. The margin keeps every unseen reading above `W` outside the
  window: its cover starts at `W + 1 - u`, and the window's latest instant is
  `t0 + 1 + u + Hf`.
- The watermark `W` is an inclusive reading: progress covers every tick up to
  and including `W` (FSpec FR-094). A deadline `D` settles while `W >= D`; a
  position stamped `D` participates, one stamped `D + 1` does not. A watermark
  the supplier states as half-open SHALL be consumed only through an FSpec FR-289
  mapping that proves inclusive coverage, and the evaluator SHALL NOT read a
  half-open end equal to `D` as coverage of `D` (FSpec FR-094). A half-open
  end `E` reads as the inclusive watermark `E - 1`; an end of 0 covers no
  tick, has no inclusive reading and is refused before evaluation (FR-641
  "Behavior").
- An activation is **open** when it is not established. The `deadline` of a
  `Pending` result is `t0 + Hf + m`.

### Verdicts

- The evaluator SHALL give every atom at an eligible position a possibility set over `{true, false}`
  (FSpec FR-160): a valuation present in the trace is a singleton; a valuation
  absent from the admitted observation of an eligible position is `MissingValuation`
  (both possibilities). A window aggregate atom (FR-194) is an atom of its
  anchor position: its window may reach stamps where completeness is not
  asserted, and FR-194 "Windows that reach stamps not asserted complete" gives
  it both possibilities there, with reason `IncompleteInput`, so an aggregate
  over a partial window is never read as final. A position is one admitted observation, so it holds at
  most one valuation of an atom. Observations that share a stamp are readings of
  one instant: when two of them give differing valuations of one atom, the atom
  is `ConflictingValuation` at every position of that stamp (both possibilities,
  distinct reason), and the reason names the lowest canonical position of the
  stamp. Equal valuations at one stamp are a singleton. An empty possibility set
  refuses `invalid_runtime_input`/`invalid-value`.
- The evaluator SHALL lift Boolean and temporal operators pointwise over every consistent valuation
  of the possibilities and of every admissible continuation (a continuation is
  a set of further positions at stamps greater than `W`, and at stamps at most
  `W` only where completeness is not asserted through them).
- When the lifted result is a singleton, the evaluator SHALL return a definite verdict:
  `Completed(true)` or `Completed(false)`. This includes an early witness or
  counterexample on an open window (a `decisive-witness` or
  `decisive-counterexample` that every admissible continuation preserves), a
  missing valuation outside the verdict's decision support, and the empty
  existential window (`false`) and empty universal window (`true`) of an
  established activation.
- When the lifted result is two-valued: if `W < t0 + Hf + m` it is `Pending` with
  `deadline` `t0 + Hf + m`; if `W >= t0 + Hf + m`, the evidence stays
  unresolved even with all declared progress applied and the result is
  `Indeterminate`, its `reason` `IncompleteInput` when the cause is a
  completeness assertion short of `t0 + Hf + m`, `MissingValuation` or
  `ConflictingValuation` when a valuation is the cause.
- When a past operator's computed lower boundary precedes the trace and the
  lower-boundary kind is `HistoryCutoff`, the evaluator SHALL return
  `Indeterminate` with reason `MissingHistory` unless the verdict is already
  singleton from the history present; with `AuthoritativeOrigin` the same trace
  is definite. An interior history interval with no admitted position and no
  completeness through it SHALL be `IncompleteInput`, never false padding.
- The four dimensions (decision-scope closure, surrounding-execution closure,
  assessment-execution disposition and input completeness) SHALL stay
  independent: a `Closed` scope does not make the input complete, an incomplete
  input never admits empty-window truth even when the scope is `Closed` (FSpec
  FR-094), and the scope and surrounding-execution closures change only the
  reported basis and premises, never the verdict class.
- The evaluator SHALL return `Completed(true)` when every activation is
  definitely true, and `Completed(false)` naming the first activation in
  position order that is definitely false even when an earlier activation is
  `Pending` or `Indeterminate`. Otherwise it SHALL return the first `Pending` or
  `Indeterminate` activation in position order, `Indeterminate` winning over
  `Pending` at one anchor. An atom that evaluates `Undefined` or a condition
  that refuses is returned as FR-327 states, in evaluation order.

### A whole `on each` clause

An `on each` clause holds over every activation, those of positions not yet
observed included. When every observed activation is true under the timestamped
event or fixed-sample profile, the clause SHALL report `Completed(true)` only
when the decision scope is `Closed` and `complete` covers the newest stamp or
sample index plus the formula's future reach.

When a progressed event-position trace has scope and execution `Closed` and
completeness covers the last admitted position, the evaluator SHALL read beyond
that position by [FR-504](./FR-504-carry-progress-on-event-position-and-fixed-sample-traces.md)
false extension. When that coverage holds and every observed activation is
true, the whole clause SHALL report `Completed(true)`. The watermark is a
premise and supplies no additional event positions.

When every observed activation is true and the applicable closure or coverage
condition is absent, the whole clause SHALL report `pending` with basis
`unsettled`. A violating activation is decided as above under either scope.
The single activation FR-516 evaluates for an instance keeps its own settlement.

### Counter cover

- When the trace input's cover is `Counter { uncertainty: u }`, each stamp `k`
  is the half-open interval `[k-u, k+1+u)`; the difference of two stamps is the
  interval FSpec FR-160 gives, with endpoint flags; and an interval bound
  `[a,b]` decides true for a pair relation only when every pair of instants in
  the two covers agrees (FSpec FR-160 "Counter-tick intervals and endpoints").
  A bound the covers straddle gives a two-valued possibility, resolved to
  `Indeterminate` with reason `StraddlesBound`, or to `Pending` while `W` is
  short, by the rules above.
- Under `Exact` cover the evaluator SHALL compare the integer difference and
  admit no straddle. Establishment under `Counter { uncertainty: u }` SHALL use
  the margin `2u` of "Established window".

### Bounded cover and interval stamps

- Under `Bounded { uncertainty: u }` each point stamp `t` SHALL be the closed
  interval `[t-u, t+u]`; an interval stamp SHALL be its own interval. Both are
  read with the endpoint rules of FSpec FR-160 ("Timestamp uncertainty beyond
  counter ticks"): the difference of two stamps is FR-160's difference
  interval, a bound the intervals straddle gives `Indeterminate` with reason
  `StraddlesBound`, or `Pending` while `W` is short, and a definite verdict
  needs every pair of instants to agree.
- An observation is in a window when its interval lies inside it, out of it
  when they are disjoint, and possibly in it otherwise; a verdict that depends
  on a possibly-in observation is `Indeterminate { reason: StraddlesBound }`.
- Canonical order SHALL sort by `earliest`, then `latest`, then the order key.
  Two observations whose intervals overlap with no order key from one
  authority SHALL be refused by `until`, `release`, `since` and `triggered`
  as equal stamps are (`invalid_runtime_input`/`invalid-value` at the later
  position).
- Establishment SHALL use the margin of the largest upper widening among the
  window's observations: `u` under `Bounded`, and `latest - t` for an interval
  stamp whose observation also carries a point stamp `t` (`latest` itself
  otherwise).
- An interval stamp with `earliest > latest`, or with `earliest = latest` and
  an open end, SHALL be refused `invalid_runtime_input`/`invalid-value` at the
  observation; a midpoint is never substituted. FR-966 states the stage, the
  position, the nominal stamp's place inside the interval, the classified
  instant, the positions of on-time observations and the identity members of
  these inputs.

### Late-data cutoff

- With a late-data cutoff, an observation with event instant `t` (the upper
  end of its uncertainty (FR-966)) and arrival watermark `A` SHALL be
  classified `late` when `A > t + lateness` (`AllowedLateness`) or when
  `t <= cutoff` and `A > cutoff` (`FixedInstant`), and `on-time` otherwise
  (FSpec FR-094 "Late-data cutoff", FR-294). An observation with no arrival
  watermark is admitted at the watermark of the observation before it in
  input order, or at `W` for the first.
- A window with deadline `D` SHALL be established only when the rules of
  "Established window" hold and `W` also covers `D + lateness`, or
  `max(D, cutoff)`.
- The evaluator SHALL exclude every `late` observation from evaluation and
  SHALL report it in the result's `late` list with its position in input
  order, its event instant, its arrival watermark and the anchors of the
  activations whose windows it falls in. The result identity covers the
  cutoff and the classification of every observation.
- The late-data cutoff and the lower-boundary kind are independent inputs: a
  `HistoryCutoff` never classifies an observation `late`, and a late
  observation never yields `MissingHistory`.
- With no late-data cutoff, no observation is classified `late` and the
  `late` list is empty.

### Request-file spelling

FR-641's `timestamped` trace member carries these inputs, and the run
result carries the `late` list:

- `cover` also admits `{"bounded": {"uncertainty": N}}`.
- An observation `O` also admits `"interval": {"earliest": N, "latest": N,
  "earliest_open": B, "latest_open": B}` (each flag optional, default `false`),
  which overrides `cover` for that observation, and `"arrival": N`, its
  arrival watermark. `stamp` stays required and is the nominal stamp `t`.
- The member admits `"late_data_cutoff": {"allowed_lateness": N}` or
  `{"fixed_instant": N}`.
- The result document writes `late`, an array of `{"position": N,
  "observation": ID, "stamp": N, "arrival": N, "anchors": [N, ...]}` in input
  order, `observation` the observation's identity (FR-106) by which a
  revisioned repair admits it (FR-526), whenever a late-data
  cutoff is selected (`[]` when no observation is late), and writes no `late`
  member otherwise.

### Stage-local visits

- The evaluator SHALL count `temporal_evidence.evaluation_steps` once per visit of a
  temporal node at a position, and once for each position it scans to determine
  eligibility. It visits every eligible position and takes no short-circuit,
  so the visit count depends on the trace and not on the valuations. A denied
  visit returns typed `Incomplete` naming `temporal_evidence.evaluation_steps`, its
  setting, bound, required amount and the denied visit's diagnostic location,
  with no truth value; an activation already settled on complete exact support
  keeps its verdict.
- When the cover is exact and no observation supplies an interval stamp, the
  evaluator SHALL locate the inclusive stamp interval in canonical order
  before scanning positions.
  Stamp-index comparisons do not read a temporal position and do not count
  as visits. Within the interval, visit positions in the operator's direction.
  Equal-stamp valuation checks read the whole group at that stamp in
  canonical order.

### Entry through the spine

- FR-330's `run_clause` SHALL dispatch a clause under this profile to this
  evaluator, with the trace supplied as `TraceInput::Timestamped` (FR-330), and
  SHALL NOT report `unsupported_profile` or `ProfileNotEvaluated` for it. The
  evaluator SHALL refuse a `Finite` or `Lasso` trace, which carries no stamps,
  `invalid_runtime_input`/`invalid-value` for this profile.
- Where a progress ledger is supplied, FR-502 governs contradiction, and the
  report returns the updated ledger (FR-330). A request file supplies the
  trace as FR-641's `timestamped` member and the ledger as its `ledger` file,
  and the result writes the updated ledger as its `ledger` member, so this
  profile is reachable through `command::run` as well as in process. The
  `TimestampedEvent` clock configuration comes from the request's `clocks`
  member (FR-640). The refusal of a `Finite` or `Lasso` trace carries FR-645's
  `trace-kind-mismatch` fields.

### Required FSpec definition

This requirement relies on FSpec FR-090, FR-091, FR-092, FR-094 and FR-160 for
profile selection, eligible instants, deadlines and possibility sets. FSpec
FR-091 says only that an empty window's truth is emitted after completeness and
that before then the result is "pending or incomplete". The evaluator needs the
established-window rule, the `Pending`/`Indeterminate` partition, the future
reach and the equal-stamp eligibility rule above. Until FSpec states them this
requirement is the definition the evaluator implements. The matching FSpec
FR-091 and FR-094 amendment is written in `filament-specification` and is tracked
as its own ticket, referenced from QSL-1493; it is not part of this repository.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-501-AC-1 | Over a `TimestampedTrace` with stamps 0, 2, 5 ms, `W` 5, `Complete { through: 5 }`, scope `Closed`: with `p` true at stamps 0 and 5 and false at 2, `always[0,5] holds(p)` `on origin` is `Completed(false)` at position 0; with `p` true at all three it is `Completed(true)`; `eventually[0,1] holds(p)` with `p` true only at stamp 2 is `Completed(false)` at position 0 (the position stamped 2 is outside `[0,1]`), and `eventually[0,2] holds(p)` is `Completed(true)`. With a position stamped 6 added, `[0,5]` still excludes it, and a position stamped 5 is included. | Test (TC-1295) |
| FR-501-AC-2 | One position stamped 0 with `p` true, `W` 1, `Complete { through: 1 }`: `always[0,1] holds(p)` is `Completed(true)` (no synthetic false atom after closure) where the same valuations under event-position false-extension give `Completed(false)` (FR-043-AC-2). With the same single position, `W` 3 and `Complete { through: 3 }`: `eventually[2,3] holds(p)` is `Completed(false)` and `always[2,3] holds(p)` is `Completed(true)` (empty windows of an established activation). | Test (TC-1295) |
| FR-501-AC-3 | Stamps 0 and 1 with `p` false at both, `W` 1, `Complete { through: 1 }`, scope `Open`: `eventually[0,5] holds(p)` is `Pending { where: 0, deadline: 5 }`; re-evaluated with the same two positions, `W` 5 and `Complete { through: 5 }`, with no further observation, it is `Completed(false)`. With `p` true at stamp 1 and `W` 1 it is `Completed(true)` while the scope is `Open` (decisive witness), and `always[0,5] holds(p)` with `p` false at stamp 1 and `W` 1 is `Completed(false)` while `Open` (decisive counterexample). | Test (TC-1295) |
| FR-501-AC-4 | Stamps 0, 2, 5, `eventually[0,5] holds(p)`, `W` 5, `Complete { through: 5 }`: with `p` false at 0 and 5 and its valuation absent at stamp 2, the result is `Indeterminate { where: 0, reason: MissingValuation { position: 1, atom: p } }`; with `p` true at 5 and absent at 2 it is `Completed(true)`; with a fourth observation stamped 2 (stamps 0, 2, 2, 5), `p` true at one of the two stamped 2, false at the other and false elsewhere, it is `Indeterminate` with `ConflictingValuation { position: 1, atom: p }`; with the absence at stamp 2 of the three-position trace and `W` 3 it is `Pending { deadline: 5 }`. None is `Completed(false)`. | Test (TC-1295) |
| FR-501-AC-5 | Stamps 0, `p` true, scope `Closed`, `W` 5, completeness `Incomplete`: `always[0,5] holds(p)` is `Indeterminate { reason: IncompleteInput }`, and the same trace with `Complete { through: 5 }` is `Completed(true)`; with completeness `Incomplete`, `eventually[2,3] holds(p)` is `Indeterminate { reason: IncompleteInput }` and not `Completed(false)`; with `Complete { through: 2 }` and `W` 3 it is also `Indeterminate`. | Test (TC-1295) |
| FR-501-AC-6 | Stamps 0 and 3, `q` true at 3, `W` 3, `Complete { through: 3 }`: `eventually[0,3] holds(q)` is `Completed(true)` (the position exactly at the inclusive deadline participates). Stamps 0 and 4, `q` true at 4, `W` 4, `Complete { through: 4 }`: `eventually[0,3] holds(q)` is `Completed(false)`. One position stamped 0 with `p` false, `W` 3, `Complete { through: 3 }` and no later observation: `eventually[0,3] holds(p)` is `Completed(false)`. A watermark supplied as half-open `[.., 3)` with no FSpec FR-289 mapping proving inclusive coverage is treated as `W` 2. | Test (TC-1295) |
| FR-501-AC-7 | Stamps 0, 1, 1 (positions 1 and 2 share stamp 1) with no order keys: `holds(p) until[0,1] holds(q)` refuses `invalid_runtime_input`/`invalid-value` at position 2, and so do `release` and, anchored at position 2 where positions 1 and 2 participate, `holds(p) since[0,1] holds(q)` and its `triggered` dual, each at stage `evaluate`; `eventually[0,1] holds(p)` over the same positions evaluates. With distinct keys from one order authority on positions 1 and 2 `until` evaluates; with keys from two order authorities it refuses; with a key on position 1 only it refuses at position 2. | Test (TC-1295) |
| FR-501-AC-8 | Stamps 3 and 4 (the trace begins at 3), activation `on each`, `once[0,4] holds(p)` (future reach 0, so each activation is established at `W` 4 with `Complete { through: 4 }`) with `p` false at both: lower-boundary kind `HistoryCutoff` gives `Indeterminate { where: 0, reason: MissingHistory }` (the activation at position 0, the first in position order, reaches before the trace; the one at position 1 reaches back to tick 0 and is `Indeterminate` too) and `AuthoritativeOrigin` gives `Completed(false)`; with `p` true at stamp 3 both kinds give `Completed(true)`. | Test (TC-1295) |
| FR-501-AC-9 | With the trace input's cover `Counter { uncertainty: 0 }`, a request `holds(req)` at tick 0 and `holds(req) implies eventually[0,3000] holds(ack)`, `W` and completeness through 3001: `ack` first at tick 2998 gives `Completed(true)`, at tick 3000 gives `Indeterminate { reason: StraddlesBound }`, and at tick 3001 gives `Completed(false)`; under `Exact` cover the three give true, true and false. The ack ticks 2997, 2998 and 3003 with uncertainty 1 (`W` and completeness through 3003) give FSpec `tick-cover-vectors.json` `TCV-06` to `TCV-08`; `TCV-02`, `TCV-05` and `TCV-09` to `TCV-15` are checked by calling the comparison functions `within_bound` and `definitely_before` directly, because the bounds 0, 1 and -1 and the `definitely_before` pairs are not clause intervals. | Test (TC-1295) |
| FR-501-AC-10 | `eventually[0,2] holds(p)` `on each` over positions stamped 0 and 10 with `p` false at both, `W` 10, `Complete { through: 10 }`: the activation at position 0 is definitely false and the one at 10 is `Pending`, so the outcome is `Completed(false)` at position 0. With `p` true at stamp 0 the outcome is `Pending { where: 1, deadline: 12 }`, not `Completed(true)`. | Test (TC-1295) |
| FR-501-AC-11 | From source, a unit selecting the finite-window profile with a clause `eventually[0,5] holds(c.level > 0)`, run through `run_clause` over `TraceInput::Timestamped` reports `success` (exit 0) for AC-1's closed-complete true case, `violation` (exit 10, position 0) for a closed-complete false case, `pending` (the exit of FR-285's pending supplied-trace clause row) for AC-3's `Pending` case and `indeterminate` (exit 11, cause `MissingValuation`) for AC-4's first case; a multi-item run holding that item and a `violation` exits 10, and one holding it and a `success` exits 11; it reports no `unsupported_profile` and no `ProfileNotEvaluated`, and the same clause over `TraceInput::Finite` reports stage `admit`, `invalid_runtime_input`/`invalid-value`. | Test (TC-1295) |
| FR-501-AC-12 | Over AC-1's trace, `eventually[0,5] holds(p)` `on origin` makes 7 stage-local visits: the `eventually` node at position 0, the `holds` atom at each of the 3 eligible positions, and one scan for each of the 3 positions. With `temporal_evidence.evaluation_steps` bound to 6 it returns typed `Incomplete` naming that limit and the denied visit's location, with no truth; with bound 7 it returns its verdict and usage 7. A sibling activation settled before the denied visit keeps its verdict. Running any request of AC-1 to AC-11 twice gives equal outcomes. | Test (TC-1295) |
| FR-501-AC-13 | With the trace input's cover `Counter { uncertainty: 1 }` and AC-9's clause and request at tick 0, `Complete { through: 3002 }`: `W` 3001 and no `ack` gives `Pending { deadline: 3002 }`, and `W` 3002 gives `Completed(false)`. With `Exact` cover `W` 3000 and `Complete { through: 3000 }` already gives `Completed(false)`. | Test (TC-1295) |
| FR-501-AC-14 | Over AC-1's trace with `p` true at 0 and 5, false at 2, and `W` 5, `Complete { through: 5 }`: `always[0,5] holds(p)` reports basis `closed-scope` with scope `Closed` and `decisive-counterexample` with scope `Open`, and the verdict `Completed(false)` in both; its decision support is exactly {(position 1, p)}. `eventually[0,5] holds(p)` over stamps 0, 2, 5 with `p` false, false, true reports basis `closed-scope`, verdict `Completed(true)`, support {(position 2, p)}. A `Pending` result reports basis `unsettled` and an `Indeterminate` result reports basis `unavailable` with no truth. | Test (TC-1295) |
| FR-501-AC-15 | The report keeps scope closure, surrounding-execution closure, assessment-execution disposition and input completeness as four fields: changing the scope from `Closed` to `Open` changes the basis and the scope field and no other field or the verdict; changing the surrounding execution changes only its field; an `Incomplete` (work) outcome reports assessment `Failed` where a verdict reports `Completed`; changing completeness from `Complete { through: 5 }` to `Incomplete` changes the verdict class exactly as AC-5 states and no closure field. | Test (TC-1295) |
| FR-501-AC-16 | Evaluating AC-1's request twice gives one result identity; changing the stamp unit, the cover, any one stamp, valuation, order key, `W`, `through`, the lower-boundary kind or a configured visit bound, each alone, gives a distinct identity, and the earlier result is neither reused nor rewritten. | Test (TC-1295) |
| FR-501-AC-17 | `Complete { through: 9 }` with `W` 5 for `eventually[0,5] holds(p)` over stamps 0, 2, 5 with `p` false, false, false is `Completed(false)` (the activation is established at 5); with `W` 3 it is `Pending { deadline: 5 }`. A trace with no positions is refused at stage `admit`, `invalid_runtime_input`/`invalid-value`, before any position is visited; AC-7's equal-stamp refusal is at stage `evaluate`. | Test (TC-1295) |
| FR-501-AC-18 | Over AC-1's request, listing the observations in the order of stamps 5, 0, 2 gives the outcome, the decision support and the `result_identity` that listing 0, 2, 5 gives. | Test (TC-1295) |
| FR-501-AC-19 | Over AC-1's request listed as stamps 5, 0, 2 with `p` true at 0 and 5 and false at 2, the outcome is `Completed(false)` at position 0 and the decision support is {(position 1, p)}: positions are indices in canonical order, not in the listed order. | Test (TC-1295) |
| FR-501-AC-20 | The `until` of AC-7 over distinct keys from one authority gives one outcome for the listed order and for its reverse. | Test (TC-1295) |
| FR-501-AC-21 | Four observations at one stamp, keyed A1, A2 (authority A) and B1 (authority B) and one without a key, listed in each of three different orders, give one canonical order (A1, A2, B1, the keyless one) and one `result_identity`. | Test (TC-1295) |
| FR-501-AC-22 | A `Timestamped` trace input that names no cover evaluates AC-9's clause as under `Exact`: `ack` at tick 2998, 3000 and 3001 gives true, true and false. | Test (TC-1295) |
| FR-501-AC-23 | Over stamps 0, 2, 2, 5 with `eventually[0,5] holds(p)`, `W` 5 and `Complete { through: 5 }`, `p` true at both observations stamped 2 and false at the others is `Completed(true)` and not `Indeterminate`. | Test (TC-1295) |
| FR-501-AC-24 | A `Timestamped` input that supplies `Counter { uncertainty: 1 }` gives AC-13's outcomes, and the same input with the cover `Exact` gives a different verdict for `W` 3001 and `Complete { through: 3002 }` and a different result identity. | Test (TC-1295) |
| FR-501-AC-25 | A `Timestamped` input whose `execution` is `Open` and one whose `execution` is `Closed` report the surrounding-execution closure they carry and give the same verdict. | Test (TC-1295) |
| FR-501-AC-26 | Stamps 0, 1, 1 with positions 1 and 2 both keyed `(A, 1)` (one order authority, one key) and valuations that differ in a third atom, so that the two observations have distinct identities: `holds(p) until[0,1] holds(q)` and its `release` dual `on origin`, and `holds(p) since[0,1] holds(q)` and its `triggered` dual `on each` (the anchor at position 2, where positions 1 and 2 participate), refuse at stage `evaluate`, `invalid_runtime_input`/`invalid-value` at position 2, for the listed order and for the two keyed observations listed in reverse, and do not evaluate with the identity order as the tie-break; `eventually[0,1] holds(p)` over the same trace evaluates and gives one outcome and one `result_identity` for both listings. | Test (TC-1295) |
| FR-501-AC-35 | For each of 12 and 13 consecutive positions in an exact closed trace, if every `p` valuation is absent, `always[0,N] (holds(p) or not holds(p))` is `Completed(true)`: each missing cell is one shared completion of `p`, not two independent choices for the positive and negated occurrences. | Test (TC-1295) |
| FR-501-AC-27 | With the cover `Bounded { uncertainty: 2 }` in ms, a request `holds(req)` stamped 0 and `holds(req) implies eventually[0,10] holds(ack)`, `W` and `Complete { through: 17 }`: `ack` stamped 5 gives `Completed(true)`, stamped 10 gives `Indeterminate { reason: StraddlesBound }` and stamped 15 gives `Completed(false)`; with no `ack`, `W` 11 gives `Pending` and `W` 12 gives `Completed(false)`. Under `Exact` the three stamps give true, true and false. | Test (TC-1546) |
| FR-501-AC-28 | Observations with interval stamps `[3, 5]` and `[4, 6)` and no order keys refuse `holds(p) until[0,5] holds(q)` `invalid_runtime_input`/`invalid-value` at the later position, while `eventually[0,5] holds(q)` evaluates; an interval stamp `[6, 5]` and one `[5, 5)` each refuse `invalid_runtime_input`/`invalid-value` at the observation; an interval stamp `[0, 1]` under `Bounded { uncertainty: 5 }` is read as `[0, 1]`. | Test (TC-1546) |
| FR-501-AC-29 | With `AllowedLateness { lateness: 2 }` and `eventually[0,5] holds(p)` `on origin` over observations stamped 0 (arrival 0), 4 (arrival 6, `p` true) and 3 (arrival 6, `p` true): `W` 6 gives `Pending` and `W` 7 gives `Completed(true)`; the observation stamped 3 is in the `late` list with arrival 6 and anchor 0 and is not read. With only the stamp-3 observation true, `W` 7 gives `Completed(false)` and the same `late` entry. With `FixedInstant { cutoff: 5 }` the stamp-3 observation is `late` and an observation stamped 6 with arrival 6 is `on-time`. | Test (TC-1547) |
| FR-501-AC-30 | AC-29's request with no late-data cutoff reads all three observations and its result writes no `late` member; adding the cutoff changes the result identity; with `HistoryCutoff` and the cutoff together, `once[0,4] holds(p)` reports `MissingHistory` for the activation that reaches before the trace and no observation is `late` because of it. | Test (TC-1547) |
| FR-501-AC-31 | TC-1295 rows 45–47, run over both source and checked-package routes with equal caller sources, preserve the false verdict, `closed-scope` basis and position-1 decision support while rendering every atom use with its exact whole caller text and captured expression locus. This holds for byte-identical and differently spelled shared atoms and descending captured occurrence ordinals. Neither route chooses a candidate by rank, changes checked atom identity or adds an attribution refusal. | Test |
| FR-501-AC-32 | TC-1295's timestamped aggregate controls use each captured consuming use for named aggregates and decision-support names on both routes, retaining exact authored duration bounds and omitted or explicit default min_count in the label. The supported trace-subject and supplied-sample forms preserve those names and loci on source and package routes; model-subject window aggregates retain FR-194 and FR-330-AC-8's compile refusal. The original evaluator result, basis, support positions and insufficient-data counts are unchanged, without attribution refusal or a new outcome row. | Test |
| FR-501-AC-33 | `eventually[0,5] holds(p)` `on each` with a guard true only at position 0, `p` true at stamp 0 and a second position stamped 500: with scope `Closed` and `Complete { through: 100 }` the outcome is `pending` with basis `unsettled`; with `Complete { through: 505 }` it is `success` with basis `closed-scope`; with scope `Open` and `through` 505 it is `pending`. A `run` and a `monitor` session over the same records report the same. | Test |
| FR-501-AC-34 | For an exact point trace with one true valuation per tick and closed complete progress through the last window, `always[0,2] holds(p)` `on each` holds at 8,000 and 16,000 positions. At N positions it scans exactly `3N - 3` eligible positions, visits N operator instances and performs N atom lookups. No out-of-window position consumes a scan visit. | Test |

## Dependencies

- FR-043 (the legacy behavior this requirement succeeds), FR-326 (profile identity
  and horizon), FR-327 (evaluator, work and outcomes), FR-330 (entry), FR-502
  (progress contradiction), FR-106 (observations).
- FSpec FR-090, FR-091, FR-092, FR-094 and FR-160. The FSpec FR-091/FR-094
  amendment is tracked as a separate `filament-specification` ticket.
- FR-043-AC-14 (`/2` clock-parameter authentication, `Refusal::Binding`) is not
  restated here: its successor is the authenticated temporal binding tracked by
  QSL-1384 and QSL-1446, and it remains a GAP row of FR-499 until they land.
- ADR-026 MN-2 and FSL FR-251 (half-open counter cover, which FSpec FR-160 now
  fixes).

## References

- Linear QSL-858 (deletion of `src/temporal` waits on this requirement).
- Legacy behavior parity list: `src/temporal/formula.rs` `offsets`, `established`
  and `window`; `src/temporal/profile.rs` `extends_false`/`advances_on_progress`.

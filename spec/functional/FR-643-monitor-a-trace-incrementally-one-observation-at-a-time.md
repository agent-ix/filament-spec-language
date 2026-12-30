---
id: FR-643
title: "Monitor a trace incrementally, one observation at a time, with carried state"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-033
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-283
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-330
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-820
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-502
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-641
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-194
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-642
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-644
    type: references
  - target: ix://agent-ix/filament-specification/FR-114
    type: implements
  - target: ix://agent-ix/filament-specification/FR-094
    type: depends_on
---
# FR-643: Monitor a trace incrementally, one observation at a time, with carried state

## Description

`fsl-analyze` SHALL provide a stepping monitor, `MonitorSession`, that takes the
observations of one trace one at a time and reports, after each, the status of
every selected temporal clause. Between steps it carries the state the next step
needs: the positions still readable by an open activation or a past operator, each
clause's open obligations and settled result, the progress ledger (FR-502) and the
stamp order. Each clause's status after every step agrees with FR-283's batch
`monitor` over the trace observed so far (FSpec FR-114), in the sense "Batch
equality" states, and a result once settled never changes.
The session can be checkpointed to bytes and resumed, so a monitor restarted
after a crash continues from its state instead of starting a fresh complete
stream (FSpec FR-094-AC-6).

Runtime sources and aggregators SHALL feed this same session boundary. An
adapter maps each selected event, log record or metric sample to an admitted
snapshot or record sample and preserves its source order and configured time
binding. Direct delivery and delivery through an aggregator SHALL use the same
monitor semantics. The adapter SHALL submit progress only when the source
supplies an explicit watermark or completeness assertion; silence, a poll, or
an empty delivery interval is not evidence that a trace position occurred or
that a window is complete. A refusal or unavailable source value SHALL remain
visible as such and SHALL NOT be translated into a passing observation.

## Use case

A service streams state snapshots from a running rover. The operator opens a
session over the rover's three safety clauses and feeds each snapshot as it
arrives. The `NoCollision` clause settles `violation` the moment a decisive
snapshot arrives; the deadline clause stays `pending` until its window passes;
the session's checkpoint is written every minute, and after a restart the session
resumes from the last checkpoint with the same verdicts.

## Inputs

```rust
type Failure = StageFailure<MonitorRefusal>;

impl<'a> MonitorSession<'a> {
    pub fn open(
        package: &'a CheckedPackage,
        request: MonitorOpen<'a>,
        limits: &MonitorLimits,
        cancel: &Cancel,
    ) -> Result<MonitorSession<'a>, Failure>;
    pub fn step(&mut self, observation: MonitorObservation<'_>, cancel: &Cancel)
        -> Result<MonitorStep, Failure>;
    pub fn assert_progress(&mut self, progress: ProgressAssertion, cancel: &Cancel)
        -> Result<MonitorStep, Failure>;
    pub fn assert_through(&mut self, through: ExactRational, cancel: &Cancel)
        -> Result<MonitorStep, Failure>;
    pub fn finish(self, cancel: &Cancel) -> Result<MonitorOutcome, Failure>;
    pub fn checkpoint(&self) -> Result<MonitorState, Failure>;
    pub fn resume(
        package: &'a CheckedPackage,
        state: &MonitorState,
        request: MonitorOpen<'a>,
        limits: &MonitorLimits,
        cancel: &Cancel,
    ) -> Result<MonitorSession<'a>, Failure>;
}

pub struct MonitorOpen<'a> {
    pub clauses: Vec<MonitorClause>,
    pub kind: MonitorTraceKind,
    pub lower_boundary: ProgressLowerBoundary,
    pub binding: Option<TraceBinding>,
    pub cover: Option<TimestampedCover>,
    pub ledger: Option<ProgressLedger>,
    pub packages: &'a ModelPackageInput,
    pub sources: &'a [Source],
    pub temporal_selections: &'a [TemporalClockSelection],
}

pub enum MonitorTraceKind { Finite, Progressed, Timestamped, Timed }

pub struct MonitorObservation<'a> {
    pub position: MonitorPosition<'a>,
    pub stamp: Option<MonitorStamp>,
    pub order_key: Option<TimestampedOrderKey>,
    pub missing: &'a [TimestampedMissingValuation],
}

pub enum MonitorPosition<'a> { Snapshot(&'a [u8]), Sample(&'a str) }
pub enum MonitorStamp { Tick(u64), Exact(ExactRational) }
```

`clauses`, `packages`, `sources`, `temporal_selections` and `limits` are FR-283's.
`kind` names the trace kind the observations form (FR-641); `binding`, `cover`
and `lower_boundary` are the members FR-641 gives that kind. `MonitorLimits` adds
`retained_positions` (setting `monitor.retained_positions`), the most
observation values one clause's evaluation state holds at once (FR-820
`retained()`): a bound on the admitted values the session holds, not a
count of positions seen. It also adds `retained_identities` (setting
`monitor.retained_identities`, published default 4,096), the length of the
sliding position-identity window for observed counterexamples and covered
progress. `assert_through` is the `Timed`
kind's completeness assertion: FR-642's `through`, the stamp up to which the
recording is complete.

An ingress adapter SHALL provide the typed `MonitorObservation` or an explicit
progress call; it SHALL NOT bypass package admission, clause evaluation,
ordering checks, or checkpoint identity checks. A source event that cannot be
represented by the selected model subject or record trace subject is refused
and leaves the session unchanged. Input-to-subject mapping and timestamp
binding are fixed for the session and are included in its checkpoint identity.

`open` and `resume` are each bounded lifecycle calls. Every accepted or
refused `step`, `assert_progress`, `assert_through` and `finish` call is also
bounded independently by a finite monotonic deadline armed on that call's
`Cancel` handle. The frontend uses FR-255's finite default
(`TBD(measurement)`) when no shorter deadline is supplied. These streaming
monitor routes never accept `DeadlineSupply::Unbounded`, including for a
trusted local caller: a long-lived session is bounded one operation at a
time, rather than by an unbounded call.

`missing` is a borrowed slice of the existing
`TimestampedMissingValuation { position: u64, atom: u64 }` entries of
[FR-641](FR-641-carry-every-temporal-trace-kind-and-the-progress-ledger-on-the-run-request.md).
An empty slice marks no valuation absent. Each entry's `position` is the
zero-based observation index assigned by this accepted `step`, not a stamp or
counted-call number. Its `atom` has the same checked-clause formula-node meaning
as the batch request, including the aggregate atom of
[FR-194](FR-194-evaluate-window-aggregates-in-monitors.md). The observation still
supplies an admissible snapshot or complete record sample; `missing` marks
absent atom evidence rather than removing fields from that input.

### Decision: the accepted shape of the public API

Five points of the session's public API follow FSL's existing monitor and
spine APIs rather than a first sketch, and are accepted as its contract:

- **Errors are `StageFailure<MonitorRefusal>`.** Every entry returns FR-283's
  `StageFailure`, so a refusal (`Refused(MonitorRefusal)`), a cancellation
  and an internal fault are told apart exactly as the batch `monitor`
  reports them, and a caller handles both with one match.
- **`MonitorPosition::Sample` is canonical text.** A record sample is passed
  as its canonical JSON object text (JCS), not a parsed `Value`. The text is
  the sample's canonical value, which the session admits without
  re-serializing. It is not the position's identity: a record-sample
  position is identified by its index in the trace (FR-330), so two equal
  samples at different indices are distinct positions, each cited by its
  own index. To refuse a changed sample at a covered index (FR-502), each
  clause's carried state keeps a content fingerprint of every covered
  sample (FR-993). That fingerprint is integrity data, not identity
  (ADR-013 §2): it is written in the ledger's covered entries and the
  checkpoint, never in a report's verdict members. `step` always assigns the
  next index; a re-delivered sample reaches a covered index through a later
  request's trace checked against its input ledger (FR-502).
- **Reports are shared, not copied.** The session's `ClauseStatus` holds its
  FR-283 `MonitorRecord` and that record's `ClauseRunReport` behind an
  `Arc`: a settled report is returned at every later step
  unchanged (Finality), so each step shares it rather than cloning a
  counterexample that may list many positions.
- **`checkpoint` returns `Result<MonitorState, Failure>`.** Writing the
  state serializes the ledger, the binding and each clause state, and that
  serialization is the only step that can fail. The fault is returned as
  FR-283's internal-fault arm of `StageFailure` rather than a state that
  lacks a member; no refusal and no cancellation is possible, because
  `checkpoint` reads no input and does no evaluation.
- **`open` and `resume` take the request by value.** The session keeps the
  request for its life (clause selections, kind, binding, sources), so it
  owns `MonitorOpen<'a>`, borrowing only the package and the inputs the
  request itself borrows, for the lifetime `'a` of the session.

## Outputs

- `MonitorStep`: for each clause, in `clauses` order, its name and its
  `ClauseStatus`, `Settled(MonitorRecord, Settlement)` or
  `Pending(MonitorRecord)`, and the names of the clauses whose status changed
  at this step. The `MonitorRecord` (FR-283) holds the clause's report, which
  is `B(k)` or `B(s)` ("Batch equality"). The `Settlement` records how the
  clause settled ("Settlement" below). A status changes when the clause
  passes from `Pending` to `Settled`, or when its report's category or
  disposition changes. A step that finds later breaches of a settled clause
  names the clause as changed and lists one `Settled` status for each of them
  ("Later breaches"), so a clause can have more than one status in a step.
- `MonitorOutcome`: FR-283's outcome over the whole trace, with the final
  ledger when the kind carries progress, and each settled clause's
  `Settlement`.
- `MonitorState`: the checkpoint, bytes in the closed JSON form
  `filament.monitor-state/5`: the package identity, the content the session
  reads (`integrity`: a SHA-256 digest of each source's text in the order the
  package was checked from them, and of each domain package's canonical bytes,
  ADR-013 §2), the timestamp cover and temporal clock selections (`reading`),
  the open request's clause
  selections, kind, binding and lower boundary, the number of positions seen,
  the identities and stamps of the positions a counterexample can still cite,
  each settled clause's report, and the FR-820 `ClauseState` bytes of each
  unsettled clause and of each settled clause still read for later breaches
  (which hold the admitted values it retains and the FR-993 content
  fingerprints of its covered samples), and the ledger in
  `filament.progress-ledger/1` form (FR-641). The checkpoint preserves the
  absolute position of the carried suffix and the progress ledger's expiry
  boundary, together with the cumulative counts used by FR-644.
  For a clause settled on `monitor.retained_positions`, its slot records
  `trigger: "limit"`, `limited: "monitor.retained_positions"` and an
  `incomplete` object with exactly `limit: "node count"`, `setting:
  "monitor.retained_positions"` and `value`, the original configured cap as
  an unsigned 64-bit JSON integer. A typed evaluator stop keeps the separate
  `limited: "stop"` form and its stop record.

## Behavior

- **Batch equality.** Write `B(k)` for the report FR-283's `monitor` gives a
  clause over the trace of the first `k` observations, of the session's kind,
  with the latest progress assertion (its `scope` and its `execution`, which
  is `open` when no assertion has been made), the latest `through` for a
  `Timed` session, and the ledger the session was opened with. A live
  fixed-sample `Progressed` prefix with no assertion, or with real
  observations beyond the retained assertion, reads through the last real
  sample with `Incomplete` input and the retained scope and execution
  closure. This reading adds no silent samples and makes no new progress
  assertion or ledger entry. An explicit batch request remains subject to
  FR-504's consistency checks. After the
  `k`-th counted call ("Counted calls") of `step`, `assert_progress` or `assert_through`:
  - a clause still `Pending` SHALL report exactly `B(k)`;
  - a clause that settled at call `s <= k`, other than on a limit, SHALL
    report exactly `B(s)`, the batch report over the prefix that decided it,
    and `B(k)` SHALL have the same category and truth as `B(s)`; the reading
    that decided it is its `Settlement` ("Settlement"), never part of its
    report. A clause settled on a limit reports the limit report
    ("Settlement").
  - "Exactly" here and "member for member" in FR-820 cover every verdict
    member of the report: category, truth, disposition, counterexample or
    witness, settlement and positions, except that a counterexample reaching
    below the retained identity base carries the retained suffix and
    `omitted_prefix` in place of the omitted prefix ("Retained state"). Its
    category, truth, disposition, breach positions and breach events remain
    equal to the corresponding unbounded-identity run. For traces no longer
    than the configured identity window, report bytes remain equal to the
    existing batch behavior. Reports carry no per-step or cumulative evaluator
    usage totals.
- **Missing valuations.** On a `Timestamped` observation, the session SHALL
  carry the supplied `missing` entries into the clause evaluation with the same
  meaning and atom admission as the batch monitor over the selected clauses.
  Every entry SHALL name the observation index being appended; an entry naming
  an earlier or later observation, or an atom the equivalent batch request
  refuses, SHALL refuse `invalid_runtime_input`/`invalid-value` naming `missing`
  and leave the session unchanged. On every other kind, a nonempty `missing`
  slice SHALL refuse the same way. An empty slice preserves existing behavior.
  A window reading a marked member SHALL give the batch result
  `MissingValuation`, including its position and atom, rather than omitting the
  member or reporting a quantile over the other values
  ([FR-194](FR-194-evaluate-window-aggregates-in-monitors.md), AC-17).
  Progress assertions, checkpoint/resume and subsequent steps SHALL preserve
  these absences for every retained window; "Batch equality", "Atomic steps"
  and "Finality" apply unchanged.
- **Caller bounds and deadline.** `open` and `resume` SHALL bound request
  admission and checkpoint restoration by their finite per-call deadline.
  Each advance SHALL use the supplied
  `MonitorLimits.clause` bounds for value size, retained storage and discrete
  stage counts, together with `retained_positions` and `retained_identities`
  for session state. Every bound is checked before the operation it owns; a
  stop settles the affected clause `incomplete` with the common typed stop
  record and no truth. The session exposes no per-step or cumulative evaluator
  charge totals. Each entry polls `Cancel`; expiration of its finite per-call
  deadline returns `Cancelled{source: Deadline}` and leaves the session
  unchanged as an atomic cancelled call does. A deadline stop never settles a
  clause and never supplies a verdict; already settled reports remain
  unchanged.
  A settled verdict is sound (see "Settling"), so its category and truth are
  the same over every longer prefix; its other members are not. The batch
  counterexample of a bad prefix lists every position of the prefix it was
  run over (FSpec FR-364), and an `on each` clause's batch run may report an
  earlier activation that a later position also violates. The session
  therefore keeps the report of the deciding prefix, which names what
  decided the clause and never changes, and the batch agreement for a
  settled clause is on its category and truth over each longer prefix and on
  the whole report over its deciding prefix.
- **Counted calls.** The session SHALL count, from 1, each accepted call of
  `step`, `assert_progress` or `assert_through`. A refused call (a malformed
  or out-of-order observation, a contradiction, an admission failure) and a
  cancelled call leave the session unchanged ("Atomic steps") and are not
  counted. "The `k`-th call" in "Batch equality" and `step` in a
  `Settlement` mean the `k`-th counted call, and a clause settled at
  `finish` has `step` equal to the number of counted calls made before
  `finish`.
- **Settlement.** The session SHALL report, for a clause settled with
  `trigger` `decided` or `finish`, exactly `B(s)`, the batch report over its
  deciding prefix, with no member `B(s)` lacks: for example no
  `finite_window` and no ledger on a `Finite` trace, and the basis `B(s)`
  carries. A clause settled with `trigger` `limit` is exempt from that rule
  and from the category-and-truth agreement of "Batch equality": its report
  is the `incomplete` limit report "Retained state" gives, which no batch
  run produces. The session SHALL report the reading that decided the
  clause beside its report as its `Settlement`, so the report stays
  comparable with the batch run and the reason it is final is still shown.
  `Settlement` is the closed record:
  - `step`: `s`, the counted call at which the clause settled ("Counted
    calls"), a decimal string;
  - `trigger`: `decided` (its profile's evaluator decided it, "Settling"),
    `limit` (it settled `incomplete` on a clause limit, "Retained state")
    or `finish` (it settled at
    `finish`);
  - `basis`: for `decided`, the FSpec FR-243 basis of the deciding reading:
    `closed-scope` from `B(s)` for a progressed event-position clause whose success or
    violation is decided by the qualifying complete closure assertion ("Settling"),
    the basis of FR-820's `decided`
    report for an open-scope event-position or fixed-sample reading
    (`decisive-counterexample` or `decisive-witness`),
    of FR-501's report for a finite-window clause, and of `B(s)` itself for
    an infinite-trace or timed clause; absent for `limit` and `finish`;
  - `horizon`: for `decided`, the one seen horizon of the deciding reading,
    by profile and kind:
    - event-position, over a `Finite` or `Progressed` trace, and
      fixed-sample over a `Finite` trace: `S = n - 1`, the index of the
      last position seen (FR-820 `decided`, FR-504);
    - fixed-sample over a `Progressed` trace: FR-504's seen horizon `S`,
    `min(W, through)` under `Complete { through }` covering the observed
    prefix and `n - 1` under an incomplete prefix reading;
    - finite-window (`Timestamped`): the asserted inclusive watermark `W`
      (FR-501);
    - infinite-trace: `n - 1`;
    - timed: the `through` when `assert_through` settled the clause, and
      otherwise the newest stamp;
    written as a decimal string, except a timed horizon, which is an FSpec
    FR-642 exact-rational string; absent for `limit` and `finish`;
  - `position`: for `decided`, a decimal string read from the deciding
    reading: for a `violation` (an `Undefined` that is a violation
    included), its outcome's `where`, the failing activation's position, and
    for a timed clause activated `on origin` whose formula is an `always`, the
    first position of the `always` window its operand is false at;
    for a `success`, the least position of its FR-501 decision support; and
    `null` for a reading with no `where` and no decision support; absent
    for `limit` and `finish`;
  - `through`: for a timed clause settled by `assert_through`, that value as
    an FSpec FR-642 exact-rational string; absent otherwise.
- **Finality.** Once a clause's status is `Settled`, every later step SHALL
  report the same report for it, `finish` SHALL return that report, and the
  session SHALL stop evaluating that clause, except to find its later
  breaches. A later breach never changes the settled report, settlement,
  category or truth.
- **Later breaches.** For every admitted trace kind, temporal profile and
  subject reading, the session SHALL report every breach. A breach is:
  - for a clause activated `on each`, an activation whose formula is violated
    (a guarded position counts when its guard holds); its position is the
    activation's;
  - for a clause activated `on origin` whose formula is an `always`, a position
    inside the `always` window at which the operand is false; its position is
    that position. In `always (req implies eventually[0 ms, 200 ms] ack)` each
    `req` whose deadline passes is one breach;
  - for either, a position whose value is undefined when an undecided
    activation or operand reads it: one breach at that position, however many
    activations it decides.

  The monitor SHALL report each breach once, at the first counted call or `finish`
  whose reading makes it definite. A position whose value is still unknown
  delays no other. The first breach is the clause's settlement. Each
  later one is a `Settled` status in the step that finds it, with
  - a `Settlement` whose `step` is that call, `trigger` is `decided`,
    `position` is the breach's and `horizon` is the stamp or `through` that
    decided it;
  - a report of category `violation` whose `where` is the breach's position.
    The counterexample of a violated formula lists the positions from the
    breach to the last one seen, and that of an undefined value the positions
    up to it.

  Breaches found by one call SHALL be reported in this order: the one that
  settles the clause when the call settles it, the violated ones by position,
  then the undefined positions in position order. A breach decided by
  `finish` carries trigger `finish`. In a step that finds later breaches of a clause settled
  before, these are the clause's statuses; in every other step the clause has
  the one status "Finality" gives.
  A clause has no later breach, and the session SHALL drop its state, when it
  settled `success` or on a limit; when it is activated `on origin` and its
  formula is not an `always`, because it has one activation; and once the
  `always` window has ended with every operand in it decided.
  When the state of a clause read for later breaches would exceed
  `retained_positions`, or a call reaches one of the
  clause's bounds, the session SHALL report one last `Settled` status with the
  limit report and `trigger` `limit`, and drop the state: breaches after that
  call are not reported. The clause's settled report stays the violation.
- **Settling.** The session SHALL settle a clause at the first call at which
  its profile's evaluator returns a decided verdict over the observations
  seen, and SHALL NOT settle it at any other call before `finish`:
  Every admitted bounded interval has a finite upper endpoint. Once the trace
  kind's explicit progress or end-of-input establishes that endpoint's
  coverage, the session SHALL report the applicable window result at that
  call as `success`, `violation`, `indeterminate`, `refusal` or a typed
  `incomplete` result. A bounded window cannot remain pending solely because
  it has not closed.
  Silence alone does not establish coverage, and the caller bounds remain
  explicit incomplete outcomes.
  - infinite-trace: a good prefix (`success`, truth `true`), a bad prefix of
    a formula in FR-328's safety fragment (`violation`), or an `Undefined`
    that is a violation. `Reaches` (`eventually holds(r.level = 2)`) settles
    `success` at the call that sees level 2 (FR-330-AC-2); a formula with no
    good or bad prefix seen yet stays `Pending`;
  - event-position and fixed-sample (closed-trace) profiles: FR-820's
    `decided` verdict, FR-504's open-scope reading of the positions seen, when
    it is definite. Its seen horizon is `S = n - 1` over a `Finite` trace and
    FR-504's `S` over a `Progressed` trace: `n - 1` for an event-position
    clause, and for a fixed-sample clause `min(W, through)` under
    `Complete { through }` and `n - 1` under `Incomplete`, so a watermark
    alone, with its silent samples, can decide it (FR-504-AC-1). It is
    definite (basis `decisive-counterexample`
    or `decisive-witness`). The closed reading `B(k)` of a short prefix is
    not decided: a bounded `eventually` whose window runs past the newest
    position is violated under false extension and may be satisfied by the
    next observation, so the clause stays `Pending` while `B(k)` reports that
    closed verdict;
  - finite-window: a verdict FR-501 reports with a decisive basis; and, when
    the retained progress scope is `Closed`, a verdict whose every
    activation's window the asserted progress has established: FR-502
    forbids reopening a closed scope, and the session refuses every
    observation after it ("Order"), so no later activation can open;
  - timed: a `violation` whose deciding window ends below the newest stamp,
    or at or below the latest `through`. Stamps are monotone and a
    decreasing stamp is refused, so once a stamp above a window's end is
    accepted no later observation can fall inside that window, and the
    window is complete without `through`; this is FR-642's reading of a
    window covered by the recording's stamps (FR-642 "Use case"), with
    `through` covering a window the stamps do not reach. A `success` of a
    timed clause settles only at `finish`, because a later timed position
    can open an activation the recording has not yet covered; an unbounded
    timed `always` stays `pending` even then (FR-642-AC-2).
  An `on each` clause reports `success` only under
  [FR-501](./FR-501-evaluate-a-temporal-clause-under-the-timestamped-event-finite-window-profile.md)
  "A whole `on each` clause".
- When an accepted progress assertion first establishes both closures and complete coverage through the newest actual position of a progressed event-position trace, the session SHALL settle a whole `on each` clause whose `B(k)` report is `success` under the closed scope.
  This applies when an earlier assertion closed the scope. The settlement uses
  the closed `B(k)` report with trigger `decided`, basis `closed-scope`, and
  horizon at the newest actual position. Completeness may cover that position
  while the retained watermark is lower. A later watermark supplies no event.
  An open-scope decisive witness or counterexample still follows the carried
  `Advance.decided` rule. Before the qualifying assertion, observations leave a
  satisfied whole `on each` clause unsettled.
  A finite event-position trace and a fixed-sample trace settle whole-clause
  success only at `finish`. A timestamped clause settles at the call whose
  progress closes the scope and covers its windows. A timed finite recording
  never reports it (FR-642).
  Each of these is sound: a decided verdict holds for every extension of
  the trace, so settling never reports a verdict the batch run over a longer
  prefix contradicts. The rule is not complete: a clause whose verdict is
  already fixed but which its evaluator does not detect as decided, such as
  a window atom that is true over every trace, stays `Pending`.
- **Settling at finish.** The session SHALL settle, at `finish`, every
  clause that has not settled before it.
- **Through.** The session SHALL accept `assert_through(X)` on a `Timed`
  session only, and SHALL keep `through` monotone: an `X` below the newest stamp is refused
  `timed-through-before-last-stamp` (FR-642), and one below a `through` already
  asserted is refused `timed-stamps-decrease` (FR-645), each leaving the
  session unchanged. When `through` `X` has been asserted, the session SHALL
  refuse a `Timed` observation stamped at or below `X` with `timed-stamps-decrease`,
  reading `X` as the stamp before it, and SHALL leave the session unchanged:
  `through` asserts that no further position exists up to `X` (FR-642). On any other kind it is refused `invalid-request`
  naming `through`.
- **Trace end.** `finish()` SHALL return, for each clause not yet settled,
  `B(n)` over all `n` observations, and for each settled clause its settled
  report. It ends the session and adds no closure of its own, because the
  closure of the trace is fixed by the trace: a `Finite` trace has one
  reading per profile, closed by false extension under event-position and
  fixed-sample and a prefix under infinite-trace (FR-327, FR-283 "Finite
  traces"); a `Progressed` or `Timestamped` trace is closed exactly as its
  latest progress assertion's `scope` and `execution` say, which FR-502 does
  not let a later record revise; a `Timed` trace is complete up to its
  latest `through` (FR-642). A caller that wants a closed progressed trace
  asserts progress with scope `closed` before finishing.
- **Observed-position root.** The session SHALL report every false atom
  of the event-position root defined by FR-326 at its actual observation
  position. When an observation or progress assertion is refused, the
  monitor session SHALL preserve its observation position and carried state.
  A finite all-true prefix remains pending
  until finish and finishes successfully when nonempty. Finishing emits no
  additional breach. Progressed sessions use FR-504's admitted scope.
  Checkpoint and resume preserve the first settled report, the admitted
  absolute position, and later breach delivery.
  The session SHALL summarize observed predicates as it admits observations.
  A progressed session SHALL retain the fingerprints needed by its next real
  progress assertion under the existing progress coverage and storage limits.
  Releasing an observation from the evaluator's tape leaves those limits in force.
- **Retained state.** Each clause's evaluation is FR-820's carried
  `ClauseState`, advanced once per call. The session SHALL hold an
  admitted value only while a clause can still read it (FR-820 "Summarized
  positions"). When advancing a clause would make its `retained()` exceed
  `retained_positions`, that clause SHALL settle `incomplete` with the limit
  record `{limit: "node count", value, setting: "monitor.retained_positions"}`.
  A settled clause read for later breaches keeps its first report and emits
  one final limit status. The session drops the clause's live state and the
  other clauses continue.
  For a configured window of length `K`, the session SHALL retain the
  latest `K` position identities in one shared sliding window, with absolute
  base `max(0, n - K)` after `n` accepted observations. Positions,
  settlements, stamps and watermarks remain absolute. After each accepted
  advance, the session SHALL drop identity-indexed evidence below the base
  from the seen-position set, timed-stamp index, letter tape, carried trace-input
  listings, carried admissions, timed carries and cached text. An open
  obligation or past operator may keep a summary of older values it still
  needs, subject to `retained_positions`; it SHALL NOT pin the older position
  identities. Reaching the identity-window boundary SHALL NOT settle a clause
  or produce `incomplete`.

  A counterexample that requires an earlier prefix reports only the retained
  suffix and FSpec FR-364's canonical decimal `omitted_prefix` count. The
  `omitted_prefix` member is absent when no prefix was omitted. The progress
  ledger keeps its latest `K` covered entries per binding, where `K` is the
  same identity-window setting. The session SHALL refuse a re-delivery at or
  below the watermark when its identity has aged out, as a progress
  contradiction. The session never accepts it without comparing retained
  evidence. The session's checkpoint SHALL preserve only the current identity
  window and its absolute
  base, plus semantic summaries and obligations still required under
  `retained_positions`; it SHALL not grow with discarded identity history.
- **Counts.** The session SHALL count accepted observations and each
  definite breach, including breaches decided at finish. It counts each
  accepted observation with one or more missing valuations as one gap.
  The streaming ingress may record a refused input as one gap after the
  refusal is committed. A clause limit that ends breach tracking makes its
  breach count incomplete. Checkpoint and resume preserve the counts and
  each clause's completeness flag.
- **Order.** If an observation's stamp is below the previous one (for `Timed`)
  or at or below the ledger's watermark for its binding (for `Timestamped` and
  `Progressed`), then the session SHALL refuse it with FR-502's contradiction or
  FR-645's `timed-stamps-decrease` and SHALL keep its state unchanged; the
  caller can then continue with a correct observation. If the retained
  progress scope is `Closed`, then the session SHALL refuse every further
  observation with FR-502's contradiction on `Closure` and SHALL keep its
  state unchanged: a closed scope says the trace holds no further position.
- **Atomic steps.** A refused step, a cancelled step and an admission failure SHALL
  leave the session exactly as before the call.
- **Checkpoint.** The session SHALL resume from `checkpoint()` to a session
  whose later calls preserve every report already settled in the checkpoint.
  A clause settled on `monitor.retained_positions` retains its original
  incomplete report, cap, settlement step and trigger when `resume` supplies
  a different cap. Pending clauses continue with the supplied call bounds.
  With the same bounds, later steps report what the uninterrupted session
  would have reported.
  `resume` SHALL accept `filament.monitor-state/4` checkpoints for the same
  closed shape, identity, semantic validation and restoration lifecycle
  bounds as before, provided no clause settled on `monitor.retained_positions`.
  Pending, decided and evaluator-stop slots carry enough data in that version.
  A `/4` slot settled on
  `monitor.retained_positions` omits its original cap, so that checkpoint
  cannot restore the settled report.
  `resume` SHALL refuse, at stage `admit`, `invalid_runtime_input`/`invalid-value`
  with `reason` `monitor-state-mismatch` and no session, a checkpoint with
  that missing cap. It gives the same refusal when package identity, content
  digests, cover, temporal clock selections, clause selections, kind or
  binding differ from the given package and request, or when the document
  fails the closed shape or uses an unsupported format. Versions `/1` through
  `/3` are unsupported.
- `open` SHALL refuse a clause whose profile does not read `kind` with FR-645's
  `trace-kind-mismatch`, before any observation.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-643-AC-1 | For FR-330-AC-1's `Bounded`, AC-2's `Reaches` and AC-12's `always holds(c.value <= 1)` over snapshots `c.value` 0, 1, 2, 1, 0 fed one at a time in a `Finite` session, the report after step `k` equals `B(k)` for each clause still `Pending` and `B(s)` for a clause settled at step `s` (`Bounded` settles `violation` at step 2, `always holds(c.value <= 1)` at step 3, `Reaches` `success` at step 3, its good prefix), with `B(k)` of the same category and truth for each settled clause, and `finish()` returns the settled reports. | Test (TC-1666) |
| FR-643-AC-2 | A `Timestamped` session over FR-641-AC-1's three observations with progress asserted after each reports, after the last, FR-501-AC-4's outcome; the ledger it returns equals the one the batch run returns. | Test (TC-1666) |
| FR-643-AC-3 | Once `always holds(c.value <= 1)` settles `violation` at the step of `c.value` 2, the later steps report the same report for it; a clause passes from `Pending` to `Settled` only at the step that decides it, a `Pending` clause whose report changes is named as changed with status still `Pending`, and each step names exactly the clauses whose status or report changed. | Test (TC-1666) |
| FR-643-AC-4 | A checkpoint taken after step 2 and resumed gives, for steps 3 to 5, the reports of the uninterrupted session; resuming under another package, or with another clause list, refuses `monitor-state-mismatch`. | Test (TC-1667) |
| FR-643-AC-5 | A `Timestamped` observation stamped at or below the retained watermark refuses with `contradicted_dimension` `Watermark` and leaves the session unchanged, after which a correct observation is accepted; after a progress assertion with scope `closed` is retained, a further observation is refused with `contradicted_dimension` `Closure` and leaves the session unchanged. In a separate `Finite` session with `retained_positions` 2 over levels 0, 1, 0, the event-position clause `Recent` (`always[0,9] count where holds(r.level = 2) over past[0, 3] min_count 0 <= 1`), whose window holds three positions at the third observation, settles `incomplete` naming `monitor.retained_positions` at the third observation, with `Settlement` `{step: "3", trigger: "limit"}` and no `basis`, `horizon` or `position`, while the infinite-trace `Reaches` and `Never`, which retain no value (FR-820), stay `Pending`. | Test (TC-1667) |
| FR-643-AC-6 | In a `Finite` session over samples with levels 0, 1, 2, 1, the infinite-trace `Never` (`always holds(r.level < 2)`) settles `violation` at step 3; at step 4 its report equals `B(3)`, whose counterexample lists three samples, while `B(4)` has the same category `violation` and truth `false` and a counterexample of four samples. `Reaches` (`eventually holds(r.level = 2)`) is `Pending` at steps 1 and 2, settles `success` at step 3, reports `B(3)` at step 4, and `finish` returns `B(3)` for it. | Test (TC-2321) |
| FR-643-AC-7 | In a `Finite` session, the event-position clause `E` (`eventually[0,2] holds(r.level = 2)`) over levels 0, 1 stays `Pending` at steps 1 and 2 while `B(1)` and `B(2)` report `violation` (the closed reading), and settles at step 3 on level 2 with report exactly `B(3)` (`success`, basis `closed-scope`, no `finite_window` and no ledger) and `Settlement` `{step: "3", trigger: "decided", basis: "decisive-witness", horizon: "2", position: "2"}`; over levels 0, 1, 1 it settles at step 3, when the window `[0, 2]` is wholly observed, with report exactly `B(3)` (`violation`, basis `closed-scope`) and `Settlement` `{step: "3", trigger: "decided", basis: "decisive-counterexample", horizon: "2", position: "0"}`. A `finish` over levels 0, 1 settles it with `Settlement` `{step: "2", trigger: "finish"}` and report `B(2)`. | Test (TC-2321) |
| FR-643-AC-8 | `finish()` of a `Finite` session over FR-643-AC-1's snapshots equals FR-283's `monitor` over that trace; a `Progressed` session whose latest assertion has scope `open` and execution `closed` returns, for each unsettled clause, `B(n)` under scope `open` and execution `closed`; `MonitorSession::finish` takes no closure argument. | Test (TC-2322) |
| FR-643-AC-9 | A `Finite` session over 1,000 samples whose `level` cycles 0 to 8, with `retained_positions` 4, keeps the infinite-trace `Below` (`always holds(r.level < 9)`) and `Nine` (`eventually holds(r.level = 9)`) `Pending` to the end with no `incomplete`; `Recent` (at most one 2 in any four consecutive samples, which holds here) settles `success` at step 10, its state holding `min(k, 4)` values after step `k` until then; over levels 2, 0, 2 `Recent` settles `violation` at step 3. The checkpoint after the last sample holds no admitted value. | Test (TC-2322) |
| FR-643-AC-10 | In a `Timed` session of FR-642's `Ack` (`always (holds(r.req) implies eventually[0 ms, 200 ms] holds(r.ack))`): with `req` at 0 and `ack` at 250, `Ack` settles `violation` at position 0 at the `ack` step, the stamp 250 having passed the window `[0, 200]`; with `req` at 0 and no further observation it stays `Pending` until `assert_through(250)`, which settles `violation` at position 0 with `Settlement` `{step: "2", trigger: "decided", basis: "closed-scope", horizon: "250", position: "0", through: "250"}`; with `req` at 0, `ack` at 150 and `assert_through(300)` it stays `Pending`, and `finish` returns `pending` for it, the unbounded `always` reading positions the recording does not hold (FR-642-AC-2). The bounded `Bound` (`always[0 ms, 300 ms] (holds(r.req) implies eventually[0 ms, 200 ms] holds(r.ack))`) over `req` at 0, `ack` at 150 and `assert_through(500)` stays `Pending` until `finish`, which returns `success`. `assert_through(100)` after a stamp 150 refuses `timed-through-before-last-stamp`; `assert_through(250)` after `assert_through(300)` refuses `timed-stamps-decrease`; after `assert_through(300)`, an observation stamped 260, and one stamped 300, each refuse `timed-stamps-decrease`; each refusal leaves the session unchanged, and `assert_through` on a `Finite` session refuses `invalid-request` naming `through`. | Test (TC-2324) |
| FR-643-AC-11 | A `Finite` session with `retained_identities` 3 over levels 0, 0, 2, 0 reports `Never`'s violation at step 3 citing three positions. `Below` stays pending after the window slides and `Never` keeps its settled report. Windows of zero and four identities preserve the absolute positions of breaches decided after their activation. At a window boundary of 7, a breach at 5 decided at observation 10 retains sample identities 7 through 10 and carries `omitted_prefix: "2"`. | Test (TC-2324) |
| FR-643-AC-12 | In a `Finite` session over the `Recent` clause of AC-5 with levels 0, 1, 0 and `retained_positions` 2, each report has no per-step or cumulative evaluator usage member and every semantic verdict member equals its batch prefix `B(k)` until the third observation, where `Recent` settles `incomplete` with the `monitor.retained_positions` stop and no truth. A finite deadline expired before an advance returns `Cancelled{source: Deadline}` and leaves the session unchanged. | Test (TC-2628) |
| FR-643-AC-13 | Feed FR-194-AC-17's timestamped observations one at a time, marking the aggregate atom absent with `{position: 18, atom: A}` on observation 18, then assert its closed progress complete through 300000. Each pending report equals the corresponding batch prefix with the same `missing` entries; the final report is `indeterminate` with `MissingValuation { position: 18, atom: A }`, never `invalid-value` or a quantile over the other values. A checkpoint immediately after observation 18, resumed before observation 19 and the progress assertion, gives the same reports and ledger as the uninterrupted session. With no missing entries, the same observations give FR-194-AC-13's violation. | Test |
| FR-643-AC-14 | At next observation index 1, a missing entry whose position is 0 or 2, or whose atom is not a `holds` or aggregate node admitted by the selected clauses' batch run, refuses `invalid_runtime_input`/`invalid-value` naming `missing`. A nonempty missing slice on a `Finite`, `Progressed` or `Timed` session refuses likewise. Each refusal leaves checkpoint bytes and observation/count-call indices unchanged; the corrected observation is accepted at index 1. An empty slice is accepted wherever the same observation without absences is accepted. | Test |
| FR-643-AC-15 | A finite deadline armed for `open` or `resume` that expires during admission or restoration returns `Cancelled{source: Deadline}` and produces no session. A finite deadline expiring during `step`, `assert_progress`, `assert_through` or `finish` returns the same cancellation cause, leaves any live session unchanged, and creates no clause verdict; settled reports remain unchanged. Each call uses the FR-255 finite default unless its caller supplies a shorter deadline, and no call accepts an unbounded deadline. | Test |
| FR-643-AC-16 | For `eventually[0,20001]` guarded by a start record at position 0 that captures identity 1, an answer for identity 1 at position 1 leaves the whole event-position clause unsettled. A `native-monitor/1` progress record with watermark 1, completeness through 1, scope `closed` and execution `closed` settles `success` at step `3` with trigger `decided`, basis `closed-scope` and horizon `1`. With watermark 0 and the same completeness and closure, the progress record makes the same decision while the ledger retains watermark 0. The finish summary preserves that settlement with `settled: true`, `breaches: 0` and `breaches_complete: true`. An answer for identity 2 under identical progress gives `violation` with one complete breach. An assertion complete through 0 after the two observations refuses `invalid_runtime_input`/`invalid-value` naming `completeness`, preserves the prior admitted ledger and settles nothing. For a satisfied `eventually[0,5]` at position 0, completeness through 0 or 5 with both closures settles `success` at the first qualifying progress record with horizon `0`, including when an earlier progress record closed only scope. With scope open, execution open or incomplete input, the whole clause finishes `pending` even if the watermark reaches 5. | Test |
| FR-643-AC-17 | A checkpoint of a clause that calls two helper functions resumes over the same source; after a helper's body changes, the two bodies are swapped, or the clause formula changes, each under unchanged names, resume refuses `monitor-state-mismatch`. A `filament.monitor-state/1` and a `filament.monitor-state/2` document refuse the same way. | Test |
| FR-643-AC-18 | In a `Timed` session, `always (holds(r.req) implies eventually[0 ms, 200 ms] holds(r.ack))` `on origin` over `req` at 0 and 300 and neither at 100, 250, 600 and 700 settles `violation` at stamp 250 with `position` 0 and `horizon` 250, and the step at stamp 600 names the clause as changed with one status, `position` 3 and `horizon` 600; `always holds(s.open_calls <= 5)` reports each violating position; `on each` with the same implication reports each activation that misses its deadline; two requests at 0 and 100 with the next record at 500 give two statuses in one step, positions 0 and 1 in that order. A breach at a position after one whose value is still unknown is reported at the call that finds it, and the earlier one when it is decided. `always[0 ms, 300 ms] holds(r.req = false)` reports the breaches at 100 and 200 and none after 300. An `on each` clause reading an undefined value at one position with several activations open reports one breach there and goes on to report the next violation. After each later breach the settled report, its settlement and the outcome of `finish` are those of the first. | Test |
| FR-643-AC-19 | A session resumed from a checkpoint taken after a later breach, with an activation open, writes the same checkpoint bytes and reports the same later breaches as the uninterrupted one; a step refused, and a step cancelled, after a breach leaves the checkpoint unchanged and the next breach is still reported once. With `retained_identities` 4, a timed clause settled `violation` at the third observation reports a later breach at the sixth observation and retains the first `violation` at `finish`. | Test |
| FR-643-AC-20 | For a fixed-sample `Progressed` origin clause `eventually[0,3] holds(level = 9)`, observe level 0, assert open incomplete progress at 0, then observe level 9 at position 1. It settles success at that observation with horizon 1 and keeps the asserted watermark 0. Checkpoint/resume and `finish` preserve the settlement. An explicit batch request with watermark 0 still refuses the two-position trace under FR-504-AC-7. | Test |
| FR-643-AC-21 | A finite clause reports each newly definite activation breach and each position whose undefined value is read. Multiple activations reading an undefined value at the same position produce one status for that undefined value. A finite closed reading reports the activations decided by `finish` in ascending position order, with trigger `finish`. A cancelled finish reports the prior admitted prefix and publishes no finish breaches. The first settled report and settlement remain unchanged. | Test |
| FR-643-AC-22 | In progressed event-position and fixed-sample readings and a timestamped finite-window reading, definite breaches at positions 2, 5 and 6 are reported once each. A refused progress assertion and a cancelled call preserve the checkpoint. Resuming after the first breach preserves the later events, checkpoint and first report. | Test |
| FR-643-AC-23 | Resume after 49 observations, two breaches and one reported input refusal. After 51 more observations and one more breach, the cumulative counts are 100 observations, three breaches for the clause, and one gap, as in the uninterrupted session. | Test |
| FR-643-AC-24 | Compare isolated release runs at 400,000 and 4,000,000 observations with the default identity window. A finite infinite-trace `always`, timed `always (req implies eventually[0 ms, 200 ms] ack)` and its `on each` counterpart, progressed event-position, and timestamped finite-window each report their planted breach positions and no incomplete. For each trace kind, peak memory at 4,000,000 observations is at most 1.2 times the peak at 400,000, and mean time per observation over the last 100,000 is at most 1.5 times that for observations 100,000 through 199,999. Include the progress assertion in each timed measurement where the trace kind carries progress. | Test |
| FR-643-AC-25 | A finite and a progressed session over the observed-position root report breaches at 1, 2, and 3 for true, false, false, refused input, false. Progress and end of input add no breaches. Resuming after the first breach preserves the later positions, first report, and checkpoint bytes. The all-true finite session ends successfully on a nonempty trace. | Test |
| FR-643-AC-26 | Feed the same ordered event, log-record and metric-sample fixtures through a direct source adapter and an aggregator adapter. Each adapter produces the same admitted `MonitorObservation` sequence and the same reports and checkpoint bytes. An empty poll and a period of silence add no observation or progress; only an explicit watermark or completeness assertion advances progress. An input that cannot be mapped to the selected subject is refused without changing checkpoint bytes or the next accepted position. | Test |
| FR-643-AC-27 | With `retained_identities` 4, a checkpoint taken after the identity base advances resumes with the same absolute positions, later breach events, reports and `omitted_prefix` counts as the uninterrupted session. Once the window is full, growing discarded identity history does not increase checkpoint size; retained semantic summaries remain bounded separately by `monitor.retained_positions`. A re-delivery below the retained progress ledger window is refused as a contradiction and leaves the checkpoint unchanged. | Test |
| FR-643-AC-28 | Resume a `/5` checkpoint under a higher `monitor.retained_positions` cap after one clause settles `incomplete` on that limit while another remains pending. The terminal clause keeps its original limit kind, setting, cap, deciding step, trigger and breach completeness through later steps and finish. The pending clause uses the higher cap. Reject a `/5` retained-position terminal payload with an incorrect setting, missing cap or malformed cap. A valid `/4` checkpoint recovers pending, decided and evaluator-stop reports. A `/4` checkpoint containing a retained-position terminal clause refuses `monitor-state-mismatch` before a session or report is produced. | Test |
| FR-643-AC-29 | Every `step`, `assert_progress` and `assert_through` either commits all selected clause updates or leaves the session byte-for-byte at its prior checkpoint. A later clause refusal, cancellation, or failure to reserve transaction storage after an earlier clause has appended observations, sorted timestamped positions, or removed progress-covered positions restores the exact progress base, fixed prefix, retained rows, report, settlement, usage, ledger and counted-call state. A failed reservation occurs before its edit and returns the original allocation failure. The next accepted call and its events equal an uninterrupted session, including tied stamps and a late arrival. A committed call reports the same events, first witness and settlement as the batch monitor. Undo storage is limited to append marks and affected edit spans; it does not copy every slot's pending rows for each call. | Test |

## Dependencies

- [FR-283](FR-283-monitor-a-supplied-trace-offline.md): the batch monitor the
  session equals.
- [FR-820](FR-820-advance-a-temporal-clause-one-position-at-a-time-from-carried-state.md):
  the carried clause state each step advances.
- [FR-330](FR-330-run-a-temporal-clause-through-the-spine.md),
  [FR-502](FR-502-reject-a-regressing-watermark-and-a-conflicting-completeness-revision-on-the-spine.md),
  [FR-641](FR-641-carry-every-temporal-trace-kind-and-the-progress-ledger-on-the-run-request.md),
  [FR-642](FR-642-run-a-timed-clause-over-a-recorded-timed-trace.md).
- FSpec FR-114 (batch and incremental agree), FR-094 (restart needs restored
  state).

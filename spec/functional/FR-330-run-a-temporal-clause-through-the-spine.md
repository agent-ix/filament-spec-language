---
id: FR-330
title: "Run a selected temporal clause over a supplied trace through the spine"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-033
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-014
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-106
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-109
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-327
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-328
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-329
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-641
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-642
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-645
    type: references
  - target: ix://agent-ix/filament-specification/FR-301
    type: depends_on
---
# FR-330: Run a selected temporal clause over a supplied trace through the spine

## Description

`fsl_replay::spine::run_clause` (FR-109) SHALL accept a `Temporal` selection
that names one temporal clause, a supplied trace and the clause's `over`
binding. It compiles the unit through the spine, admits each observation of
the trace (FR-106), evaluates the clause at S6a through the TemporalTrace
evaluator (FR-327, FR-328, FR-329), and returns one `ClauseRunReport`. With
it, every admitted clause kind executes through the spine, as the reference
runtime's exit asks (ADR-011 §5).

## Use case

An operator has recorded observations of a running system and an FSL unit
with temporal clauses. They run one clause by name over the recording, as
they already run a state clause, and get one report: held on this trace,
violated at a named position, pending, unsupported, or incomplete.

## Inputs

FR-109's `ClauseRunRequest`, with the selection
`Temporal { name, trace, over }`:

- `name`: a temporal clause's declared name;
- `trace`: `TraceInput::Finite(Vec<DocumentRef>)`,
  `TraceInput::Lasso{prefix: Vec<DocumentRef>, loop: Vec<DocumentRef>}`, or
  `TraceInput::Model{initial: DocumentRef, universes, prefix:
  Vec<ModelStep>, loop: Vec<ModelStep>}`, `TraceInput::Progressed{trace: Vec<DocumentRef>, progress, lower_boundary, binding}` (FR-504), the finite
  trace of an event-position or fixed-sample clause with its progress assertion
  (watermark, completeness, scope closure and surrounding-execution closure), its
  lower boundary beside the assertion and its `TraceBinding`,
  or `TraceInput::Timestamped{
  observations: Vec<{document: DocumentRef, stamp, order_key}>, watermark,
  completeness, scope, execution, lower_boundary, cover}` (FR-501), the trace of a clause under the
  timestamped-event finite-window profile, with an optional `ledger`
  (`ProgressLedger`, FR-502) on the selection; each `DocumentRef` names a
  snapshot in the request's snapshot provision by identity (FR-106);
- `execution`: the surrounding-execution closure (`Closed` or `Open`) of a
  `Timestamped` trace, the closure FR-501 lists beside `scope`, which is the
  decision-scope closure;
- `cover`: `Exact` (the default) or `Counter { uncertainty }`, how a `Timestamped`
  trace's stamps cover time (FR-501). The checked clause's clock configuration
  `TimestampedEvent` names only the timestamp unit, so the cover has no source
  in the package and the request supplies it, beside the stamps it describes;
- `binding`: a `TraceBinding` (FR-522), a required member of `Timestamped` and
  `Progressed`, which the entry compares with the clause's profile and clock rows
  before it evaluates; a `Timestamped` or `Progressed` request without it is
  refused at stage `admit`, `invalid_runtime_input`/`invalid-value`;
- `over`: `{"reference": {"population": ..., "key": ...}}`, resolved in the
  observation at position 0, when the clause has an `over` parameter.

### Trace-subject route

The sibling `run_trace_subject_clause` entry SHALL accept the unit source,
the selected temporal clause name, a declared record trace subject and a
non-empty finite sequence of that subject's record samples in trace-position
order. Each sample SHALL conform to the declared record type and supplies the
value of the clause's subject parameter at that position. This route takes no
model population, object reference, or `over` object. It is separate from
`run_clause`: the existing `ClauseRunRequest`, its `Temporal` selection, and
its model-population admission rules remain unchanged for snapshot
positions.

The route SHALL accept the event-position false-extension profile and a
closed finite trace. A sample's zero-based index is its temporal position.
The route SHALL refuse an empty sequence, a sample that does not conform to
the declared record type, or a clause whose declared subject does not match
the supplied subject, before evaluating the formula. A missing clause SHALL
be reported at stage `select`. It SHALL reject a temporal clause with no
trace subject and SHALL not turn a model object into a trace subject.
This route takes a closed finite sequence only. A trace-subject clause over a
lasso, progressed, timestamped or timed trace is run through `run_clause` with
FR-641 record-sample positions, which bind the subject parameter per position
as this route does.

## Outputs

FR-109's `ClauseRunReport`: the disposition, the compiled `package_id` and
the usage; for a `Progressed` or `Timestamped` trace it also returns the
updated `ledger` (FR-502) and FR-501's result report (basis, decision
support, premises and result identity) as `ClauseRunReport::finite_window`,
whose `basis` is FR-504's or FR-501's and may differ from the report's
top-level FR-266 `basis`; a request refused by FR-502 returns the ledger it supplied,
unchanged. Its `category` adds `pending` (a pending result, with the pending clause ids in its body)
and `unsupported` (a missing fairness premise). Its `disposition` for a
`violation` (`Completed(false)` or an `Undefined` that is a violation)
carries the failing `TemporalPosition` and the refutation's
`TemporalCounterexample`.
For snapshot and record-sample traces this is
FSpec FR-364's observed arm, which the entry
builds from what it ran: one `{document}` step per represented snapshot
position from the identities of the trace's `DocumentRef`s, and one
`{"sample": I}` step per represented record-sample position (FR-641), `I`
the position's zero-based index in the request trace's position list as a
`U64String` (prefix positions first, then loop positions), as FSpec FR-364's
observed arm defines it (the `Finite`
trace as `prefix` with an empty `loop`, or the `Lasso`'s `prefix` and
`loop`; for an `Undefined` result, the positions 0 to the failing position
as `prefix` and an empty `loop`), the checked clause's fairness set, the
interval of its first interval-carrying operator in pre-order (`null` when
it has none, and for an `Undefined` result), the trace position, and for
an `Undefined` result the undefined-evaluation envelope whose `where`
carries the position, that position's document identity (its `sample` index for a record-sample position) and the undefined
atom's locus. A refused condition's disposition carries its position. The
FR-267 writer writes these as the report holds them and derives none.

For `TraceInput::Model`, a `Completed(false)` violation SHALL instead carry
FSpec FR-364's existing model arm. The entry SHALL retain the behaviour it
actually re-executed and validated under FR-329: the transition identity and
canonical post-state key of each taken step, the prefix/loop boundary, the
checked clause's fairness set and the actual typed reference bound to `over`.
Its non-null `initial_state` SHALL select the admitted initial state in the
request's ordered initial-state list; for this input's single `initial`
snapshot that index is `0`. Its `trace_position` SHALL equal the report's
failing activation position, including when that position is not zero, and
SHALL NOT be replaced by the decisive atom's position or a serializer's
default position. A terminal-stutter loop SHALL carry the canonical key of
the actual replayed terminal state, including when the initial state is
terminal and the prefix is empty. A supplied terminal-stutter key that the
input decoder did not validate SHALL NOT supply that key. The entry SHALL
create no observed document or document identity for a reconstructed model
state. The native `interval` member retains FR-267's existing contract.

A model trace's `Undefined` result retains its cause, position and exit 10
and SHALL carry a counterexample. It SHALL use the model arm, the actual
transitions reaching the failing position as its finite prefix, an empty loop,
a `null` interval and the envelope `where` containing that position's actual
`state_key` and undefined locus, with the recorded cause. It SHALL NOT require
or invent an observed identity.
The observed-arm construction and FR-331 replay route remain unchanged.

The report also carries `decisive` (`ClauseRunReport::decisive`), present only
for a temporal violation, a `Completed(false)` for which a decisive atom exists
("The decisive atom" below) and FR-107's clause evaluator decides it, and
absent for every other report. It holds
`{ position, quantifier, element, index, value_path }`: the `TemporalPosition`
of the decisive atom, the deciding collection quantifier's occurrence key
(absent when none decides), the deciding element, its index (absent when none
decides) and the FR-207 value path, all read by evaluating the atom over the
observation at `decisive.position`. When no collection quantifier decides it,
`quantifier` and `index` are absent, `element` is `false` and `value_path` is
the empty path at the observation's root. `decisive` is not a member of the
`TemporalCounterexample`, whose shape stays FSpec FR-364's, and FR-267 does
not write it. The report's violation position stays the failing activation's
position (FR-327); `decisive.position` may be later or earlier than it.

## Behavior

- The entry SHALL take a `Timestamped` trace's cover from the trace input.
- The entry SHALL treat a `Timestamped` input that omits the cover as `Exact`.
- The entry SHALL accept every `TraceInput` variant from a library caller and
  from FR-312's request reader alike: FR-641 gives each variant, record samples
  and the progress ledger a request-file form, so a request file reaches every
  evaluator this entry reaches.
- The entry SHALL evaluate a clause under the timed profile once over
  `TraceInput::Timed` (FR-642), with record-sample or snapshot positions.
- Every refusal of a trace's shape or profile fit SHALL carry FR-645's
  `reason`, `profile`, message and clause locus.
- The entry SHALL compile and report
  compile results exactly as FR-109 states.
- The entry SHALL resolve the name in the compiled package's temporal
  clauses. When it resolves to none, the entry SHALL report stage `select`,
  `missing_declaration`/`missing-name`.
- The entry SHALL admit every observation of the trace by FR-106 before
  evaluation, in position order, and report the first admission failure at
  stage `admit`. For `TraceInput::Model`, it SHALL admit the initial state
  and reconstruct the positions as FR-329 states for `Lasso::Model`.
- When `over` resolves to no object of the observation at position 0, the
  entry SHALL report stage `admit`, `invalid_runtime_input`/
  `wrong-role-mapping`.
- The entry SHALL evaluate exactly once: FR-327 for a bounded-profile
  clause over `Finite`; FR-328 for an infinite-trace clause over `Finite`;
  FR-329 for an infinite-trace clause over `Lasso` or `Model`. A
  bounded-profile clause over `Lasso` or `Model` SHALL report stage
  `admit`, `invalid_runtime_input`/`invalid-value`: a bounded profile reads
  a closed finite trace here; the zero-counted protocol lasso FR-329
  reads under a bounded profile is not an input of this entry.
- The entry SHALL evaluate a clause under the finite-window profile once
  through FR-501 over `TraceInput::Timestamped`.
- The entry SHALL evaluate an event-position or fixed-sample clause over
  `TraceInput::Progressed` once through FR-504, and SHALL refuse `Progressed`
  for any other profile or trace shape at stage `admit`,
  `invalid_runtime_input`/`invalid-value`.
- The entry SHALL report a `Finite`, `Lasso` or `Model` trace for that profile, and a
  `Timestamped` trace for any other profile, at stage `admit`,
  `invalid_runtime_input`/`invalid-value`. FR-501's `Pending` reports
  `pending` (the exit of FR-285's row for a supplied-trace clause pending when the trace ends) and its `Indeterminate` reports `indeterminate` (exit 11)
  with its reason as the cause, no `truth` and no counterexample. Both labels
  and exits are the shared catalog's `Category` values, with no local mapping
  (FR-285). A progress
  contradiction (FR-502) reports stage `evaluate`, category `refusal`, with its
  record.
- A refused `holds` condition (FR-327 "Refused condition") SHALL report
  stage `evaluate` with FR-100's `refused` outcome for its evaluation (the
  record's code, cause, fields and the atom's locus), its position, and
  the category and exit of the record's code; its kernel
  `Refusal::CheckedInvariant` reports `internal-failure`, as FR-100 maps
  it. It is not reported as an internal fault or as `undefined`.
- A refusal of FR-329 (malformed or unfair lasso) SHALL report stage
  `evaluate`, category `refusal`, with its record.
- The entry SHALL map `Completed(true)` to `success` (exit 0);
  `Completed(false)` to `violation` with the failing position; `Undefined`
  to `violation` with its position and its `UndefinedEvaluation` cause, as
  FR-109 reports a state clause that evaluates undefined;
  `InsufficientData` to `undefined` (exit 10, FR-285) with its position,
  `count` and `min_count`, no `truth` and no counterexample, as the trace
  lacks the data to decide the claim (FSpec FR-414);
  `Pending` to `pending` (exit 0, completed without violation) with the status and the pending clause ids in the report;
  `MissingFairnessPremise` to `unsupported` (exit 21) with cause
  `unsupported_projection`/`missing-fairness-premise`; and `Incomplete` to
  `incomplete` (exit 22), by FSpec FR-301's exit contract. Every
  `violation`, an undefined evaluation included, exits with the violation
  exit, 10.

### Trace-subject route behavior

- `run_trace_subject_clause` SHALL compile the unit with FR-109's compile
  rules, select the named temporal clause, check the supplied subject type
  against the clause declaration, and evaluate the closed finite sequence
  exactly once through the FR-327 TemporalTrace evaluator. It SHALL evaluate
  each aggregate atom from the supplied record sample at each represented
  position, using FR-194's window semantics and limits. It SHALL use the same
  `ClauseRunReport` disposition and usage contract as `run_clause`.
- A missing clause SHALL report stage `select` and
  `missing_declaration`/`missing-name`. An empty sequence, a subject-type
  mismatch or an unsupported profile/trace shape SHALL report stage `admit`
  and `invalid_runtime_input`/`invalid-value`; a sample with a value that
  does not conform to the declared record type SHALL report stage `admit`,
  category `refusal`, and `invalid_runtime_input`/`invalid-value`. No formula
  evaluation occurs after any such refusal.
- The route SHALL map `InsufficientData{where, atom, count, min_count}` to
  category `undefined` and exit 10, preserving all four fields in the report;
  it SHALL write no `truth` and no counterexample. For a `Completed(false)`
  result decided by a window aggregate, the report SHALL include FR-330's
  `decisive` record naming that aggregate atom's occurrence and sample
  position. These outcomes SHALL be reachable from source by this route.
- The trace-subject evaluation SHALL also be reachable from a
  `CheckedPackage` without compiling the unit again, with a caller-supplied
  `max_window_values` and the unit's sources: FR-283's `monitor` runs a
  `Samples` trace through it, with the same outcomes, refusals and
  `decisive` as this route.

### The decisive atom

- At a visited position `i`, the **eligible positions** of an operator with
  interval `[a,b]` are, for a future operator, the positions `j` with
  `i + a <= j <= i + b`, and for a past operator the positions `j` with
  `i - b <= j <= i - a`, restricted to the positions the profile reads
  (FR-327); an unbounded operator reads every position from `i + a`. Positions
  below `i + a` are not eligible, so a left operand of `until` is required only
  from the lower bound (FR-327-AC-9).
- The decisive atom of a `Completed(false)` SHALL be the `holds` atom reached by
  this descent, which starts at the failing activation's clause formula `φ`
  evaluated at the activation's position and always visits a subformula that
  evaluates false at the position it is visited at:
  - `holds(P)`: the atom, at that position.
  - `not φ'`: none; the clause then has no decisive atom.
  - `φ1 and φ2`: the descent continues into the first operand that is false.
  - `φ1 or φ2`: into `φ1`, both operands being false.
  - `φ1 implies φ2`: into `φ2`, the antecedent being true.
  - `always[a,b] φ'`: into `φ'` at the least eligible position where it is
    false. An unbounded `always` over a finite prefix or a lasso reads every
    position of the trace.
  - `eventually[a,b] φ'`: into `φ'` at the least eligible position, every
    eligible position being false.
  - `φ1 release φ2`: into `φ2` at the least eligible position where it is false.
  - `φ1 until φ2`: into `φ1` at the least eligible position `m` where `φ1` and
    `φ2` are both false when one exists, and otherwise into `φ2` at the least
    eligible position.
  - a past operator (`once`, `historically`, `since`, `triggered`): the mirror
    of its future counterpart over its eligible positions, taking the nearest
    eligible position first. The decisive position may therefore be earlier than
    the activation's.
  - a window aggregate atom (FR-194): the atom, at the position it is read
    (over a trace subject, through the trace-subject spine route above).
- If the descent reaches a position before the first position of the trace, or,
  under a false-extension profile, a position after the last position (where
  every atom reads false and no observation exists), the clause SHALL have no
  decisive atom and the report SHALL carry no `decisive`.
- Over a `Lasso`, `decisive.position` is the position in the prefix-then-loop
  order of FR-329, the least such position being taken. Over a `Model` trace,
  positions are the states FR-329 reconstructs from the initial state and the
  steps, `decisive.position` is the position of the reconstructed state, and the
  atom is evaluated over that state as it is for a `Lasso`. Over `Progressed`,
  positions index the supplied `trace`, and a descent that reaches history before
  the supplied trace has no decisive atom. A `Timestamped` run carries no
  `decisive`: FR-501's decision support is its record.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-330-AC-1 | From source, the `Counter` unit's clause `Bounded` (`eventually[0,1] holds(c.value = 2)`, event-position false-extension) over `Finite` snapshots with `c.value` 0, 1, 2 reports stage `evaluate`, `violation`, position 0, exit 10. | Test (TC-840) |
| FR-330-AC-2 | The unit's infinite-trace clause `Reaches` (`eventually holds(c.value = 2)`) over the same `Finite` trace reports `success` with `truth` `true`, exit 0, because the prefix 0, 1, 2 is a good prefix (FR-328); over `Lasso` with an empty prefix and loop 0, 1 it reports `violation` at position 0; over `Lasso` with loop 0, 1, 2 it reports `success`, exit 0. | Test (TC-840) |
| FR-330-AC-3 | A selection naming `Absent` reports stage `select`, `missing_declaration`/`missing-name`; `Bounded` over a `Lasso` reports stage `admit`, `invalid_runtime_input`/`invalid-value`; an `over` naming key `ghost` reports stage `admit`, `invalid_runtime_input`/`wrong-role-mapping`; a `Lasso` with an empty loop reports stage `evaluate`, `refusal`, `invalid_runtime_input`/`invalid-value`. | Test (TC-840) |
| FR-330-AC-4 | `Reaches` over the `Lasso` with loop 0, 1, 2 and `temporal_evidence.evaluation_steps` set to zero returns an incomplete outcome carrying the common `StopRecord` with cause `search-limit`, setting `temporal_evidence.evaluation_steps`, bound 0 and needed count 1 before its first temporal-node visit, exit 22; running any request of AC-1 to AC-3 twice gives equal reports. | Test (TC-840) |
| FR-330-AC-5 | The model counterpart of FR-327-AC-5's first clause, its undefined atom reached through a function, `always[0,2] holds(temporal_mod_undefined(c.value))` in the `Counter` unit with `function temporal_mod_undefined using v(n: Integer): Boolean pure { 3 mod (2 - n) >= 0 }`, compiles from source with that function's body checked under `Kernel` (FR-952) and the clause under `Linked`; over the `Finite` snapshots with `c.value` 0, 1, 2 it reports `violation`, exit 10, position 2 and cause `UndefinedEvaluation` with `division-by-zero`. The `mod` is in the function because S3 refuses a possibly-zero `mod` written in a declared clause (FR-337-AC-7). | Test (TC-847) |
| FR-330-AC-6 | From source, a clause `Fair` (`always eventually holds(c.value = 2)` under `fair weak inc`) over `Lasso` with an empty prefix and loop 0, 1, 2 reports stage `evaluate`, `unsupported`, exit 21, cause `unsupported_projection`/`missing-fairness-premise` naming `fair weak whole inc`. | Test (TC-848) |
| FR-330-AC-7 | The `Counter` unit with `function InUnit using v(x: Int[0, 1]): Boolean pure { x >= 0 }`, `function InUnitAny using v(x: Int[0, 3]): Boolean pure { InUnit(x) }` and the clause `always[0,1] holds(InUnitAny(c.value))` under event-position false-extension is compiled from source with `check_mode` `kernel` (FR-952), and the checked package's clause is run over `Finite` snapshots. Its `holds` condition completes for `c.value` 0 and, for `c.value` 2, refuses in `InUnitAny`'s body the `Coerce` of 2 into `Int[0, 1]` with kernel `integer_out_of_domain`/`outside-domain` and `expected` naming `Int[0, 1]` (FR-096-AC-8, TC-428). Over `c.value` 0, 0 the run reports success, exit 0, `truth` true. Over `c.value` 0, 2 it reports stage `evaluate`, `refusal`, exit 20, position 1, and an `outcome` `refused` with that code, cause, `expected` field and the locus of the argument `x` in `InUnit(x)`; it reports no `truth`, no `internal_fault` and no `UndefinedEvaluation`. The unit without `InUnitAny` whose clause is written `holds(InUnit(c.value))`, run from source and so checked under `Linked`, is refused at stage `compile` with `undefined_expression`/`unproved-range` (FR-104) located at the argument `c.value` of that call, exit 20: a declared clause's own unproved range coercion is refused and never reaches a position. | Test (TC-1160) |
| FR-330-AC-8 | From source, FR-327-AC-7's `always[0,2] A` `on origin` written over the model `Counters::Counter` (`c: Counters::Counter`) is refused at stage `compile`, category `unsupported`, `unsupported_construct`/`expression-form`, exit 21, with one refusal at the `count` term: FR-194 admits a window aggregate only over a trace subject, so no snapshot is admitted and no report holds a position, `count` or `min_count`. The same clause over the non-model subject is run by `run_trace_subject_clause` and returns its `InsufficientData` outcome as specified by AC-17. | Test (TC-847) |
| FR-330-AC-9 | From source, a clause under the finite-window profile run over `TraceInput::Timestamped` reports the outcomes of FR-501-AC-11 and never `unsupported_profile` or `ProfileNotEvaluated`; the same clause over `Finite` reports stage `admit`, `invalid_runtime_input`/`invalid-value`, and `Bounded` (event-position) over `Timestamped` reports the same. A `ledger` holding binding B at watermark 100 and a second request under B with watermark 60 reports stage `evaluate`, category `refusal`, `contradicted_dimension` `Watermark`. | Test (TC-1295, TC-1296) |
| FR-330-AC-10 | From source, an event-position clause and a fixed-sample clause run over `TraceInput::Progressed` report the outcomes of FR-504-AC-1 and AC-2, and return the updated `ledger`; a `Progressed` request for an infinite-trace clause, or over a `Lasso`, reports stage `admit`, `invalid_runtime_input`/`invalid-value`. | Test (TC-1299) |
| FR-330-AC-11 | From source, a `Timestamped` request whose `binding` asserts another clock name reports stage `admit`, `invalid_runtime_input`/`invalid-value` with `mismatched_dimension` `Clock`, a `Progressed` request whose `binding` asserts another profile reports `Profile`, and a `Timestamped` request with no `binding` reports stage `admit`, `invalid_runtime_input`/`invalid-value`. | Test (TC-1317) |
| FR-330-AC-12 | `Bounded`'s violation of AC-1 over `Finite` snapshots `c.value` 0, 1, 2 reports a `decisive` with `position` 0, no `quantifier` and no `index`, `element` `false` and the empty `value_path`; a clause `always holds(c.value <= 1)` `on origin` under the infinite-trace profile over the same snapshots reports the violation at position 0 and a `decisive` with `position` 2; a clause `always holds(forall i in self.items : i > 0)` `on origin` over snapshots whose positions 0 and 1 hold `items` 1, 2, 3 and whose position 2 holds `items` 3, 0, 5 reports the violation at position 0 and a `decisive` with `position` 2, the `forall` occurrence key as `quantifier`, `element` 0, `index` 1 and the FR-207 `value_path` to `items`; a pending, a successful and an `Undefined` report carry no `decisive`. | Test (TC-840) |
| FR-330-AC-13 | Over the `Counter` prefix `c.value` 0, 1, 2 under the infinite-trace profile, FR-328-AC-2's `always (holds(c.value = 1) implies eventually[0,1] holds(c.value = 3))` is violated at position 0 with a `decisive` of `position` 1 (the antecedent is true at position 1 and the consequent atom `c.value = 3` is false at positions 1 and 2, the least being 1); `holds(c.value <= 1) until holds(c.value = 9)` is violated at position 0 with a `decisive` of `position` 2 (`φ1` first fails there); FR-328-AC-3's `always (holds(c.value = 0) implies once[1,1] holds(c.value = 9))` is violated at position 0 and carries no `decisive` (the descent reaches the position before the trace); `always not holds(c.value = 2)` is violated at position 0 and carries no `decisive`. | Test (TC-840) |
| FR-330-AC-14 | Over `Lasso` with prefix `c.value` 0 and loop 1, 2, `always holds(c.value <= 1)` is violated at position 0 with a `decisive` of `position` 2. Over `Progressed` carrying `c.value` 0, 1, 2 under event-position false-extension, `always[0,2] holds(c.value <= 1)` `on origin` reports a violation at position 0 and a `decisive` of `position` 2; over `Timestamped` FR-501-AC-1's trace, `always[0,5] holds(p)` reports a violation at position 0 and no `decisive`. | Test (TC-840) |
| FR-330-AC-15 | Over the closed `Counter` trace `c.value` 0, 1, 2 under event-position false-extension, `always[0,3] holds(c.value <= 2)` `on origin` is violated at position 0 and carries no `decisive`, because it is false only at position 3, past the last position; `holds(c.value = 1) until[1,2] holds(c.value = 3)` `on origin` is violated at position 0 with a `decisive` of `position` 2 (the left operand is not required at the anchor, and is false at position 2 where the right operand is also false). | Test (TC-840) |
| FR-330-AC-16 | Over `Model` whose initial state and steps reconstruct `c.value` 0, then the loop states 1, 2, `always holds(c.value <= 1)` is violated at position 0 with a `decisive` of `position` 2, the atom evaluated over the reconstructed state of position 2. | Test (TC-840) |
| FR-330-AC-17 | From source, `run_trace_subject_clause` on FR-327-AC-7's non-model subject `c: Counter` and its `level` samples 0, 1, 2 runs `always[0,2] A` `on origin` and reports category `undefined`, exit 10, `InsufficientData{where: 2, atom: A, count: 0, min_count: 1}`, with no `truth` or counterexample; running `always[0,0] B` `on origin`, where `B` is `count where holds(c.level > 9) over past[0,0] min_count 0 >= 1`, reports `violation` at position 0 with a `decisive` naming `B`'s aggregate occurrence at position 0. An empty sample sequence, a sample whose record does not conform to `Counter`, a clause declared over another record type, and a model-subject clause without aggregate terms each refuse before formula evaluation; the existing `run_clause` request and model-population behavior are unchanged. | Test |
| FR-330-AC-18 | Through `command::run`, the infinite-trace clause `always holds(r.level < 2)` over a `lasso` of record samples with prefix levels 0, 0 and loop level 2 reports `violated` with a counterexample whose `prefix` is `[{"sample": "0"}, {"sample": "1"}]` and whose `loop` is `[{"sample": "2"}]`: the two equal samples have distinct steps, no step carries a `document` member or the sample's value, no ledger in the report spells a sample's text or value (a covered entry may carry the sample's FR-993 integrity fingerprint, which is not an identity), and the counterexample replays through FSpec FR-364 against the same request. A violated finite sample trace of an event-position clause carries a counterexample of the same form. | Test (TC-2295) |
| FR-330-AC-19 | AC-16's `Model` violation through source and checked-package execution carries equal model-arm counterexamples: non-null initial index `0`, the actual typed `over` reference, checked fairness and the validated transition/post-state sequence with its original loop boundary; `trace_position` equals the report position and `decisive.position` remains 2. A clause whose first failing activation is later than 0 keeps that later `trace_position`. A terminal initial state with no prefix steps carries one terminal-stutter loop step keyed by that actual initial state. Snapshot and record-sample counterexamples remain observed-arm. | Test (TC-840) |
| FR-330-AC-20 | With the same checked package, admitted initial snapshot, universes and request bytes available after source files are deleted, AC-19's source and checked-package model witnesses reproduce through FR-128's model replay contract with equal evaluated values and positions. Over FR-128-AC-1's branching subject, the recorded post-state key selects the actual taken successor. A different valid state key that is not a successor of the recorded transition, a disabled transition, an object binding outside the admitted subject, an unfair loop and a loop that does not close each refuse replay; structural native read alone does not authenticate those semantic facts. | Test (TC-523) |
| FR-330-AC-21 | A `Model` run through source whose verdict is a kernel or family `Undefined` keeps its cause, position and exit 10 and carries a model-arm counterexample: initial index `0`, the actual typed `over` reference, the checked fairness set, as `prefix` the transitions and post-state keys reaching the failing position (empty at position 0), an empty `loop`, a `null` interval, `trace_position` equal to the position and the undefined-evaluation envelope whose `where` holds that position, the actual `state_key` there and the undefined expression's locus, with the recorded cause. Checked-package execution carries the same. The FR-267 document it writes reads back strictly; with `counterexample` removed or `null` the strict reader refuses it naming the member. | Test (TC-1160) |

## Dependencies

- ADR-011 §5 (the spine replacement for native clause execution); ADR-014
  §5 A-4.
- [FR-109](FR-109-run-a-state-clause-through-the-spine.md) (the run entry,
  its compile and report rules), [FR-106](FR-106-admit-snapshots-and-invocations.md),
  [FR-327](FR-327-evaluate-a-temporal-clause-over-a-finite-trace.md),
  [FR-328](FR-328-evaluate-an-infinite-trace-clause-over-a-finite-prefix.md),
  [FR-329](FR-329-evaluate-an-infinite-trace-clause-exactly-over-a-lasso.md).
- FSpec FR-301 (exit codes), FR-362 (the missing fairness premise).

## References

- Linear QSL-384 (spec ticket; the temporal share of the reference-runtime
  exit); QSL-43 (implementation).

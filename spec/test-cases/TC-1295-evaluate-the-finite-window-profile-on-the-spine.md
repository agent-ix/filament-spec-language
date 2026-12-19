---
id: TC-1295
title: "Evaluate a temporal clause under the finite-window profile on the spine"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-283
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-501
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-330
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-1039
    type: verifies
---
# TC-1295: Evaluate a temporal clause under the finite-window profile on the spine

## Description

Verify FR-501-AC-1 to AC-26, FR-501-AC-31, FR-501-AC-32,
FR-283-AC-18, FR-283-AC-19 and
FR-330-AC-9 (the finite-window part): the
spine evaluator returns a definite verdict on a closed complete window, pending
or indeterminate only for a genuinely unresolved obligation, and never refuses
the profile.

Catches a `ProfileNotEvaluated` refusal, false extension applied to a sparse
window, an empty window left unknown, a missing valuation read as false, an
incomplete input read as closed, an event at the inclusive deadline dropped, a
watermark that fails to settle a silent window, a result that depends on
ingestion order, and a repeated order key of one authority ordered by
observation identity for an order-sensitive operator, plus a package report
that changes unique authored atom text, invents a per-use locus for a shared
node, refuses valid differing spellings, or obtains text from a source the
caller did not supply.

## Test Procedure

Each row compiles a unit selecting
`filament.temporal.timestamped-event.finite-window/v1` (clock `ms`, `Exact`
cover unless stated), builds the `TimestampedTrace` from the stated stamps,
valuations and progress, and runs it through the spine evaluator and through
`run_clause`. Stamps are in ms. `W` is the watermark, `C(t)` is
`Complete { through: t }`, `Inc` is `Incomplete`, scope is `Closed` unless
stated, and `p`, `q` are `holds` atoms of the fixture.

For rows 41 and 42, use the source and checked-package run routes with the
same caller-supplied `sources`, matching each atom region by source reference.
These are direct byte-only adapter requests after caller provisioning of
admitted `Source` values. They perform no source-file intake during execution.
Exercise a `Timestamped` trace, an FR-504 `Progressed` trace and a call carrying
the corresponding progress ledger; each fixture must produce non-empty
decision support. The package route receives the emitted checked package and
does not compile source again. Text comes only from the caller's `sources`,
including when a package handoff holds other source bytes; no implicit file
read supplies missing text.

For rows 43 and 44, exercise the command's `native-run/1` wire request with
`package` and the explicit top-level `sources` array from
[FR-1039](../functional/FR-1039-run-every-native-run-member-over-a-selected-checked-package.md).
Use exactly the existing five-field source selections, for example
`{"file":"unit.native","authority":"example","identity":"unit-1","document":"doc-1","formal_revision":1}`.
The command explicitly reads those selected files during intake, then passes
the admitted sources to execution. This file intake is distinct from the
direct byte-only adapter's absence of file reads. Source-run command controls
omit `sources` and use their compilation's admitted sources.

For rows 45–47, use the existing valid source fixture
`tests/corpus/temporal/timestamped-window.native`: `record Pulse { ok: Boolean; }`,
clause `StampedPulse`, binder `p: Pulse`, clock `sensor`, with its existing
timestamped-event profile and `timestamp_unit` `ms` selection. Replace only
the clause body as stated in the row. Supply samples stamped 0, 2, 5 whose
`ok` values are true, false, true, `W` 5, `C(5)`, scope `Closed`. The body
is `always[0,5]` over the stated atom or conjunction. Run each through the
source and emitted-package routes with equal caller sources, then through
their command routes with row 43's explicit package source selection.
Check that the shared-node fixtures actually retain multiple `Expression`
regions for one checked atom, with one explicit captured association per
consuming use. The declaration, claim occurrence, consuming slot and visit
identify that association; declaration containment, candidate rank and text
equality do not select it. Assert each exact region against independently
located literal source bytes and the admitted source map. The caller spellings
`holds( p.ok )` and `holds(p.ok)` remain different names for their respective
uses even though the checked atom is shared; no printer supplies their text.

For rows 48–50 and 52, use the existing `sampled` fixture in
`fsl-package-write/src/emit/tests/temporal_aggregate.rs`: `Sample` has
`v: Int[0, 9]` and `w: Int[0, 9]`, clause `Window` binds `e: Sample` under
the event-position profile. Put the stated aggregate or conjunction under
`always[0,0]`, with one sample `{v: 0, w: 1}`. For row 51 use that file's
`package_window` fixture under the timestamped profile, importing the
existing `example/config-version` model as `Config`, selecting clock
`events` in `ix://example/config-version/unit/ms`. Supply one Sample at
stamp 0, `W` 0 and `C(0)`. Put the stated conjunction under `always[0,0]`.
This uses the fixture's actual `Config::s`/`Config::ms` normalization,
not a guessed unit identity. Exercise source and checked-package rendering
with their actual evaluated records and equal caller sources. The
record-subject source run is an additional monitor control for
`InsufficientData`. Verify the shared checked node and all candidate regions
as in rows 45–47; an equal-body fixture that never creates multiple
candidates does not satisfy these controls.

All expected aggregate labels below come from the literal input spellings,
not output captured from a printer. Each consuming use retains its own whole
caller text and expression region, including authored units, whitespace and an
omitted default min_count. The normalized aggregate identity and evaluator
results remain independent of those spellings. These procedures add no
aggregate proposition to FR-931's printer.

| # | Clause (`on origin` unless stated) | Trace and progress | Expected |
| --- | --- | --- | --- |
| 1 | `always[0,5] holds(p)` | stamps 0,2,5; p = T,F,T; W 5; C(5) | `Completed(false)` at position 0 |
| 2 | same | p = T,T,T | `Completed(true)` |
| 3 | `eventually[0,1] holds(p)` | stamps 0,2,5; p = F,T,F; W 5; C(5) | `Completed(false)` at 0; with `[0,2]` `Completed(true)` |
| 4 | `always[0,1] holds(p)` | stamp 0; p T; W 1; C(1) | `Completed(true)`; the event-position control gives `Completed(false)` |
| 5 | `eventually[2,3] holds(p)`; then `always[2,3] holds(p)` | stamp 0; p T; W 3; C(3) | `Completed(false)`; `Completed(true)` |
| 6 | `eventually[0,5] holds(p)`, scope `Open` | stamps 0,1; p F,F; W 1; C(1) | `Pending {where 0, deadline 5}`; then W 5, C(5), no new event: `Completed(false)` |
| 7 | `eventually[0,5] holds(p)`; `always[0,5] holds(p)`, scope `Open` | stamps 0,1; W 1; C(1); p true at 1; p false at 1 | `Completed(true)`; `Completed(false)` |
| 8 | `eventually[0,5] holds(p)` | stamps 0,2,5; p F,absent,F; W 5; C(5) | `Indeterminate {MissingValuation, position 1, p}` |
| 9 | same, p true at 5 | p F,absent,T | `Completed(true)` |
| 10 | same | stamps 0,2,2,5; p = F,T,F,F (two observations at stamp 2 differ); W 5; C(5) | `Indeterminate {ConflictingValuation, position 1, p}` |
| 11 | row 8 with W 3 | C(3) | `Pending {deadline 5}` |
| 12 | `always[0,5] holds(p)` | stamp 0; p T; W 5; Inc | `Indeterminate {IncompleteInput}`; with C(5) `Completed(true)` |
| 13 | `eventually[2,3] holds(p)` | stamp 0; W 3; Inc; then C(2) | `Indeterminate {IncompleteInput}` both |
| 14 | `eventually[0,3] holds(q)` | stamps 0,3; q at 3; W 3; C(3) | `Completed(true)` |
| 15 | same | stamps 0,4; q at 4; W 4; C(4) | `Completed(false)` |
| 16 | `eventually[0,3] holds(p)` | stamp 0; p F; W 3; C(3); no later event | `Completed(false)` |
| 17 | `holds(p) until[0,1] holds(q)` and its `release` dual `on origin`; `holds(p) since[0,1] holds(q)` and its `triggered` dual `on each` (the anchor at position 2, where positions 1 and 2 participate) | stamps 0,1,1; no order keys; then a key on position 1 only | stage `evaluate`, `invalid_runtime_input`/`invalid-value` at position 2 each; `eventually[0,1] holds(p)` evaluates; the one-key case refuses at position 2 |
| 18 | row 17 `until` | distinct order keys, one authority; then two authorities; then trace listed in reverse, keys unchanged | evaluates; refuses; same result as the first |
| 19 | `once[0,4] holds(p)` `on each`, activations at positions 0 and 1 (future reach 0, established at W 4) | stamps 3,4; p F,F; W 4; C(4) | `HistoryCutoff`: `Indeterminate {MissingHistory}` with `where` 0 (the first activation in position order); `AuthoritativeOrigin`: `Completed(false)`; p T at 3: `Completed(true)` for both |
| 20 | `holds(req) implies eventually[0,3000] holds(ack)`, cover `Counter{u=0}` | req at 0; ack at 2998, 3000, 3001; W, C beyond 3001 | `Completed(true)`; `Indeterminate {StraddlesBound}`; `Completed(false)`; with `Exact` cover true, true, false |
| 21 | `holds(req) implies eventually[0,3000] holds(ack)`, `Counter{u=1}`, req at 0, ack at 2997, 2998, 3003; W and C beyond 3003 (`TCV-06` to `TCV-08`); and the comparison functions `within_bound` and `definitely_before` called directly on FSpec `tick-cover-vectors.json` `TCV-09` to `TCV-15` (the bounds 0, 1 and -1 of `TCV-13` to `TCV-15` and the `definitely_before` pairs are not clause intervals) | per the vectors | true, indeterminate (`StraddlesBound`), false for `TCV-06` to `TCV-08`; the file's expected value for each of `TCV-09` to `TCV-15` |
| 22 | `eventually[0,2] holds(p)` `on each` | stamps 0,10; p F,F; W 10; C(10); then p T at 0 | `Completed(false)` at 0; then `Pending {where 1, deadline 12}` |
| 23 | row 3's first clause, `temporal.evaluation_steps` bound 6 then 7 | stamps 0,2,5; p F,T,F | typed `Incomplete` naming the visit bound and denied location; the verdict with usage 7 |
| 24 | `run_clause` over rows 1, 3 first case, 6, 8 | as rows | `violation`/exit 10 pos 0; `success`/0; `pending` with FR-285's pending-clause exit; `indeterminate`/11 cause `MissingValuation`; no `unsupported_profile` |
| 25 | the row 1 clause over `TraceInput::Finite`, and an event-position clause over `Timestamped` | none | stage `admit`, `invalid_runtime_input`/`invalid-value` each |
| 26 | rows 1 to 22 run twice | same inputs | equal outcomes and one result identity |
| 27 | row 20's clause, cover `Counter{u=1}`; then `Exact` | req at 0; no ack; W 3001, C(3002); W 3002, C(3002); then Exact W 3000, C(3000) | `Pending {deadline 3002}`; `Completed(false)`; `Completed(false)` |
| 28 | `always[0,5] holds(p)`, scope `Closed` then `Open`; `eventually[0,5] holds(p)` | stamps 0,2,5; p T,F,T; W 5; C(5); and p F,F,T | basis `closed-scope` / `decisive-counterexample`, verdict false both, support {(1,p)}; second clause basis `closed-scope`, true, support {(2,p)}; `Pending` basis `unsettled`; `Indeterminate` basis `unavailable` |
| 29 | row 28 with scope, surrounding execution, completeness and a stage-local count, value or storage stop varied one at a time | as row 28 | only the named field (and the basis for scope, the verdict class for completeness as rows 12 and 13 state) changes; a bound stop reports assessment `Failed` and its typed diagnostic |
| 30 | row 1's request varied one input at a time: unit, cover, one stamp, one valuation, one order key, W, through, lower-boundary kind, a configured visit bound | each alone | a distinct result identity each time; the original identity is unchanged |
| 31 | `eventually[0,5] holds(p)`; then the same clause with an empty trace | stamps 0,2,5; p F,F,F; W 5, C(9); W 3, C(9) | `Completed(false)`; `Pending {deadline 5}`; stage `admit` `invalid_runtime_input`/`invalid-value` for the empty trace |
| 32 | row 1's first clause, observations listed as stamps 5,0,2 then 0,2,5 | p T at 0 and 5, F at 2 | equal outcome, support and `result_identity` for both listings (FR-501-AC-18) |
| 33 | row 32's listing 5,0,2 | p T at 0 and 5, F at 2 | `Completed(false)` at position 0; support {(1,p)} (FR-501-AC-19) |
| 34 | row 17's `until` over keys from one authority, listed as given and reversed | keys 1, 2 at stamp 1 | one outcome for both listings (FR-501-AC-20) |
| 35 | four observations at one stamp: keys A1, A2 (authority A), B1 (authority B), none; three listings | one clause, equal valuations | canonical order A1, A2, B1, keyless; one `result_identity` (FR-501-AC-21) |
| 36 | row 20's clause, the cover omitted from the trace input | req at 0; ack at 2998, 3000, 3001; W, C beyond 3001 | `Completed(true)`, `Completed(true)`, `Completed(false)` (FR-501-AC-22) |
| 37 | row 8's clause | stamps 0,2,2,5; p = F,T,T,F; W 5; C(5) | `Completed(true)` (FR-501-AC-23) |
| 38 | row 27's request with the supplied cover `Counter{u=1}`, W 3001, C(3002); then the same input with cover `Exact` | req at 0; no ack | `Pending {deadline 3002}`; `Completed(false)` and a different result identity (FR-501-AC-24) |
| 39 | row 1's request with `execution` `Open`, then `Closed` | as row 1 | the same verdict; the premises report `Open`, then `Closed` (FR-501-AC-25) |
| 40 | row 17's `until` and `release` `on origin`, and its `since` and `triggered` `on each` (the anchor at position 2); then `eventually[0,1] holds(p)` | stamps 0,1,1; positions 1 and 2 both keyed `(A, 1)`, distinct identities (a third atom differs); listed as given, then the two keyed observations reversed | stage `evaluate`, `invalid_runtime_input`/`invalid-value` at position 2 for each of the four operators and both listings; `eventually` evaluates with one outcome and one `result_identity` for both listings (FR-501-AC-26) |
| 41 | BothRoutesSupportAtomParity: row 28's clauses with the atom authored as `holds( p )` | row 28's timestamped inputs and equivalent FR-504 progressed inputs, with and without a valid ledger; the same caller-supplied sources on both routes | equal decision-support pairs on both routes, with the atom name exactly `holds( p )`, including its internal spaces and the whole `holds` atom; positions remain those of the corresponding trace |
| 42 | PackageMissingSourceRefusal: row 41's direct byte-only package request after caller provisioning | remove the caller-supplied source whose reference matches the atom region; then replace it with a source of another reference; then supply the matching reference with bytes shorter than the span or with a span endpoint inside a UTF-8 scalar | each case preserves FR-283's `SourceNotSupplied` contract: category refusal, `invalid_runtime_input`/`missing-member` naming `sources`, exit 20, with the region's source identity and no clause record; the run refusal stays at stage `call`, as on the source route, without using handoff source bytes, doing file intake during adapter execution or compiling source again |
| 43 | PackageCommandSupportAtomParity: row 41 through the command's package route | explicitly select the unit's exact original bytes in `request.sources`; use an authored file path different from the compile path and separately change only valid `document` and `formal_revision`; run timestamped and progressed inputs, with and without the ledger | non-empty support pairs equal the source command control and direct adapter; atom text is exactly `holds( p )`; native reference matching and text do not depend on the valid formal metadata or file path; explicitly selected files are admitted once before execution, no source compilation |
| 44 | PackageCommandMissingSourceRefusal: row 43 | omit `sources`, use `[]`, replace the native reference, shorten the valid admitted UTF-8 bytes, then move the region endpoint inside a UTF-8 scalar; retain different source bytes in the handoff | each gives row 42's stage `call` refusal and no clause record; the command's explicit source intake is permitted, while the handoff supplies no fallback text; an invalid-UTF-8 source file instead retains FR-001's source/S0 intake refusal, not `SourceNotSupplied` |
| 45 | UniqueRegionExactText: `always[0,5] holds( p.ok )` | one `Expression` candidate for the atom in `StampedPulse`; the stated samples and progress | both routes name the atom exactly `holds( p.ok )` and use that exact expression region as locus; verdict `Completed(false)`, basis `closed-scope`, support exactly {(position 1, that checked atom)} |
| 46 | SharedIdenticalText: `always[0,5] (holds( p.ok ) and holds( p.ok ))` | one shared atom with both whole caller texts byte-identical; the stated samples and progress | both routes name each use exactly `holds( p.ok )` and retain that use's expression region; original false verdict, basis and support positions retained |
| 47 | SharedDifferingText: `always[0,5] (holds( p.ok ) and holds(p.ok))` | one shared checked atom with differing caller text bytes; the stated samples and progress | both routes name the two uses exactly `holds( p.ok )` and `holds(p.ok)` respectively, each at its captured expression region; original false verdict, `closed-scope` basis and position-1 support retained, without another attribution outcome |
| 48 | UniqueAggregateText: `count over past[0,9] min_count 2 >= 1` | one aggregate region; the stated Sample | name exactly `count over past[0,9] min_count 2 >= 1` and that exact expression locus; monitor retains `InsufficientData`, position 0, count 1, min_count 2 |
| 49 | SharedIdenticalAggregateText: two copies of row 48's atom joined by `and` | byte-identical caller text at two regions for one shared checked aggregate | each use retains row 48's whole caller text and its own expression region, never a declaration fallback; original insufficient-data result and counts unchanged |
| 50 | SharedDefaultAggregateText: `count where holds(e.v > 1) over past[0,9] >= 1` and `count where holds( e.v>1 ) over past[ 0 , 9 ] min_count 1 >= 1`, joined by `and` | differing text but one shared checked aggregate under FR-194's default min_count rule | each use retains its stated whole caller spelling and captured expression region, including omitted versus explicit min_count; the monitor retains `InsufficientData`, position 0, count 0, min_count 1, attributed to the evaluated use without selecting by source rank |
| 51 | SharedDurationAggregateText: `count where holds(e.v > 1) over past[0 Config::s, 3 Config::s] >= 1` and `count where holds( e.v>1 ) over past[ 0 Config::ms , 3000 Config::ms ] min_count 1 >= 1`, joined by `and` | equivalent duration bounds normalized to selected ms, with differing source bytes and omitted versus explicit min_count | each use retains its stated whole caller spelling and captured expression region, including `Config::s` versus `Config::ms` and omitted versus explicit min_count; checked windows remain equal after normalization; original result, counts, basis and support positions unchanged |
| 52 | AggregateKindsAndComponents: for each literal label in the following table, use two source spellings differing only in whitespace (and `0.5` versus `rational(1, 2)` for quantile) | same shared-node/candidate checks; one stated Sample; min_count 2 | each use retains exactly its literal caller spelling and captured expression region; original insufficient-data count 1 and min_count 2 retained; normalized quantity components follow row 51 without replacing authored text |

Row 52's independent input spellings cover every aggregate kind and optional parts:

| Kind | First authored spelling |
| --- | --- |
| count | `count over past[0, 9] min_count 2 >= 1` |
| sum | `sum of e.v over past[0, 9] min_count 2 <= 15` |
| min | `min of e.v over past[0, 9] min_count 2 >= 0` |
| max | `max of e.v over past[0, 9] min_count 2 <= 9` |
| fraction | `fraction holds(e.v > 1) over past[0, 9] min_count 2 >= rational(1, 2)` |
| quantile with filter | `quantile rational(1, 2) of e.v where holds(e.w = 1) over past[0, 9] min_count 2 <= 9` |

## Expected Results

- Outcomes are asserted as fields (variant, position, deadline, reason), never
  message text.
- Command-intake controls assert the outer `native-run-result/2.code`:
  `io-error` for a selected-file failure at stage `file` and
  `invalid-identifier` for a formal constructor failure at stage `request`,
  each exit 20. Independently set the selected source's `document` to `""`
  and its `formal_revision` to `0`: `/details/code` is respectively
  `invalid_identifier` and `invalid_source_revision`, and `/details/path`
  names the rejected field. Native diagnostic catalog codes retain their
  underscore spellings; the original constructor diagnostic is not
  normalized to another code or nested under `details.diagnostic`.
  FR-001 source/S0 and `SourceNotSupplied` call refusals are unchanged.
- No row returns a truth value for a case the table marks `Pending` or
  `Indeterminate`, and no row marked definite returns `Pending` or
  `Indeterminate`.
- The independent expected values come from the authored stamps and FSpec's
  vectors, never from the evaluator's own output.
- Rows 45–47 assert each use's name and expression locus and equal
  source/package results. Reversing candidate enumeration does not select
  another use. Distinct checked atoms remain distinct if printed labels
  coincide; labels and source rank are not identity. Apply rows 42 and 44's
  missing, wrong-reference, short-byte and split-UTF-8 controls to each
  explicitly selected use. Canonical printing supplies no fallback. A
  refused condition retains its original refusal and category under the
  same exact captured-use rule.
- Rows 48–52 assert each aggregate use's authored name and expression locus,
  retaining all evaluator fields and checked identity. Reverse the two
  authored spellings and move whitespace between them: each selected use
  still retains its own text, not a shared canonical label. Missing/wrong
  source, short bytes and split UTF-8 at the selected use retain
  `SourceNotSupplied`. Damage outside that use's selected region alone does
  not authorize a source refusal or a declaration-wide validation rule.
  Independently changing normalized min_count, a bound, kind, filter or
  threshold keeps semantically different aggregates distinct. Reformatting,
  omitting default min_count and equivalent duration units may preserve
  checked identity without merging consuming uses. No synthetic locus,
  attribution refusal or new outcome row is introduced. FR-931 TL lowering
  and its supported proposition forms remain unchanged.

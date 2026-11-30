---
id: TC-1331
title: "Evaluate from a checked package read from its bytes alone"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-531
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-517
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-251
    type: references
  - target: ix://agent-ix/filament-contract-ir/FR-357
    type: references
  - target: ix://agent-ix/filament-contract-ir/FR-358
    type: references
---
# TC-1331: Evaluate from a checked package read from its bytes alone

## Description

Verify the bytes-only entry and its selected-monitor preparation boundary.
Scope: FR-531-AC-1 through FR-531-AC-35, FR-531-AC-45 through FR-531-AC-48, FR-531-AC-52 through FR-531-AC-63. **R** is the package of FR-517.
The isolated bytes-only consumer test crate depends on `filament-contract-model`,
`fsl-package` and `fsl-eval` only. Producer transport and selected-monitor
preparation tests additionally obtain authentic final emissions, admitted model
inputs and the FR-251 plan context through their public FSL APIs before handing
rows or bytes to the consumer. Row 62 runs instead as a crate-internal
`fsl-package` test that sets the view unit tables directly.

## Test Procedure

| Row | AC | Input | Expected |
| --- | --- | --- | --- |
| 1 | 1, 3 | in a child run given only **R**'s handoff directory: `read_checked_package`, `BarePackage::new`, one temporal call, one slot call | both return a result; the source unit is never compiled |
| 2 | 2 | compile-fail probes of a `BarePackage` from bytes, from a decoded graph and from a term; API-surface listing of the signatures | each fails to compile; no signature names `CheckedPackage`, `Emission` or `AdmittedPackageRead` |
| 3 | 4 | each clause form and each slot kind **R** holds; a non-temporal node; a non-protocol node | results; `clause-root-unresolved` and FR-390-AC-4's refusal, empty charge logs |
| 4 | 5 | slot call with no supply, foreign rows, unknown rows; the temporal call with no supply; `read_checked_package` over a lock that selects a dependency the evidence lacks | `MissingIdentityWitness`, `ForeignIdentityWitness`, `UnknownIdentityWitness` as exit-21 `Admission`, meter untouched; the temporal call returns; the reader refuses `MissingImport`, so no package is admitted and no call-time dependency refusal exists |
| 5 | 6 | an admitted `temporal_bindings` channel missing a required row for one admitted temporal clause | the call returns `activation = Unavailable` with the clock's `Missing` non-value; the meter's charge log remains empty |
| 6 | 7 | encode **R**'s results; search for the clause names, `source:` labels and source map regions; read the progress binding | none present; the binding holds `package.name()` |
| 7 | 8 | **R**'s directory: read `identities.json`; compare with the encoding of the in-process rows; write twice; omit the file from the supply | slot call evaluates; bytes equal; two writes equal; `MissingIdentityWitness` for the slot call only |
| 8 | 9 | enumerate the public methods of `EvidencePackage` and `CheckedPackageEvaluation` against the inventory table | one row each; an unlisted method fails the test |
| 9 | 10 | charge logs of bare and in-process calls; `new`, `with_supply`, view creation | equal; no `Meter` taken; a refusing call leaves the meter identical |
| 10 | 12 | `ReadIdentityRows::read` over a non-JSON file, an unknown or repeated member, another `format`, a row the package does not hold, a form that does not match its identity | `Malformed`, `Malformed`, `Format`, `Unjoined`, `Unjoined`; no rows |
| 11 | 13 | **R**'s identity file: every identity kind; a unit with kind `compound`; a declared unit with an absent node reference; a `declared_unit` row whose identity is a record; a forged row that joins | encodings as stated; rows equal the writer's; `Malformed`; `Unjoined`; `Unjoined`; accepted with no authority claimed |
| 12 | 11 | read FR-515, FR-516, FR-520 | the out-of-scope sentence is gone; each has a "Consumer entry" section naming FR-531 |
| 13 | 14 | TC-1070 fixture E's handoff directory: read `equality.json`; compare with the encoding of the in-process rows; write twice | `Refund`'s retry relation evaluates; bytes equal; two writes equal |
| 14 | 15 | `ReadEqualityRows::read` over a non-JSON file, an unknown or repeated member, an unknown fact tag, another `format`, a row the package does not hold, a row that is no equality application | `Malformed`, `Malformed`, `Malformed`, `Format`, `Unjoined`, `Unjoined`; no rows |
| 15 | 16 | a slot call on fixture E's `Refund` retry relation with `equality: None`, foreign rows, the package's own rows without the application's row; `Refund`'s `trigger.guard` | `MissingEqualityWitness`, `ForeignEqualityWitness`, `UnknownEqualityWitness` as exit-21 `Admission` at `CallAdmissionLocus::Package`, meter untouched; evaluates |
| 16 | 17 | the vector rows of "The equality file"; a row of every fact tag, value-type tag, owner kind and a compound unit in a fact row; malformed rationals; a compound unit in `source_units` | bytes equal the vector; rows round-trip with byte-identical rewrites; `Malformed` |
| 17 | 18 | rows with a `carried_quantity` fact value type over each carrier, a `bounded_quantity` with and without bounds, a `map` with and without a bound, and the example of "Value encodings"; a bound in another unit; an unknown carrier tag; two maps differing only by key; a map whose key is an `option` | write then read returns equal rows, byte-identical rewrite, the example value-type subtree as JSON, members in order; the two key-differing maps write different subtrees; `Malformed` for the other-unit bound, the unknown carrier tag and the `option` key |
| 18 | 19 | a genuine final source-record emission, including renamed members and nested opaque types | required `/2` rows round-trip unchanged; native IR record join and `source_record_view` equal the producer row |
| 19 | 20 | old format; missing required arrays; repeated/unknown members; malformed or over-depth opaque key, including an isolated deep-key writer/reader control; stale/foreign/missing/conflicting record rows | typed parser/native row refusal; an empty supplied record set refuses at the actual native request and maps to public `MissingTypeRepresentation`, with no structural-key success fallback |
| 20 | 21 | a fixture's `with_supply` on a budget measured at (W, S), then (W - 1, S) and (W, S - 1) | the package; `ExhaustedWork`; `ExhaustedStorage`; consumed counters as IR reports; never `UnknownIdentityWitness`, a fault or an empty set |
| 21 | 22 | foreign rows, unknown rows and no supply through an admitting budget; unknown rows through a budget one unit short | the three witness refusals at the slot call; the budget denial from `with_supply` |
| 22 | 23 | two `with_supply` on one budget; selection, world and projection calls on the first package | cumulative counters; the second refused at the first crossing charge; no further native charge from the calls |
| 23 | 24 | for `with_supply`, `from_read` and `from_emission`, also reuse one budget for two joins at (2W, 2S), (2W - 1, 2S) and (2W, 2S - 1); independently measure each entry's native work W and storage S: evaluation view, `from_read`, `from_emission`, handoff writer; run each at (W, S), (W - 1, S), (W, S - 1) | exact bounds succeed; work and storage one short respectively refuse with the correct setting and `ViewFailure::Exhausted`, `PackageMismatch::Exhausted` or `Error::NativeJoinExhausted`; a refused writer leaves no directory; opaque-budget denials preserve the original configured bound, native locus and setting, and actual is cumulative consumed plus first unpaid charge |
| 24 | 25 | signature inspection of the six entries; a search for `NativeJoinBudget::new` in library sources | mutable-reference parameters; none below an entry; no `Copy` or `Clone` on `BarePackage` |
| 25 | 45, 46 | the admitted model union `Mode` with cases authored `Idle`, `Circle(Integer)`, `Armed(Clock)`; a final monitor-plan emission whose typed input reaches it; `Emission::selected_model_union_rows` | one row; the selected document, the cases in UTF-8 order `Armed`, `Circle`, `Idle` with ranks 0, 1, 2 and authored positions 2, 1, 0, and `Clock`, `Data`, `None` payloads; those rows as `SelectedMonitorClosureRows::model_unions` are admitted by the native closure and the union node projects; the same closure with no rows refuses `Exact(UnavailableIdentityWitness)` |
| 26 | 47 | the payload classifier over normalized records: `Clock`, an alias of `Clock`, a sequence over `Clock`, a map over `Clock`, no payload, one data position, a data position with no payload type, two data positions | `Clock`, `Clock`, no form, no form, `None`, `Data`, no form, no form; public intake refuses alias, sequence and map payloads, so this step claims no end-to-end admission |
| 27 | 48 | two documents of one variant type with the cases authored in opposite order | positions follow authored order; keys, exports and canonical order are equal |
| 52 | 52 | a clock-configured temporal declaration whose required whole `temporal_bindings` channel is absent | Contract IR admission refuses `invalid_package`/`timed-node-reference` at the clause body before evaluation; no empty-channel admission |
| 53 | 53 | strict-read a checked temporal-clause package after removing its matching `profile_selections` row | the reader refuses as `invalid_package`/`operation-law-unselected`, with typed cause `OperationLawUnselected` at the clause application's `/laws/0/definition` locus; no package is returned and no call occurs |
| 54 | 54 | after strict admission, call with a selected definition identity unsupported by the evaluator | call-time `clause-unreadable/profile-unknown` |
| 55 | 55 | after strict admission, call with a selected infinite-trace profile | call-time `not-finite-window-profile` temporal refusal |
| 56 | 56 | compare charges for the AC-54 profile-unknown refusal with FR-516's source-route counterpart | equal source-route charges |
| 57 | 57 | compare charges for the AC-55 infinite-profile refusal with FR-516's source-route counterpart | equal source-route charges |
| 58 | 58 | inspect the AC-53 strict-read refusal before any evaluation call | no evaluation work is charged |
| 59 | 59 | root `dep` declaring `unit ms : Time = rational(1, 1000) * s`; a `HandoffSupply` replay with an artifact whose admitted bytes name `dep`: the root's own content, then one declaring `rational(1, 2000) * s`, then that artifact supplied under the identity `lib`; for a function converting 3 s to `ms` and for a function comparing `three_seconds_in_ms()` with `3000 ms` | `PackageRead(Malformed)`, `invalid_package` with no cause; no result, so no converted value or verdict |
| 60 | 60 | `HandoffSupply` replays with two artifacts whose admitted bytes name one package, identical then differing, in both orders; then that package name held once | the first four return `PackageRead(Malformed)`, `invalid_package` with no cause; the last is not refused for its names |
| 61 | 61 | `with_dependency_artifacts` with an artifact whose package name is the root's, equal then differing; two artifacts of one package name, identical then differing; then distinct package names, none the root's | `DependencyJoinRefusal::Name` carrying that package name, `code()` `invalid_package`, no cause, no `LimitExceeded`, never `stage_limit_exceeded`, and no `BarePackage` for the first four; the last returns the package |
| 62 | 62 | in `fsl-package`, join the views and set their unit tables so that unit definitions, then dimension definitions, under one node key are unequal, and once so that they are equal; call `world()` and `world_with_source_objects()` | the internal fault `authenticated-unit-definitions-agree` and no unit table for each unequal set; one world holding the definition once for the equal set |
| 63 | 63 | the FR-850 directory loader and `read_checked_package` over a package that selects its own name, with and without a package supplied under that name, and over one that reaches it through a library, with differing content under that name; a `HandoffSupply` replay of the direct and the through-a-library package, with every selected package supplied | the loader: `invalid_package`/`definition-cycle` in every case; the reader: `invalid_package`/`definition-cycle` where every selected package is supplied, `missing_import`/`missing-selection` for the unsupplied direct selection; the replay: `CatalogPackage`, `invalid_package`/`definition-cycle` at `/lock/dependency_selections/0` and at `/lock/dependency_selections/0/lock/dependency_selections/0`; no `BarePackage`, no item evaluated |

Trace each procedure row with `TC-1331` and the AC id in its second column. In
particular, the admitted missing-clock-row result owns `FR-531-AC-6`, and the
strict-read missing-profile-row result owns `FR-531-AC-53`; the latter is not a
call-time profile-selection test.

For AC-26, write and read an authentic source-union emission with nullary and positional payload members, comparing complete original rows and native joined rows and byte-identical rewrites. For AC-27, reject format `/2`, absent `source_unions`, empty member identities, stale member names, foreign source owners and conflicting repeated rows with typed refusals and no partial read. Verify absent union witnesses through the bare union refusal tests.

For AC-29, compare the complete equality application, fact and source-unit rows
of an authentic final emission at ample and exact measured native allowances.
Exercise its source-admission and handoff-writing paths. Repeat on one budget,
then lower each resource by one and try zero storage, asserting the typed first
unpaid kind, amount and locus, cumulative admitted prefix and absence of an
authoritative partial witness. Observe the adapter's allocations so a denied
materialization step and compact refusal cannot allocate their payloads.

For AC-30, use source ordered and unordered enums, a model enum shape and
sequence, set and bounded-collection rows from one final emission. Compare
complete native rows and original Exact identities after conversion, including
canonical variant order. Compose equality, enum and collection adapters on one
budget and exercise exact, one-short and zero-storage boundaries. Preserve an
earlier first-denial locus across a later attempted conversion. Every external
row-copy denial names `AdapterRow(i)` with its actual retained input index and
channel form, including a real second-row denial followed by another attempted
charge. The adapter does not replace it with a native `ReachedRow` locus.
Re-reading borrowed retained rows adds no owned-storage charge.

Use one genuine emission retaining both a sequence and a map with a scalar key
and a record value. Convert the selected sequence, join its authentic rows and
project its original native type and nodes while the unrelated map remains in
the emission. Convert the selected map with its original `Some(key_node)`,
value node and complete Exact `ValueType::Map`; pass those converted rows and
that emission's original record/member witnesses through actual native joining
and projection on the same budget. Compare original key-then-value order,
record value identity, bound and complete map type without rebuilding them
from the wire. The sequence's converted key remains `None`.

For adverse controls, remove the actual map key, replace it with another
retained node, and put the map's original key on the non-map sequence row.
Require the native owner's typed refusal at the collection, charged work and
no partial joined or projected result. Keep the untouched original rows and
unrelated selection control unchanged. Repeat key-copy allocation admission
and denial at exact, one-short and zero-storage boundaries; denied clones and
their compact diagnostics allocate nothing and preserve the original
`AdapterRow(i)` locus and allowance.

For AC-31, obtain an authentic emission with nonempty source records, members
and unions. Materialize its identity rows and compare every retained original
declaration, field, member, union key and ordering to the producer's claims;
then pass the rows through the actual native identity join and type projection.
Derive expected row positions independently from the original retained slices.
Select a later input field without renumbering its retained index and require
an exact `AdapterRow(i)` refusal. After a paid genuine record prefix, refuse
the later record member and union payload copies at their original outer row
positions; verify those indices through the actual output adapter loops, and
preserve the first denial across a later attempted complete adapter call.
Measure producer input copies and the single native join separately from the adapter's later declaration,
field, record/member and union copies, requiring their sum to equal the shared
budget's cumulative consumption. Repeat with exact allowances, one below each
resource and zero storage. A refusal returns no partial rows and preserves the
original configured bound, admitted prefix and first unpaid row locus. Compose
a second adapter on that same budget and require no restored allowance.

For AC-32, build two genuine tick-monitor emissions with the same authored
names but distinct original package/model identities. Through FR-251's public
plan context, obtain the first emission's plan, obligations, admitted order and
progress association. Join its converted selected rows through Contract IR and
perform the actual selected type-closure projection. Compare complete native
values, original node/declaration/member identities and Exact types. Present
the second emission's association or omit each required authority in turn;
require the typed refusal and no executable context, without fabricating a
plan, graph or owner receipt. Dropping producer preparation objects does not
change the retained context. Borrowed context reads add no owned-storage charge.

For AC-33, use a real allocation observer, warmed independently from its payload
fixtures. Prepare fresh owner-produced lazy numeric values, including `2^127`,
`-(2^127 + 1)` and larger heap-backed values, without displaying or inspecting
them before the measured call. Observe only materialization or conversion;
retain its result and perform assertions after observation ends. Require
observed allocations on a successful owned copy. Denial before the first
allocation observes none; a later denial may retain allocations admitted before
its first stop but allocates no denied payload or owned diagnostic. Exercise
second-row work and storage denials, asserting the actual row locus and original
bound remain unchanged after an attempted different charge or adapter call.
Native budget construction and a fresh observer are not replacements for those
shared-budget controls.

Bind each new test with a two-id attribute such as
`#[trace("TC-1331", "FR-531-AC-29")]` or
`#[trace("TC-1331", "FR-531-AC-30")]`. Bind AC-31, AC-32 and AC-33 with their own
two-id attributes; a source-enum locus test names AC-30 rather than the equality
materialization criterion.

**Clock member entries (FR-531-AC-34).** Write and read back the `identities/7`
file of the AC-34 unit; compare each data and clock entry, the `source_tuples`
row, the union's `clock_payload` and the operation's `clock_parameters`; then
feed the `/6` document and each malformed entry of AC-34 and expect `Malformed`
with no partial read. Bind it `#[trace("TC-1331", "FR-531-AC-34")]`.

**Requirement records (FR-531-AC-35).** Compile the AC-35 unit, emit it and
compare each `requirement_items` row and `value_validity` record node with
the record of `CheckedGraph::requirements()` at the same position; read the
package bytes, build the `BarePackage` and compare `call_requirements` for
`f`, `f2`, `sq` and `g` with `call_requirements_for` over the compiled unit;
then remove `f2`'s second row and expect the strict reader's refusal with no
`BarePackage`. Bind it `#[trace("TC-1331", "FR-531-AC-35")]`.

**Model union producer (FR-531-AC-45 to AC-48).** Emit a monitor plan whose typed
input reaches the AC-45 union, read `Emission::selected_model_union_rows`, and
compare each row and case with the authored source facts; pass the rows to the
native closure and project the union node; repeat with no rows and require
`Exact(UnavailableIdentityWitness)`. Bind these two tests
`#[trace("TC-1331", "FR-531-AC-45", "FR-531-AC-46")]` and
`#[trace("TC-1331", "FR-531-AC-46")]`. Run the classifier over normalized
records with the AC-47 tag and the reorder oracle with AC-48. The typed lowering
faults of FR-531-AC-49 are checked by inspection of `model_union_payloads` and
`KeyFault`, not by a runtime test.

**Model tuple identity channel (FR-531-AC-51).** Compile the AC-51 selected
model, write `identities.json`, compare its `model_tuples` and `model_unions`
rows to the final emission's retained identities, read the file with the strict
reader, and compare the joined tuple positions and union case identities from
the bare projection. Repeat with one channel absent and with one row whose
selected-document identity, declaration key, position order or member type is
changed; each malformed/incomplete witness refuses without a partial view.
Bind the test `#[trace("TC-1331", "FR-531-AC-51")]`.

## Expected Results

Each row's Expected column and each added criterion's complete value, refusal,
provenance and accounting assertions. Materialized rows alone grant no native
admission or execution authority. This procedure does not claim that a pending
implementation, generated backend or whole IR-721 campaign has passed.

---
id: ADR-043
title: "Split fsl-package into base, reader and writer crates; fsl-command keeps the edge"
type: ADR
relationships:
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-039
    type: depends_on
---
# ADR-043: Split fsl-package into base, reader and writer crates; fsl-command keeps the edge

## Status

Accepted; the split is carried out. The current crate map is the README `## Crates` section; the open gaps are listed under "Implementation status" below.

Accepted, 2026-12-08. Refines the layer-4 (`package`) and `command` rows of
ADR-011 section 6.1. `fsl-package` stays the crate that consumers name; its
body moves into the crates below it, in the manner of ADR-039.

The facade-size and root-surface rows below are target constraints, not a
claim that the target is complete. At the recorded workspace head,
`fsl-package/src/lib.rs` is 290 lines and declares `test_support`, and
`spec/architecture/package-root-surface.txt` is absent. The facade limit and
root-surface inventory remain implementation gaps.

`spec/architecture/package-split.toml` remains an active guard input: the
public-surface checker reads it and its tests require the file. It is not an
obsolete planning artifact and remains unchanged by this record cleanup.

## Implementation status at audit head eefc19b6

The facade and ratchet statements below are targets, not completed facts.
`fsl-package/src/lib.rs` is 290 lines and includes `test_support`; the named
`package-root-surface.txt` inventory is absent. `package-split.toml` remains
an active input to the public-surface checker and is not removed by this note.
The package split's ratchet is nonzero (upward 10, SCC modules 21), despite
the zero target. The layering data still lists `filament-mltl` as a normal
`fsl-command` edge although its manifest edge is dev-only. The current tree
also retains `tl.rs`, `transfer.rs`, `plan_synthesis.rs`,
`hybrid_plan_synthesis.rs` and `export*` in `fsl-command` alongside adapters
in `fsl-analyze`; the precise request/render ownership of those remaining
files is unresolved. The apparent overlap between `replay_request.rs` and
`fsl-replay-certificate-check/src/request/decoder.rs` is likewise unresolved;
no duplicate ownership or deletion is inferred.

## Context

Measured on `main` at `b60f2eba5c`. Line counts are production lines: a file
is counted up to its first `#[cfg(test)]` module body, and files under
`tests/` or named `tests.rs` are excluded. Reference counts come from text
search over production text, not from compilation, so they are estimates.

### fsl-package

The crate has 226 source files and 187,936 lines. 85,477 are production lines
(the 11-22 audit measured 54,534; the crate has grown since). The largest
production files are `emit.rs` (15,194), `reader_protocol_projection.rs`
(7,864 of 8,817), `bare_term.rs` (2,968) and `protocol_view.rs` (2,254).
`lib.rs` re-exports 272 names, 31 of them Contract IR types.

The writer and the readers are one module graph:

- The reader `checked_v2.rs` (1,948 lines) also holds the round trip that
  emits and then reads: `read_import_view`, `read_evaluation_package`,
  `AdmittedPackageRead` and `ClosureReader` call `emit_checked` and hold an
  `Emission` (`checked_v2.rs:36`, `:1231` to `:1948`).
- `checked.rs` (the S4 `CheckedPackage`) calls the emitter from
  `link_with` and `source_emission_operation` (`checked.rs:167`, `:1338`).
- Reader modules name writer types: `bare.rs` names
  `emit::SourceObjectMemberFacts` and `SourceObjectOperationFacts` (12
  references), `reader_protocol_projection.rs` takes `&Emission` (5) and calls
  `emit::body_locations::is_walk_node` (`:4033`), `verification_plan.rs`
  returns `EmitRefusal`.
- The writer names reader modules: `emit.rs` uses the timed-model types and the
  occurrence-role spellings of `checked_v2` (14 references), and
  `emit/monitor_plan.rs:357` reads its base package with
  `read_checked_package_v2_at`.

With every top-level module placed in one planned crate (section "Crates"),
49 production references point from a lower planned crate to a higher one, in
9 module pairs. The about 40 references from `emit` into `checked_views`,
`reader_protocol_projection`, `protocol_view` and `bare_slot` that earlier
counts reported are all in `emit/tests/` and do not cross a production
boundary.

There are 20 public `emit_*` free functions in `emit.rs` (`:6605` to
`:9044`), 14 of them named `emit_checked*`; 7 of the 14 exist only under
`test` or `test-support`. `SourceEmissionOperation` has 11 more `emit*`
methods (`emit/source_operation.rs:117` to `:305`).

`select_source_operation_clause` is a read-side free function over
`&CheckedPackage`, alongside `SourceOperationClause`; writer emission may use
the reader's source-operation discovery helpers but owns no selector.

`protocol_artifact_v1.rs` (50 lines) and `protocol_artifact_v2.rs` (91 lines)
have no user outside their own tests (`fsl-package/tests/it/`). Search of
filament-driver, filament-contract-codegen, filament-contract-ir,
filament-eval, filament-protocol and agent-ix code search found none. They are
kept only by FR-513-AC-16 and AC-17.

The independent certificate checker (ADR-039 rank 2) emits and reads back on
its source route. Every FR-1051 checker-code file was searched (the Checker
code row, including the `model_check/replay/**` files ADR-040 D-4 moves to
the certificate crate, the checker items in producer files, and
`tools/fsl-probability-check`). Production sites that call the writer or the
emit-then-read round trip:

| Site | Call |
| --- | --- |
| `certificate/zone_certificate.rs:1304` | `fsl_package::emit_checked` of a refinement's abstract package; `:786` holds the result in `ZoneCertificateRefusal::Package(Box<EmitRefusal>)` |
| `certificate/automaton/subject_context/reading.rs:64` | `emit_owned_for_analysis` on the source route of `over_for_run` |
| `certificate/automaton/subject_context/reading.rs:92` | `read_import_view` over that emission |
| `model_check/replay/identity.rs:38` | `emit_checked_for_analysis_with_cancel` (in `emit_owned_for_analysis`) |
| `model_check/replay/identity.rs:40` to `:43` | `UseEmissionBudget`, `CheckedPackage::source_emission_operation(..).emit_for_analysis` |
| `model_check/replay/identity.rs:231` and `:244` | `read_back`: `emit_owned_for_analysis`, then `read_import_view`; reached from `confirms_state_graph` and `confirms_hyper` (`model_check/graph_replay.rs:161`, `:177`) |

Checker code also names writer-side types without calling the writer:
`TemporalClockSelection` (`certificate/closure.rs:124`,
`model_check/graph_replay.rs:67` and `:107`, six signatures in
`model_check/replay.rs`), `EmitLimits` (`certificate/subject.rs:68`,
`probability_certificate/subject.rs:57`) and `EmittedPackage`
(`zone_certificate.rs:278`). The other hits (`refinement/package.rs:765`,
`model_check/hyper_replay/letters.rs:460`,
`refinement/failure/protocol_fixture.rs:149`) are test code. No hit in
`hybrid_replay`, `refinement` production code, `contract_check`,
`smt/independent_query`, `timed/explore.rs` or `tools/fsl-probability-check`.

FR-1051 B-1 trusts `fsl_package` as a whole crate, so today the checker may
call the emitter.

Users of `fsl_package` (files with production references): fsl-replay 115,
fsl-analyze 70, fsl-eval 67, fsl-command 32; outside the workspace
filament-integration 32, filament-contract-codegen 37, filament-driver 21 and
filament-protocol (10 production files, unpinned `branch = "main"`). Contract
IR's producer conformance lane (`tests/conformance_fsl_exact_producer/`)
builds a helper crate that names `fsl-package` and declares no Cargo
dependency on it; Contract IR's declared FSL edge is
`tests/conformance_fsl_ir1384/Cargo.toml` (`fsl-analyze`, `fsl-replay`,
`fsl-semantics`, `fsl-foundation`, `branch = "main"`).

### fsl-command

60,343 production lines (79,482 in all). Normal dependencies on 13 FSL crates
and 11 other agent-ix crates. `command.rs` is 7,924 lines (7,366 production)
and holds 8 `run*`, 6 `compile*`, 2 `prepare_run*` and
`export_with_limits_and_overrides` (`:3078` to `:4602`); each variant adds one
argument to the one before. filament-driver calls it from 17 files and
xtask from 35, 34 of them for `unique_json::read`.

By owner, the production lines are:

| Part | Lines | Files |
| --- | --- | --- |
| Orchestration: intake, run, compile, settle, items, clause, monitor, replay, prove glue | 13,600 | `command.rs`, `command/{package_run,items,clause,settle,requirements,runtime_sources,output_file,monitor,replay,prove,relationships}.rs`, `sources.rs` |
| Handoff and manifests | 4,300 | `checked_handoff*`, `command/{handoff,dependency_manifest}.rs` |
| Generate, analyze, plan lifecycles | 7,400 | `command/{generate,analyze*,plan*}.rs` minus plan search |
| Request and result wire records | 5,800 | `command/{wire*,request_shape,plan_request,model_based_test}.rs`, `unique_json.rs` |
| Output rendering | 2,200 | `command/output*` |
| Caller limits and overrides | 1,100 | `command/{limits,overrides}.rs` |
| TLA+ and Lean export backend | 15,100 | `command/export*` |
| Value and plan synthesis | 4,600 | `command/{synthesis,plan_synthesis,hybrid_plan_synthesis}.rs` |
| Temporal-logic lowering | 2,100 | `command/tl.rs`, `command/tl/` |
| Flow-report intake | 1,300 | `command/flow.rs` |
| Refinement transfer route | 1,100 | `command/transfer.rs` |
| Replay request reader | 1,100 | `replay_request.rs` |
| Package-input producer | 800 | `emit_checked_v2.rs` |

`lib.rs:50` names `fsl_inspect::CATALOG_PAIRS` (FR-286) and `:58`
`render_sources`; the ADR-011 command row ratifies this `fsl-inspect` edge
(QSL-4180). `filament-mltl` is a dev dependency used by the temporal-owner
integration tests; production lowering lives in `fsl-analyze`, and there is no
`filament_mltl` path in `fsl-command/src`.

## Decision

### fsl-package: crates and ranks

A crate refers only to crates of lower rank.

| Rank | Crate | Holds | Production lines (estimate) |
| --- | --- | --- | --- |
| 0 | `fsl-package-base` | The S4 `CheckedPackage` value and its data-only accessors; the records both sides exchange: the `Emission` record and its row types, `EmissionIdentity`, `AnalysisEmission` and `EmissionGraph`, the refusal records `EmitRefusal` and `V2ReadRefusal`, `SourceObjectMemberFacts`, `SourceObjectOperationFacts`, the timed-model value types, `TemporalClockSelection`; the caller-owned `UseEmissionBudget` carrier retained by `CheckedPackage` (its source check, charge and emission operations stay in the writer); the new `PackageProvision` and `ClosureProvision` (below); the limit types `EmitLimits`, `V2ReadLimits`, `NativeJoinLimits`; `ObligationIdentity` and its wire form; `native_row`, `number`, `term_scan` | 2,700 today, about 6,000 after the moves |
| 1 | `fsl-package-read` | The I2 reader and admission (`checked_v2`, `package_admission`), the byte-only round-trip reads (`read_import_view`, `read_evaluation_emission`, `supply_closure`, `AdmittedPackages`), the package-route views (`bare*`, `checked_views`, `protocol_view`, `reader_protocol_projection`, `analysis_view`, `evaluation_view`, `composition_*`, `refinement_view`, `occurrence_source`, `protocol_*`), `equality_file`, `source_model_read`, `reference_catalog`, the read half of `verification_plan` | about 53,500 |
| 2 | `fsl-package-write` | The emitter (`emit.rs`, `emit/`), the emitting half of `analysis_emission`, `source_supply`, `link_with` and `source_emission_operation` as free functions taking `&CheckedPackage` where applicable, the emit half of `verification_plan`, `read_evaluation_package` (emit, then read), and `provide_closure`, which emits the closure libraries a root did not link | about 28,000 |
| top | `fsl-package` | Target facade: re-exports only | under 100 |

The one remaining dependency between the writer and the reader points from
the writer to the reader: `read_evaluation_package` and
`emit_monitor_plan_over` read bytes the writer has just written. The reader
never names the writer.

`read_import_view` and the other round-trip reads go to the reader, not the
writer, because the checker must reach them. Today `ClosureReader`
(`checked_v2.rs:1816`) emits any closure library its root did not link
(`:1838`). That emission is split off: the writer's `provide_closure` returns a
`ClosureProvision` (the emission record of each closure library), and the
reader's `read_import_view` takes the root emission and that provision and
emits nothing. Its `EmitLimits` parameter goes; its read limits stay.

`AdmittedPackageRead` stays in the reader. It holds the `Emission` record from
the base, not the writer's process types, so `analysis_view`,
`evaluation_view` and `reference_catalog` keep reading it.

`fsl-package-base` owns the `UseEmissionBudget` carrier because `CheckedPackage`
retains it as data; its source-check, charging and emission operations remain
in `fsl-package-write`. A later change may lift writer state out of the base,
but this extraction does not.

All three crates depend on `fsl-semantics` and `filament-contract-model` as
layer 4 does today. `filament-contract-model` stays behind the `std` feature,
so the `no_std` build of `fsl-package-base` covers only `CheckedPackage` and
the other types that do not name the wire; the emission records, refusal
records, provisions and wire limits are `std`-only, as they are today. The
reader and writer require `std`.

### Artifact lifetimes across emission, strict read and replay

This design keeps the existing crate ranks and admission stages. It defines
the contract for the artifact lifetime change. The existing implementation
continues to be the reference until the parity and measurement controls in
[NFR-160](../non-functional/NFR-160-measure-artifact-owner-lifetimes.md) pass.

**Writer.** `fsl-package-write` resolves all counts, links, and canonical
order before publishing the affected sections. After those facts settle, it
streams rows already in canonical order into the existing canonical writer.
It buffers only groups whose order still needs to be resolved, retains their
original duplicate and tie rules, and releases each group and its sort
scratch after its last use. It keeps the original emission work and output
checks, first refusal and attempted count. The final byte sequence, source
maps, sidecars, and evidence stay available through the existing emission
owner. A refused or stopped emission publishes no partial package.

**Strict read.** `fsl-package-base` holds immutable backing records for bytes,
validated text spans and source witnesses that the reader can share.
`fsl-package-read` builds its dense node ranges and text index during the
existing ordered admission. Each range or span is private to the instance
that validated it. Check range arithmetic, table bounds and text boundaries
before lending it. Canonical structural keys and occurrence roles and
ordinals remain the authorities at the wire and between owners. A dense
ordinal, a text offset or identical bytes from a second read cannot establish
ownership. Source witnesses still join to the exact admitted package and
dependency occurrence they describe, with the original regions and owner.
Share witness backing only after the existing source identity and provision
checks establish that both consumers can borrow that backing.
`filament-exact` links and the facts owned by `fsl-semantics-check` keep
their identities and semantics.

Strict read still validates every row, including unused rows, and reports
the original first denial. It retains verified immutable facts and releases
parse and index-building scratch once validation and publication complete.
Only consumer object materialization may wait for `evaluation_view`. The
view stays a separate fallible stage that borrows the existing read owner and
applies its own checks, ordered diagnostics and limits. Keep a source graph or
emission witness live for as long as an existing consumer still borrows it.
Sharing a validated immutable representation can avoid copies and end the
lifetime of an otherwise unused owner. It cannot sever an outstanding
source, admission, link, or evidence borrow.

**Replay.** The `fsl-replay-spine` request owner shares its immutable inputs
within the same request, including original bytes needed to replay or
authenticate an observation. It releases decoder and handoff scratch at the
last use. Request decoding and replay execution remain separately measured
operations. The reader owns reusable clause-root metadata, keyed by the
exact admitted read owner and complete checked occurrence (structural node
key, role, and ordinal). A successful entry may retain the resolved root,
`over` key and ordered capture-parameter identities. Any view or selection
context used to derive an entry must still match on lookup. Replacing the
owner expires all its entries, including entries for an identical second
read. Reject foreign handles through the existing owner check. Entries never
establish re-admission, trace authentication or a result. The caller still
checks the step's clocks, capture bindings, sources and trace, including on
a hit. The independent checker reconstructs its own authority from the
canonical original evidence, without a producer's offsets, lookup cache,
truths or decisions.

**Bounds and release.** Retained bytes have one physical owner under the
existing storage ledgers. Reserve for actual allocations before growth,
including spare capacity and overlapping old and new buffers. Keep the
existing caller bounds and storage allowance authoritative. Apply the
reference route's deterministic admission checks, with their original
order, attempted counts and loci, even when sharing avoids the allocation
that formerly accompanied a check. Check the same caller's live allowance
at each such point, with the same charge and release ordering. These
logical admission checks need no allocation of discarded scratch. Report
the contractual accounting fields unchanged and measure actual live bytes,
allocation requests and RSS separately. If an actual allocation fails after
admission, return the existing typed allocator stop at that allocation.

A clause-root metadata hit is subject to the same deterministic checks as
a cold lookup, including the storage checks for resolving the root and its
ordered capture parameters. The lookup applies those checks under the
current caller's allowance and polls its cancellation at the original check
points before returning the metadata. A denied hit leaves the existing
entry intact. Cache publication happens only after complete validation under
the current bounds. A refusal or cancellation releases unfinished scratch
and leaves no new entry visible to a consumer. Drop backing allocations
and associated leases at the last authorized use. Sharing is confined to
one owner and request. There is no cross-request interner.

**Transport.** Canonical package and public replay formats are unchanged.
Measure the private benchmark worker's request file, decode and replay
separately from shipped bytes. Consider a framed attachment only when
measured repeated worker JSON expansion warrants it under NFR-160. Such an
attachment provisions the same immutable bytes to the same request
admission and checker. It establishes no independent authority.

### FR-1051 classes

| Crate | Class | Row |
| --- | --- | --- |
| `fsl-package-base` | trusted base | B-1, whole crate (`fsl_package_base`) |
| `fsl-package-read` | trusted base | B-1, whole crate (`fsl_package_read`) |
| `fsl-package-write` | producer | the producer-crate row; checker code may not name it |
| `fsl-package` (facade) | producer | leaves B-1, because it re-exports the writer; checker code names the two trusted crates instead |

The B-1 row and the "Trusted-base crates" and "Producer code" rows of FR-1051
change in each extraction pull request that creates the crate, with the
`trusted_base/data.rs` entry, as ADR-040, ADR-041 and ADR-042 do for theirs.
`arch-lint trusted-base` already fails on a workspace crate in no class.

### Criteria for placing an item

ADR-039's four criteria apply unchanged. In addition:

1. A type both sides exchange is a record and goes to the base with its
   fields. Its methods go with it only if they read fields; a method that
   computes a wire fact goes to the side that calls it.
2. A wire fact the reader and writer both compute (for example the body-walk
   node set, `is_walk_node`) is not shared between them. The reader takes it
   from Contract IR (ADR-044); the writer keeps its own producer
   implementation.
3. Code that takes an in-process `CheckedPackage` and only reads it belongs to
   the reader. Code that writes bytes, or emits to read back, belongs to the
   writer.

### Direct package-split consumer edges

These direct edges keep their Cargo dependency kinds and serve the named
consumers:

| Cargo edge | Kind and scope | Rationale |
| --- | --- | --- |
| `fsl-bench` -> `fsl-package-base` | normal | Benchmarks construct and consume the base-owned `PackageProvision` data. |
| `fsl-package-base` -> `fsl-forms` | dev only | Base unit tests construct form records; production base code does not depend on forms. |
| `fsl-package-base` -> `filament-specification-qualification` | dev only | Base tests read the published qualification fixture. |
| `fsl-package-read` -> `fsl-cst`, `fsl-forms`, `fsl-model-intake` | dev only | Reader export tests parse fixture input, construct form records, and build package inputs. |
| `fsl-package-read` -> `filament-specification-qualification` | optional normal under `test-support`, and dev | The feature-gated reader fixture helper reads the published model; dev tests also consume that fixture. |
| `fsl-package-read` -> `tempfile` | optional normal under `test-support`, and dev | The feature-gated filesystem fixture helper and reader filesystem tests need temporary files. |
| `fsl-eval` -> `fsl-package-read` | normal | Evaluation selects a source-operation clause from the in-memory `CheckedPackage` through the read-owned source-operation selector. |
| `fsl-qualification` -> `fsl-package-base` | normal | Qualification reads package data owned by the base crate. |

The optional normal edges are activated only by `test-support`; they do not
authorize production paths to the fixture or filesystem helpers. The dev
edges remain test-only. The architecture policy records the optional normal
edges in its exact-normal set so the declaration guard continues to check
them even when the feature is disabled in a default build.

### The independent checker

The rank-2 crate of ADR-039 (`fsl-replay-certificate-check`) depends on
`fsl-package-read` and `fsl-package-base`, never on `fsl-package-write` or the
facade. Every site in the Context table is cut before the writer is extracted:

1. **The builder supplies the bytes.** The producer code that builds a check
   request or certified item, which already depends on the writer, emits the
   package under the same temporal clock selections, `Cancel` and
   `EmitLimits` the checker uses today and passes the result:
   - for the source route of `over_for_run` and of `confirms_state_graph` /
     `confirms_hyper`, a `PackageProvision`: the `AnalysisEmission` value
     (`Complete` emission record, `GraphOnly` graph, or `Refused` refusal
     record) and the `ClosureProvision` of its dependencies.
     `SubjectPackage::Source` and the `read_back` inputs carry it in place of
     `EmitLimits`;
   - for a zone refinement, the abstract package's `EmittedPackage`, or the
     `EmitRefusal` the emitter gave, in the certified item in place of
     `abstract_package: &CheckedPackage` (`zone_certificate.rs:622`), plus
     that emission's `RawSourceRef`. The ordinary writer derives this from
     `SourceCheckedGraph::source()`, but the lock serializes all unit sources
     as a sorted set and does not preserve which one was the graph's primary
     source. Thus `lock.sources.first()` is not equivalent for a multi-unit
     package; it is only the rule for `emit_timed_models`. The producer passes
     the original identity so reader diagnostics retain the same locus. This
     field is used only for diagnostic loci. It does not affect a verdict,
     certificate bytes, item or certificate identity comparisons, or strict
     package admission. After admission, a separate boundary guard requires
     the identity to occur in both the admitted lock and source map. If the
     package contains multiple valid unit identities, choosing among them
     remains a producer choice for diagnostic attribution.

   `emit_owned_for_analysis` leaves checker code.
2. **The checker reads with base and read only.** It calls the reader's
   `read_import_view` over the provision and matches the `AnalysisEmission`
   arms exactly as `identity.rs:231` to `:240` and `reading.rs:64` to `:87`
   do now. The same arms give the same `ClauseRootRefusal::Cancelled` and
   `ClauseRootRefusal::Package` values, and `ZoneCertificateRefusal::Package`
   keeps its `EmitRefusal`, so verdicts, codes and causes do not change.
3. **The bytes are admitted evidence under FR-1051.** "No producer objects"
   already admits "the checked package or byte provision". The FR-1051 change
   names `PackageProvision`, `ClosureProvision` and `EmittedPackage` as byte
   provisions. They carry canonical bytes, `CheckedPackageEvidence`, the
   emission's rows and the emitter's refusal record. They are plain data with
   no behaviour, and the checker admits the bytes through Contract IR's strict
   reader before it uses them, as it does today.
4. **The provision is bound to the package judged.** The checker compares
   the emitted package name with its checked package, derives the root
   `RawSourceRef` from its own checked package, and gives both to the strict
   reader. The reader binds that source identity against the admitted source
   map before returning a view; mismatch is a typed refusal. Checker code
   does not consume the producer's `Emission` or trust its artifact identity.
   For the zone refinement, the package bytes do not distinguish the primary
   source that the writer used for reader diagnostics: the lock carries the
   set of checked unit sources, while the writer's `Emission.artifact_identity`
   is `SourceCheckedGraph::source()`. The producer therefore carries that one
   plain-data identity beside the bytes. The checker verifies it is present
   in both the admitted lock and admitted source map; other entries may name
   the package's other source units. Eliminating this residual producer
   choice requires a primary-source marker in the wire and is outside this
   restructure; a wire revision that adds that marker is the follow-up.
5. **The abstract model's join rows are plain evidence.** A zone refinement
   also carries `AbstractModelJoinSupply`, containing only the emitted
   identity and equality rows needed to link the source identities
   to the admitted abstract package. The native joins check node references,
   owners, forms and occurrences. The checker checks the row counts and
   refuses missing or failed joins before opening either model. This rule
   is local to refinement. Slot calls keep their deferred refusals.

   Each admitted operation anchor on a source object needs its own row.
   The member and operation facts must line up with the object rows. A
   declared effect rules out a query. An empty frame alone cannot prove
   that an operation returns a result. Two matching rows can therefore
   agree on a wrong query flag where the package lacks that information.
   The checker still takes the operation from its own checked source.

   The bytes cannot prove which source operation supplied the rows. For
   example, changing a model declaration’s `original_identity` fails its
   join, but swapping two valid source `record_key` values can succeed.
   A bare world built from those rows associates each name with the other
   record’s key. A consumer relying on that mapping could accept a claim
   about the wrong record. The refinement checker can accept the swapped
   evidence. Once the two admitted packages and refinement nodes match,
   it opens both models from its own checked source. Thus the swap cannot
   substitute a declaration in the system it checks. This also preserves
   the untimed model’s attributes when a mixed package projects only the
   timed side. The diagnostic-source choice above is independent of this
   limitation. A future wire format could carry the associations needed
   to derive both joins from the bytes.

To agree on QSL-4425 before the rank-2 extraction:

- which call sites build the provision; these are the callers of the checker
  entries that reach the five sites;
- the FR-1051 wording for the three provision types;
- the `GraphOnly` arm. `EmissionGraph` is a data record (a `WireGraph` and
  identity rows) that only converts result identities. The strict reader
  does not admit it, so FR-1051 must name it as allowed plain data, or the
  builder must refuse instead of passing it;
- the binding check and the cause of its refusal;
- removing the `EmitLimits` fields from the checker subjects
  (`certificate/subject.rs:68`, `probability_certificate/subject.rs:57`) once
  they are unused.

`TemporalClockSelection` stays in checker signatures: it is a base type, the
checker's own subject binding.

### The v1 and v2 names

- `protocol_artifact_v1` and `protocol_artifact_v2` are deleted with their
  tests, and FR-513-AC-16 and AC-17 are retired in the same pull request. No
  producer, reader or consumer uses them.
- The module `checked_v2` becomes `read` in `fsl-package-read`, and its
  submodules keep their names. The `v2` named the only wire version FSL reads.
- Public type names that carry `V2` (`V2ReadLimits`, `V2ReadRefusal`,
  `CheckedPackageV2` from Contract IR) keep them. This record proposes no
  rename of public names, and none is scheduled.

### Entry points to fold (scope of QSL-4390)

`fsl-package-write` has one public emit entry point taking a request:
`emit(package, &EmitRequest)`, with members `limits`, `temporal_selections`,
`cancel`, `purpose` (`Package`, `Analysis`, `Dependency { linked }`),
`regions` and `protocol_results`. Folded into it:
`emit_checked`, `emit_checked_with_cancel`,
`emit_checked_with_temporal_selections`,
`emit_checked_with_temporal_selections_and_cancel`,
`emit_checked_for_analysis`, `emit_checked_for_analysis_with_cancel`,
`emit_checked_with_protocol_results`,
`emit_checked_with_protocol_results_and_temporal_selections_and_cancel`,
`emit_linked_dependency`,
`emit_dependency_with_temporal_selections_and_cancel`, `emit_package`,
`emit_package_with_temporal_selections`, and the 11 `emit*` methods of
`SourceEmissionOperation`. The test-only variants (`*_for_fixture`,
`*_with_probe`, `*_with_fault`) become `test-support` members of the request,
not functions. `emit_timed_models` and `emit_monitor_plan_over` take a
different input and stay separate.

`fsl-command`: `run`, `run_with_overrides`, `run_with_limits`,
`run_with_limits_and_overrides`, `run_with_plan_fault`, `run_with_providers`,
`run_with_providers_and_limits_and_overrides` and
`run_with_execution_backend_and_providers_and_limits_and_overrides` fold into
`run(&RunRequest)`; `compile`, `compile_outcome`, `compile_with_overrides`,
`compile_outcome_with_overrides`, `compile_outcome_with_limits_and_overrides`
and `compile_outcome_with_probe` into `compile(&CompileRequest)`;
`prepare_run` and `prepare_run_with_overrides` into `prepare_run(&RunRequest)`.
`export_with_limits_and_overrides` becomes a `RunRequest` member. Callers to
change are in filament-driver (17 files) and xtask (35 files).

Callers of the emit fold outside the workspace: filament-integration,
filament-contract-codegen and Contract IR's producer conformance lane.
filament-contract-codegen pins FSL at `b60f2eba5c`, so the fold needs a
codegen pin move. On codegen main `6bdb1b07` I found one call, to
`emit_checked_with_temporal_selections`, in test code
(`src/routed/contract_package_tests.rs:3867`); the independent review counted
9 `emit_checked` calls, which that search did not reproduce.

### fsl-command keeps the edge

`fsl-command` is the edge of the FSL toolchain: it decodes request files,
calls the stages, and renders outcomes. QSL-4427 makes it the only owner of
request decoding and outcome rendering. It keeps:

- orchestration (13,600 lines), the handoff writer (4,300) and the generate,
  analyze and plan lifecycles (7,400);
- request decoding and result wire records (5,800), and output rendering
  (2,200), as two modules, `request` and `render`, beside orchestration;
- `CommandLimits`, which composes the engines' own limit types into one
  caller-limit object. The engine limit types stay with their engines
  (QSL-4418).

Per module, decided from what each module names (text search of production
code). An adapter that names analysis document, engine or settlement types
goes to `fsl-analyze` at ADR-040's adapter rank A3; a module that only drives
the command's own pipeline is orchestration and stays.

| Module | Lines | Evidence | Home |
| --- | --- | --- | --- |
| `command/export*` | 15,100 | names `fsl_analyze::analyze`, `fsl_replay`, `fsl_package`, `fsl_eval`, `olean_export` and runs sandboxed tools | new crate `fsl-export`, a producer crate (FR-1051) at the command layer: above `fsl-analyze` (A3), which it calls, and below `fsl-command`, which calls it |
| `command/synthesis.rs` | 1,611 | FR-754 value synthesis. It runs each candidate through the command's own pipeline (`package_run::admit`, `settle`, `output`, `plan_request`) and names no engine, analyze or settlement type | stays (orchestration) |
| `command/plan_synthesis.rs` | 1,120 | admits a `ModelSystem` (`fsl_eval::simulation::model`), calls `fsl_analyze::plan_search::search` (6) and `fsl_analyze::analyze` (2) | `fsl-analyze` (A3), as the plan adapter; decoding the `plan_request` member and rendering stay in `fsl-command` |
| `command/hybrid_plan_synthesis.rs` | 1,851 | derives hybrid models and admits candidates (`admit_compiled_candidate`, `provider_validates_final_mode_candidate`), calls `fsl_analyze::plan_search` (4); 12 references to `plan_request` and the `settle` glue | the derivation and candidate admission go to `fsl-analyze` (A3) with the plan adapter; request reading and settlement glue stay |
| `command/transfer.rs` | 1,079 | names `fsl_analyze::analyze::document` (4) and replay settlement (`fsl_replay::planner::settle_transfer`), decides premises (`step_for_step_fact`, `fairness_implies`) | `fsl-analyze` (A3), as the transfer adapter |
| `command/tl.rs` | 1,832 | adapts a checked native clause to `tl-syntax` and cross-evaluates with `tl-mltl` beside the independent `fsl_eval::temporal` reading; current command placement has TL edges in both `fsl-command` and `fsl-analyze` | `fsl-analyze` (A3), as the TL production/comparison adapter, with `tl-syntax` and `tl-mltl`; `fsl-command` retains request orchestration and delegates |
| `command/tl/package_observed.rs` | 311 | 17 references to `crate::command`; runs spine valuations | stays (orchestration) |
| `command/flow.rs` | 1,318 | facts-to-model lowering (`validate_report` to `rule_tuples`) names no analyze type; `analyze_flow_report` and `run_generated` run the generated source through `native-analyze/1` | the lowering goes to `fsl-model-intake`; the run stays |
| `replay_request.rs` | 1,090 | the replay request decoder | stays, the one replay decoder; QSL-4427 deletes the `fsl-replay` copies |
| `unique_json.rs` | 293 | no workspace dependency; xtask calls it from 34 files | `fsl-foundation`, the one strict JSON intake |
| `emit_checked_v2.rs` | 805 | compile inputs used by `checked_handoff` and `command.rs`, and a CLI shim | stays, renamed `package_inputs` |

The adapters add about 6,000 lines to `fsl-analyze`, whose A3 total ADR-040
estimates at 94,800; the result stays near ADR-039's 100,000-line target and
is re-measured in the move.

The `fsl-inspect` edge stays: ADR-011 ratifies it for `CATALOG_PAIRS` and
`render_sources`, and moving both out would only move the same edge to
another crate.

After the moves `fsl-command` holds about 38,000 production lines and drops
`olean-export`, `tl-syntax`, `tl-mltl` and the unused `filament-mltl` from its
normal dependencies.

### Order of extraction pull requests

Across the refinement records the order is: QSL-4377, QSL-4412, the
fsl-semantics cuts (QSL-4438, ADR-041), then the fsl-eval kernel cuts
(QSL-4439, ADR-042). The fsl-package inversions (QSL-4441) do not depend on
those, but follow ADR-039's stop rule: a cut that needs a file another open
pull request changes waits for that pull request. For example,
`fsl-package/src/protocol_occurrence.rs` is also edited by ADR-045 wave 2.

Each step is one pull request with its guard, in filament-spec-language
unless named.

1. Package-split map and guard (QSL-4441):
   `spec/architecture/package-split.toml` maps every top-level module of
   `fsl-package` to its planned crate, and `arch-lint crate-split
   spec/architecture/package-split.toml` (QSL-4435) counts references across
   the planned boundaries, with a ratchet at 49. No code moves.
2. ADR-044's Contract IR step (QSL-4444): Contract IR makes the body-walk
   accessor public and adds `as_wire`/`from_wire` on `CheckedOccurrenceRole`,
   releases, and FSL moves its pin. Then ADR-044's FSL step switches the
   readers to the accessor and deletes `wire_form.rs`, so `wire_form.rs` never
   moves into a new crate.
3. Inversions in place (QSL-4441): move the shared records into a `base`
   module, the emitting half of the round trip and the emission methods of
   `CheckedPackage` into the writer modules, split `ClosureReader` into
   `provide_closure` and the byte-only `read_import_view`, split
   `verification_plan`; the ratchet reaches 0. Delete `protocol_artifact_v1`
   and `_v2` and retire FR-513-AC-16 and AC-17. This step comes after step 2
   because one counted reference, `reader_protocol_projection.rs:4033` to
   `emit::body_locations::is_walk_node`, only goes to 0 when the reader calls
   Contract IR's accessor (criterion 2).
4. Checker cut (QSL-4425, agreed there): the builders supply the provisions,
   and checker code stops naming the writer.
5. Extract `fsl-package-base`, then `fsl-package-read`, then
   `fsl-package-write` (QSL-4442), one pull request each, with their
   `layering.toml` rows, FR-1051 class rows and a root-surface file for the
   facade. Consumers do not change. The writer extraction comes after step 4.
   In the base-carriers PR, `CheckedPackage` stays in `fsl-package`; it moves to
   base with writer extraction after the checker cut, when writer calls are repointed.
   Until then, `checked.rs` is mapped with the staged writer owner and the package-split
   plan temporarily carries 10 reader-to-`CheckedPackage` upward references; that ratchet
   returns to zero when `CheckedPackage` moves with the writer cut.
6. Entry-point folding in QSL-4390, with the codegen pin move.
7. `fsl-command` (QSL-4443): `unique_json`, then `fsl-export`, then the
   adapter moves to `fsl-analyze` after its own ADR-040 extraction, then the
   flow lowering.
8. Consumers that only read move from the facade to `fsl-package-read`
   (QSL-4428), the checker first.

### Guards

| Boundary | Guard |
| --- | --- |
| Reader does not name writer | Cargo: `fsl-package-read` has no dependency on `fsl-package-write`. Before extraction: `arch-lint crate-split spec/architecture/package-split.toml` (QSL-4435), whose ratchet only falls |
| Checker reads without the writer | `layering.toml` row for `fsl-replay-certificate-check` lists `fsl-package-read` and `fsl-package-base` and not `fsl-package-write` or `fsl-package`; `arch-lint layering` refuses the edge. FR-1051 classes the writer and the facade producer, so `arch-lint trusted-base` refuses a checker reference to them |
| Facade adds nothing | `fsl-package/src/lib.rs` holds only `pub use` lines; `package-root-surface.txt` lists every public path and does not change during the split |
| One emit entry point | the public-surface ratchet (QSL-4430) counts public `emit*` functions in `fsl-package-write`; the count only falls, to 3 |
| fsl-command stays the edge | its `layering.toml` row drops `olean-export`, `filament-mltl` and the TL crates from normal dependencies as the moves land; the size ratchet (QSL-4399) holds `command.rs` and the crate total at their new values |
| One strict JSON reader | an arch-lint rule refuses `serde_json::from_slice` on request files outside `fsl_foundation::unique_json` |

## Consequences

- The independent checker can be built without the emitter, and a change to
  the emitter no longer rebuilds the readers.
- Consumers see no change in the extraction steps; they keep `fsl_package`
  paths through the facade until QSL-4428 moves them.
- Every wire fact that both sides compute has a reader copy in Contract IR and
  a producer copy in the writer, and nowhere else (ADR-044).
- The checker's source route takes the emitted bytes from its caller and no
  longer runs the emitter; FR-1051 names the provisions as evidence.
- `fsl-command` loses about 22,000 lines and four external dependencies.

## Alternatives Considered

- Two crates, reader and writer, with the shared records in the reader.
  Rejected: the writer would then depend on the reader for its own output type,
  and the checker would still pull in a crate the writer is designed around.
- Put the whole round trip, emission included, in the reader. Rejected: the
  reader would then depend on the writer. Only the byte-only reads go to the
  reader.
- Keep the checker's re-emission and leave the writer in the checker's
  trusted base. Rejected: the checker would then depend on the producer crate
  it checks.
- Move the adapters (plan, transfer, TL lowering) to engine crates.
  Rejected: they name analysis documents and settlement types, which ADR-040
  bars from engine crates.
- Move `AdmittedPackageRead` to the writer. Rejected: three reader views name
  it; holding the `Emission` record from the base keeps them in the reader.
- Share `is_walk_node` and the other walk rules between the emitter and the
  readers. Rejected: producer and checker share no decision code (ADR-026
  CF-6, ADR-028 CE-7, FR-1051); ADR-044 gives the reader side to Contract IR.
- Keep `protocol_artifact_v1` and `_v2` as a vocabulary "for later". Rejected:
  nothing uses them, and keeping an unused versioned API is a compatibility
  layer.
- Split `fsl-command` into request, render and run crates. Rejected: QSL-4427
  makes decoding and rendering the edge's job, and the edge is one crate. The
  crate shrinks by moving out what is not the edge.
- Split `emit.rs` by size first. Rejected: splits follow ownership; the
  file's internal split follows the crate split and QSL-4390.

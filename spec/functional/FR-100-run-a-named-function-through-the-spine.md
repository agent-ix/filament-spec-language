---
id: FR-100
title: "Run a named function of a 1-draft program through the spine"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-014
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-026
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-027
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-027
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-098
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-099
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-001
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-038
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-096
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-279
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-285
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-287
    type: references
  - target: "ix://agent-ix/filament-specification/FR-301"
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-084
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-089
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-395
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-301
    type: depends_on
  - target: ix://agent-ix/filament-specification/interface_005
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-640
    type: references
---
# FR-100: Run a named function of a 1-draft program through the spine

## Description

When a caller hands FSL's library operation `command` (FR-287) a native-run/1
request file, the run command shall route the program source by the edition its header
declares, as compile does
([FR-027](FR-027-export-compiled-native-package.md)). A `1-draft` source
compiles through the spine (S1 to S4) and the command calls the one
function the request names through S6a (`CheckedPackage::call`), with the
arguments the request supplies. If the request selects a package, the command
verifies and executes it as the spine's `filament.checked-package/v2` artifact
under FR-027 without falling back to source compilation;
otherwise it compiles the source through the spine. This is ADR-011 §5's spine
`run`. Every
other declared edition, `0-draft` included, is one no runner reads, and the
command refuses it with `unknown_edition`. A source that does not open with a
`language "ix:native" edition` header goes to the spine, whose S1 refuses
it.

The spine run entry is `fsl_replay::spine::run`. It takes the caller's
`&Cancel` (ADR-029). A cancel observed at any stage, S1 to S4 or during the
S6a call, returns `RunRefusal::Cancelled` with the handle's cause
(`Requested` or `Deadline`), category incomplete, exit 22; it is never a
fault (FR-100-AC-12). It compiles the source with
the FR-278 composition, selects the function by name lookup in the
compiled package, binds the arguments, calls the function and returns the
call's outcome. The root crate reaches it through `fsl_replay` and names
`fsl-eval` in none of its dependency tables (TC-390).

A driver that needs the requirement items of the function it ran uses
FR-395's `run_with_requirements`, which runs the call as this entry does and
returns the same package id and outcome with the identities of the selected
function's items. `run` keeps the signature and result stated here.

The request handling is the FSL library operation `command`, which the
driver's `quire run` reaches (FR-287). A `1-draft` native-run/1 request is
the command encoding of the `execute` operation with a function selection
(FR-279). Every exit status this requirement states is FR-285's exit code of
the outcome's ADR-013 O-16 category. `command` returns a typed outcome that
carries the result document, the refusal envelope or neither, and writes
nothing to the process streams. These are the in-process native products;
the driver writes FR-286's machine outcome document as FR-287 specifies.

The request-file owner is the non-core `fsl_command::command` module
([ADR-011](../decisions/ADR-011-stage-dag-and-dependency-architecture.md)
§6.1). Its existing `run` entry retains the library
result and native-document behavior specified here. The driver instead
uses the typed preparation boundary below and renders FR-286's
`filament-outcome/1`; FR-286 explicitly replaces the native result document
for the driver's verbs.

A `1-draft` run request, of a function or of a clause, MAY carry FR-640's
`clocks` member; the source compile of the run applies it exactly as
native-compile/1 does, and a request that selects a checked package refuses it
(FR-640). Every step of the run that re-emits the package uses the same
selections.

### Request-file preparation for the driver

`prepare_run(path: &std::path::Path, limits: RunLimits)` returns
`Result<PreparedRun, Box<RunError>>` from the same module. Its variants are
`PreparedRun::Function(PreparedFunctionRun)` and
`PreparedRun::Clause(Box<fsl_replay::spine::ClauseRunRequest>)`; the owned
indirection bounds the enum's stack size without changing the clause request.
`PreparedFunctionRun::into_input(self) -> FunctionRunInput` exposes these
owned typed members:

| Member | Carrier |
| --- | --- |
| `source` | `fsl_foundation::Source`, with its offered labels, path and admitted bytes |
| `package_name` | `String`, selected by the command from the authored identity as before |
| `packages` | `fsl_model_intake::ModelPackageInput` |
| `dependencies` | `fsl_replay::spine::DependencyInput` |
| `call` | `fsl_replay::spine::Call`, retaining function selection, arguments and bounds |

The preparation operation SHALL reuse the existing closed request decoder
and bounded intake, retaining relative-path resolution, source identity,
selected-file and byte ceilings, domain packages, libraries and call
values. It SHALL perform no compiler, evaluator, engine or provider call.
The existing in-process `run` operations SHALL share this preparation
rather than keeping another request decoder or intake path.

The driver passes the prepared values to its existing execution and
configured-provider pipeline. Engine selection, provider configuration,
signal handling, cancellation and object environment remain the driver's
responsibility. The preparation API adds no execution callback or backend
selector. Completed and refused runs are rendered with the existing
producer-owned FR-286 outcome constructors, not by reading the native
result's JSON or rebuilding an outcome in the CLI.

## Inputs

### Typed public call

The public Rust call contract SHALL use these existing shared carriers:

| Boundary member | Carrier and meaning |
| --- | --- |
| `CallArgument.parameter` | The declared parameter name, as before |
| `CallArgument.value` | `filament_exact::Value`, replacing `i64`; this entry admits a value of every declared parameter type that has an FSpec FR-181 form, and Population arguments (FR-650) |
| `Call.bounds` | The caller's value, search, live-frame, storage and deadline bounds |
| `run` object context | An explicit borrowed `&fsl_semantics::model::object_environment::ObjectEnvironment`, immediately before the existing `&Cancel` argument; the other run inputs retain their roles |
| Completed Reference | `CallValue::Reference(filament_exact::ObjectReference)` in the existing `CallOutcome::Completed` arm |

The existing `Result<(PackageId, CallOutcome), Box<RunRefusal>>` return
type SHALL remain the facade's return type. If actual model-context
admission refuses, then `RunRefusal` SHALL carry
`Admission { position: usize, refusal: fsl_semantics::model::normalize::ModelRefusal }`;
its code/category are the original refusal's, its stage is `call`, and its
typed cause/payload are retained. If a call argument is dangling, then
`RunRefusal` SHALL carry
`DanglingReference { position: usize }`, stage `call`, code
`dangling_reference`, cause `absent-target-in-complete-population`, category
refusal. These are typed facade refusal arms; no fsl_eval or private helper
type is exposed. Existing `WrongValueKind`, binding, compile, cancellation
and fault variants retain their behavior. An earlier failure in external
model/population/object admission remains that operation's failure and
does not manufacture a `run` result.

For call-context correspondence, the Admission arm carries the actual
owning `ForeignModelSelection`, `ForeignType` or `ForeignUniverse` refusal,
not a synthesized cause selected from a failed Boolean check. Other
model-admission failures remain the originating admission operation's
outcomes. The command projections below are closed per cause; they do not
add a request shape. `ModelRefusal` itself has no locus member, so these
three projections add no fabricated location. An earlier located
constructor/reader/admission failure retains its location in its own
operation; a lookup refusal arising during evaluation retains FR-096's
actual lookup locus instead of becoming one of these call-stage errors.

This is a replacement of the existing public signature, not an additional
entry. Population arguments carry only `Value::Population(PopulationId)`;
FR-084 admission produces the binding and FR-089 records its identity in
the borrowed context. Reference arguments carry
`Value::Reference(ObjectReference)` with the original universe,
most-specific effective type and object identity. The facade SHALL NOT
mint either identity, copy an environment, construct a trusted effective
view, or expose an evaluator API.

The context's object closure SHALL come from actual model-aware admission
against the selected model and checked type environment. Its population
bindings SHALL come from `admit_binding` or `admit_invocation` against the
actual normalized selected domain package. Registration uses each binding's
own `population_id`; an unequal binding collision retains the existing
`PopulationConflict` failure. A caller declaration that these inputs are
trusted is insufficient. The call boundary SHALL check correspondence to
the compiled model selections, registered population, declared maximum,
declared object type and actual universe before evaluation, including when
the function never reads an argument. It SHALL retain each owning typed
admission failure, its cause and available fields/locus.

Object-world closure and query population membership are different scopes.
A Reference argument must resolve in the admitted object world; it need
not belong to the selected query population. A real object outside that
population reaches `lookup` and its absence mode. An unresolved object
refuses admission as `dangling_reference` /
`absent-target-in-complete-population`, with its declared parameter position,
rather than as a lookup absence or an internal fault. An unregistered
PopulationId or mismatched declared maximum retains `WrongValueKind` and
its position under FR-089. Wrong-kind input retains the same refusal;
foreign model/universe input retains the owning `foreign_reference` cause
and actual expected/supplied identities. Malformed identities retain their
own construction/reader refusal before a typed value can be supplied.
`with_unresolved_references` SHALL NOT admit a model call here.

An evaluation lookup refusal retains FR-090's unchanged
`ModelRefusal::catalog_code()` and catalog cause. FR-301's `StateModel`
attribution identifies the owning family inside the enclosing result; it does
not add a `state-model` prefix to the catalog code. TC-792 asserts both the
family attribution and the unchanged `invalid_runtime_input` /
`absent-key` spelling.

The input guard SHALL NOT reinterpret other Value variants as one of these
four admitted kinds. Binding-name checks run in full before value checks,
in the existing order: unknown/duplicate arguments, missing parameters,
then admission in declared parameter order. For each parameter the call
boundary SHALL check, in order: value shape, actual selected-model/universe
correspondence, selected-model type conformance, then complete-object-world
resolution. If a check fails, then the boundary SHALL stop admission with
its owning typed cause and SHALL NOT evaluate. Population handle resolution and declared-maximum
checks retain FR-089's `WrongValueKind` guard: an unregistered handle
provides no binding on which to perform model correspondence. A registered
binding must have the parameter's declared maximum and belong to the
actual compiled model selection before it can be used. These checks apply
even to unused parameters and do not replace the lookup's later membership
and absence decision.

When admitting a declared `Reference<T>` parameter, the boundary SHALL
admit a supplied Reference with most-specific type `S` exactly when `S`
and `T` are admitted object
types in the actual selected-model type environment and `S` conforms to
`T`: equality or a declared supertype path from `S` to `T` (FSpec FR-151).
The boundary SHALL use the owning shared model-aware
`filament_semantic_value::declaration::TypeEnvironment::admits`/`conforms`
semantics on that real admitted environment, not a caller-asserted ancestry
graph. A genuine proper subtype is admitted without retagging, constructing
an upcast reference or changing any component of its most-specific identity
triple. An in-model unrelated type refuses `WrongValueKind` at that
parameter's position; equal shape does not establish conformance.

The kernel `filament_exact::ValueType::admits` still requires exact effective
type equality for Reference values. This amendment does not change that
kernel API or claim it admits proper subtypes. The existing native call
validator's use of that exact predicate for References must be adapted at
the model-aware call admission boundary, using the authoritative shared
types, not worked around by retagging a value or by a second evaluator.
If a Reference is both foreign-universe and nonconforming, then the actual
universe-correspondence refusal SHALL win before type conformance:
`foreign_reference` / `foreign-universe`, carrying its real required and
supplied bytes. A foreign model selection likewise retains its actual
`foreign-model-selection` cause before in-model conformance is considered.
Neither case becomes a generic type-equality or dangling refusal.

Integer assignments
`0` and `1` to Boolean parameters retain their canonical false/true meaning;
any other integer refuses. A typed Boolean binds a Boolean parameter
directly. Integer parameters retain exact integer/domain admission.

### File request encoding

The public native-run/1 argument encoding below is FR-650's canonical
command boundary, using FSpec FR-181's tagged values and FR-650's population
selection. FR-098's integer assignment belongs to the separate replay
reader and is not bare-integer shorthand for this command. The command's
reader converts each argument to the shared value
for the same public entry. A Reference or Population argument resolves in
the object world of the current snapshot `call.snapshot` names, admitted by
FR-106 and the owning model admission; the reader never mints a population
handle or an object identity. Typed TC-792 execution through this file
request uses the same public entry as the in-process call.

A native-run/1 request (FR-026's closed envelope and shared limits). For a
`1-draft` program the request carries:

- `program`: the program's source selection (file and the two [FR-001](FR-001-read-exact-source.md) labels, `document` and
  `formal_revision`). An ordinary function run carries no `clauses` or
  `extraction`. In FR-031's extraction mode, a clause-run request (FR-312)
  selects the original Markdown document and carries a closed `extraction`
  record and exactly one `clauses` binding; the request reader decodes these
  only when `fsl-replay` is built with `filament-extraction` (ADR-011 §7.3 X-4).
  A build without that feature refuses the `extraction` member as
  `invalid-request` at the request stage. The command owner, `fsl-command`,
  builds `fsl-replay` with `filament-extraction` in its default build, so the
  driver's `run` verb always reaches this mode ([FR-662](FR-662-check-every-native-fence-of-a-markdown-specification.md)).
- `package`: an optional closed selection of an existing `filament.checked-package/v2`
  artifact, in place of `program`: `{file}` or `{file, equality}`, a
  package file and optionally the path of its equality witness file
  (FR-1039), or `{directory}`, an FR-517 handoff directory. When present, FR-027's strict package reader
  admits and executes that package without fallback to source compilation,
  as FR-945 states for a `call` and FR-1039 for every run member; the
  package's `lock` and name rows stand in for the program header, its
  bindings and its names. A request needs exactly one of `program` and
  `package`.
- `sources`: optional, package-only caller source provisions for rendering,
  as [FR-1039](FR-1039-run-every-native-run-member-over-a-selected-checked-package.md)
  "Caller source provisions" specifies: an ordered array of the existing
  source selections, each with exactly `file`, `authority`, `identity`,
  `document` and `formal_revision`. This is a new run-request member,
  distinct from compiler program selections and `libraries`. A request
  carrying `program` and `sources`, even `sources: []`, SHALL refuse
  `invalid-request` at stage `request`, exit 20, naming `/request/sources`,
  before any selected file is opened. Source runs retain the sources
  admitted by their compilation.
- `models`: zero or more `{format, source}` entries, each a
  `semantic-ir/2.0.0` domain package document or a `native-model-unit/1`
  model unit compiled to its document (FR-710), read and handed to spine
  `compile` as FR-056's package input, exactly as FR-027 does for compile.
- `libraries`: zero or more `{identity, source}` objects, read and
  handed to spine `compile` as its dependency input, exactly as FR-027 does
  for compile ([FR-099](FR-099-compile-against-supplied-libraries.md),
  ADR-015 D-1).
- `extensions`: zero or more extension definition entries, the caller's
  definition catalog that every unit of the request selects extensions from
  ([FR-660](FR-660-supply-extension-definitions-through-the-request-extensions-member.md));
  a `native-compile/1` request carries the same member.
- `integer_division`: optional, the integer-division law name `euclidean`, `floor` or `truncating` for the program units, also admitted on each `libraries` object for that library, and refused beside `package`
  ([FR-767](FR-767-supply-the-integer-division-law-from-a-command-option-or-request-member.md));
  a `native-compile/1` request carries the same member.
- `call`: a closed object naming the call.
  - `function`: the called function's name, a string of one or more
    segments separated by `.`, the separator source paths use. Each segment
    is an identifier: an ASCII letter or `_`, then ASCII letters, digits or
    `_`.
  - `arguments`: an array of `{parameter, value}` objects, one per
    parameter, in any order. `parameter` is the parameter's declared name.
    `value` is an FSpec FR-181 tagged canonical value for the parameter's
    declared type, or FR-650's `{"population": P}` selection for a population
    parameter. Integers use `{"type":"integer","value":"<decimal>"}`
    at any magnitude; Booleans use `{"type":"boolean","value":true|false}`.
    Untagged native forms and bare integers refuse at this command boundary.
  - `snapshot`: optional, the file of one current
    `filament.state.snapshot/v1` document whose objects and populations are
    the call's object world (FR-650).
  - `relationships`: optional, the closed relationship-correlation selection
    specified by FR-1045. When present, it requires `snapshot`; FR-1045 owns
    its eight members and all nested wire forms.
  - `bounds`: optional, a closed object of the caller's limits for this run.
    Each member is a JSON integer from 0 to 18446744073709551615 and
    overrides only the default of the FR-255 setting it names:
    `integer_bits`, `decimal_digits`, `scale_expansion`, `text_input_bytes`,
    `text_scalars`, `normalized_scalars`, `unit_edges` and
    `value_occurrences` name the `value.*` settings; `builder_bytes` and
    `pending_bytes` name the `storage.*` settings; `live_occurrences` names
    `evaluation.live_occurrences`. A request that states the live-occurrence
    limit in both `bounds` and `evaluation` refuses `invalid-request`. A
    function call runs no search, so the object has no search member.
    Omitted limits use FR-255's finite defaults. A run cannot
    disable its inherited finite deadline unless it is explicitly trusted
    local execution; replay, independent checking and third-party package
    execution always retain a deadline.
  - `evaluation`: optional, a closed object whose one member is
    `live_occurrences`, a JSON integer from 0 to 18446744073709551615, the
    NFR-130 live-occurrence limit of the call's evaluation; omitted, it is
    the FR-255 default 1048576. It bounds the
    frames and argument values the evaluation holds at once, not work done.
  - `requirements`: optional, the closed object FR-960 gives, which asks the
    run to settle the requirement items of the call and names their backends;
    FR-961 settles them and FR-963 adds their members to this document.

## Outputs

### Typed result and outcome document

The public entry SHALL admit every declared result type that has an FSpec
FR-181 form, and a population-typed result (FR-650). A result type with no
such form refuses `unknown_required_feature`/`unsupported-feature` before a
call. A completed Reference SHALL retain the actual returned identity triple
in `CallValue::Reference`, without dereferencing or narrowing it.
An unexpected completed kind remains an internal invariant failure.

A completed value is serialized in FSpec FR-181's tagged canonical form,
as FR-650's "Canonical command boundary" specifies. A Reference is
`{"type":"reference","universe":U,"object_type":T,"identity":O}`:
`U` is the structural declaration node id of the actual universe's least
root type, `T` is the structural declaration node id of the returned object's
most-specific type, and `O` is the lowercase hexadecimal encoding of its
exact nonempty identity bytes. Each node id carries `package`, `path` and
`ordinal`; neither node id is a digest or hexadecimal identity string. No
population binding or object fields are serialized as a Reference result.

For a call that reaches S6a, `command`'s outcome carries one
`spine-run-result/1` JSON document as its result document and no refusal
envelope.

When FR-1045 relationship admission is selected, its typed `Incomplete` or
`Refused` result also carries one `spine-run-result/1` document even though
S6a is not reached. This is the specific pre-S6a result-document exception;
the document has no stage member. Request-shape, Producer-reader and
snapshot-reference refusals remain command-error envelopes as specified below.

`spine-run-result/1` is `command`'s result document for a `1-draft` run. The
outcome document of the `execute` operation is FR-286's `filament-outcome/1`,
whose `result` member carries the completed value, undefined reason or
exhausted limit or typed incomplete reasons this document's `outcome` member
carries. FR-286 preserves an incomplete `reasons` array unchanged. Its members are:

- `format`: `"spine-run-result/1"`.
- `source`: the program source as native-run-result/1 renders one: its two
  FR-001 labels, and its authored path.
- `function`: the `function` string of the request.
- `backend`: the execution backend that actually ran, beside `outcome`,
  encoded as `interpreter`, `jit` or `aot`. It is absent when evaluation was
  never entered. This metadata is not part of FR-286's outcome document.

The typed source-call API returns `CallExecution { backend:
Option<ExecutionBackendChoice>, outcome: CallOutcome }`. The execution boundary
sets `backend` only after entering the selected backend; a relationship-admission
result carries `None`. This metadata is retained through calls with requirement
items and by the command adapter. An evaluator-origin refusal still names the
engine that evaluated it; its outcome category alone never decides whether an
engine ran.
- `outcome`: exactly one of
  - `{"kind": "completed", "value": V}`, where `V` is the completed value
    in FSpec FR-181's tagged canonical form for the function's declared result type:
    `{"type":"boolean","value":true|false}`, `{"type":"integer","value":"<ASCII decimal>"}` (the
    integer written exactly in [FR-038](FR-038-encode-exact-protocol-numbers.md)'s
    integer spelling, at any magnitude), the Reference form above, or the
    form FR-650 gives every other kind;
  - `{"kind": "refused", ...}`, with the members the refusal table below
    states;
  - `{"kind": "undefined", "reason": "<reason>"}`;
  - `{"kind": "stopped", "stop": Stop}`, the FR-286 stop record. A
    value-limit, search-limit, live-frame or input-limit stop names its setting,
    bound and needed size/count; needed is exact, at-least, or unrepresentable.
    It also carries the operation location, call stack and route position when
    available. `steps` is build-specific diagnostic data only. Deadline and
    cancellation stops preserve their cause and are never verdicts;
  - `{"kind": "incomplete", "limit": "<bound>"}`, the observation admission
    bound name (`max_records`, `max_members`, `max_relationships` or
    `max_required_relationships`), which no setting raises; or
  - `{"kind": "incomplete", "reasons": [R, ...]}`, where each `R` is a
    typed incomplete reason with `code` and, when it has a payload, `fields`.
    The `fields` object maps field names to text. `missing-valuation` has
    `record`, the exact record identity text; `missing-membership`
    and `missing-closure` have no fields; `missing-relationship` and
    `incomplete-relationship-extent` have `required`, the UTF-8 canonical JSON
    text of the complete required slot, serialized by the canonical JSON
    writer with fields in order
    `declaration_identity`, `authority`, `interface_version`, `source`,
    `target`. `authority` has `bundle_identity`, `bundle_revision`
    (`namespace`, then `value`) and `digest` (`label`, then `value`). Each
    subject has `authority`, `subject_kind`, then
    `authority_local_object_identity`. The canonical slot JSON uses lowercase-hex bytes
    for opaque identities and preserves source before target. These two
    incomplete forms are mutually exclusive: resource exhaustion uses
    `limit`; typed admission incompleteness uses `reasons`.

The command renders every S6a outcome through one total mapping to this
document and an FR-301 exit status. Each outcome's category is its
ADR-013 O-16 category, except the kernel `Refusal::CheckedInvariant`, which
O-16 lists as a refusal and which is an internal failure by
[FR-096](FR-096-stage-limits-refusal-records-and-readers-carry-a-locus.md)
(ADR-013 T-4 `InternalFault`).

Before S6a, a selected FR-1045 relationship admission maps its outcome through
this additional total mapping:

| Admission outcome | `outcome` | Exit |
|---|---|---|
| `AdmissionOutcome::Available` | Continue into S6a; use the S6a mapping below. | S6a outcome exit. |
| `AdmissionOutcome::Incomplete { reasons }` | `incomplete` with FR-100's `reasons` array, preserving each reason code and fields. | 22 |
| `AdmissionOutcome::Refused { cause: ResourceLimit { limit } }` | `incomplete` with `limit` equal to the exact FR-1045 bound name. | 22 |
| `AdmissionOutcome::Refused { cause }` for every other cause | `refused` with FR-1045's exact `code`, `cause` and text `fields`. | 20 |

| S6a outcome | `outcome` | Exit |
|-------------|-----------|------|
| `Outcome::Completed(v)` | `completed`, `value` from `v` | 0, whatever value it completes |
| `FamilyResult::Refused(c)` for which FR-096 builds a record, or `Outcome::Refused(r)` other than `CheckedInvariant` | `refused`, as the refusal table's record row | the record code's exit status (below) |
| `FamilyResult::Refused(c)`, for which FR-096 builds no record | `refused`, as the refusal table's family row | `c`'s code's exit status (below) |
| `Outcome::Refused(Refusal::CheckedInvariant)`, or `CheckedPackage::call` returning `CallFailure::Fault` | none: an internal failure (below) | the internal-failure exit status (below) |
| `Outcome::Undefined(u)`, kernel reason `u` | `undefined`, `reason` from the undefined table below | 10 |
| `FamilyResult::Undefined(u)` | `undefined`, `reason` the catalog's `UndefinedReason` spelling (`precondition-false`, `absent-key`) | 10 |
| `Outcome::Incomplete(i)` | `incomplete`, `limit` `i`'s counter, `value` `i`'s configured bound, `setting` the setting that raises it | 22 |

The refused outcome's members:

| Refusal | Members |
|---------|---------|
| Record: FR-096 builds a `RefusalRecord` for the call's `Evaluation` (`Evaluation::refusal_record`: the family cause's `refusal_record`, or `kernel_refusal_record`) | `code` and `cause`, the record's `CatalogCode`; `fields`, an object holding each of the record's catalog fields as a JSON string, the field's FR-096 rendering; `locus`, when the record carries one; `location`, when `Evaluation.location` is present |
| Family, no record: a family cause for which FR-096 builds no record (it has no FR-096 key-table row) | `code` and `cause`, the cause's `catalog_code()`; no `fields` member; `location`, when `Evaluation.location` is present |

- `locus` renders the record's `Locus::Region` (the only locus S6a builds,
  FR-096): `{"file": "<authored path of the region's source>", "span":
  S}`, where `S` is the region's span in the
  native-run-result/1 span form (`start` and `end`, each `byte`, `line` and
  `column`). The byte offsets are the region's. The line and column are
  computed over the bytes of the `Source` whose reference equals the
  region's reference: the program's source or one supplied library's,
  whichever the refusal arose in. A locus naming no supplied source is an
  internal failure (below).
- `location` renders `Evaluation.location`, the `filament_semantic_value::location::ExpressionLocation` the
  outcome arose at: `{"origin": O, "path": [<child index>, ...]}`, where `O`
  is `{"kind": "body", "function": "<name>", "index": <declaration index>}`,
  `{"kind": "measure", "function": "<name>", "index": <declaration
  index>}`, `{"kind": "expression"}` or `{"kind": "type-declaration",
  "name": "<name>"}`.
- A record's or cause's exit status is FR-285's exit code of the O-16
  category of the record's or cause's typed code: 20 for a refusal, 21 for a
  profile-gated unsupported construct and 22 for an exhausted resource.

In the catalog (FSpec `native-diagnostics.md`,
`filament.native.diagnostics/v1`), `kernel_refusal_record` builds a record for
every kernel refusal but `CheckedInvariant`, with the code, causes and fields
of FR-096's key table, and each exits 20:

| Kernel refusal | Code | Cause | Fields |
|----------------|------|-------|--------|
| `CardinalityOutOfBound` | `cardinality_out_of_bound` | `below-minimum` or `above-maximum` | `collection`, `bound`, `count` |
| `ForeignReference` | `foreign_reference` | `foreign-universe` | `required`, `supplied`, each lowercase hex |
| `InexactDecimal` | `inexact_decimal` | `nonzero-discarded-digit` | `expected`: the target type's declared domain |
| `InexactConversion` | `inexact_conversion` | `inexact-conversion` | `expected`: the target carrier type of a carried quantity (FR-497) |
| `DecimalOutOfDomain` | `decimal_out_of_domain` | `outside-domain` | `expected`: the target `Decimal[..]` domain |
| `DivisionOutOfDomain` | `division_out_of_domain` | `quotient-outside-domain` or `remainder-outside-domain`, from the variant's exposed member | `expected`: the consumer's integer domain |
| `ModuloOutOfDomain` | `modulo_out_of_domain` | `outside-domain` | `expected`: the consumer's integer domain |
| `TextLengthOutOfDomain` | `text_length_out_of_domain` | `outside-domain` | `expected`: the declared `Text[..]` bounds and profile |
| `IntegerOutOfDomain` | `integer_out_of_domain` | `outside-domain` | `expected`: the target `Int[..]` domain |
| `RationalOutOfDomain` | `rational_out_of_domain` | `outside-domain` | `expected`: the result `Rational[..]` domain |
| `IeeeNotExact` | `ieee_not_exact` | `rounding-required` | `expected`: the target IEEE width; `flags`: the variant's would-be flags |
| `IeeeNanPayloadNotRepresentable` | `ieee_nan_payload_not_representable` | `payload-exceeds-target` | `expected`: the target IEEE width; `actual`: the source IEEE width |
| `IeeeRationalOutOfDomain` | `ieee_rational_out_of_domain` | `outside-domain` | `expected`: the target `Rational[..]` domain |

Each field value is the catalog's exact ASCII spelling: a domain as its type
name and bounds, an IEEE width as `binary32` or `binary64`, and a flag set as
its flag names in the order `invalid`, `divide_by_zero`, `overflow`,
`underflow`, `inexact`, joined by `,`. For `ForeignReference`, `required` is
the universe already in force and `supplied` the one tested against it: for
the equality raise site (`filament-exact`'s `plan_pairs(left, right)`), the left
operand's universe and the right's; for the membership raise site
(`member_equal_stop(candidate, member, ..)`, both `x in c` and collection
construction's dedup), the already-admitted member's or collection's own
universe and the probed candidate's. `CheckedInvariant` is an internal
failure (below).

The kernel defines no spelling method for `Undefined`, and FR-096 spells no
kernel undefined reason, so FR-100 spells them in kebab case:

| Kernel reason | Spelling |
|---------------|----------|
| `Undefined::DivisionByZero` | `division-by-zero` |
| `Undefined::IeeeNotFinite` | `ieee-not-finite` |
| `Undefined::EmptyReduction` | `empty-reduction` |
| `Undefined::NoneValue` | `none-value` |
| `Undefined::SumOutOfDomain` | `sum-out-of-domain`: a `sum<N>` seed or running total outside `N`'s domain, including the seed `0` of an empty `sum` |

`sum-out-of-domain` is a `sum<N>` seed or running total that is not a member
of `N`'s domain. By FSpec FR-145 it is a located undefined outcome, since a
running total is not the expression's result. A failing seed summand is
located at the summand's node, and a failing addition's running total at
the `sum` node (FR-096). It makes no later charge and exposes no total. The
final total is the last running total, so a final total outside `N`'s domain
is the same outcome.

An empty `sum` (`n = 0`) has the seed `0` as its only running total. When
`N`'s domain does not admit `0`, the outcome is `sum-out-of-domain`, located
at the `sum` node. FSpec FR-145 step 1 requires `N`'s domain to admit `0` and
states no outcome when it does not; FSL fixes that outcome this way.

`run` never yields `sum-out-of-domain`. Linked checking proves a `sum`'s
range over every running total, so a program whose `sum` could leave `N`'s
domain refuses at `check` with `unproved-range` (FR-096). The row keeps the
outcome mapping total. Only an expression checked under `CheckMode::Kernel`
and evaluated at S6a reaches it (FR-100-AC-10).

### Internal failure at S6a

A call whose outcome is the kernel `Refusal::CheckedInvariant`, for which
`CheckedPackage::call` returns `CallFailure::Fault(fault)`, or whose
record's locus names a region no supplied source's reference equals, carries
no result document. It carries the command-error envelope
(`native-run-result/1` until the change that lands FR-100's clause runner (FR-312's reader plus `run_clause`), FR-267's `native-run-result/2` from it)
as its refusal envelope, with stage `call`, code `runtime_invariant` and `details`
`{"stage": "<fault stage>", "invariant": "<fault invariant>"}`, the
`InternalFault`'s stable identifiers. For `CheckedInvariant` they are stage
`S6a` and invariant `checked-program-invariant`; for `CallFailure::Fault`,
the fault's own; for a locus naming no supplied source, stage `spine-run`
and invariant `locus-source-supplied`. It exits 30, the tool-failure status of FSpec FR-301's exit
contract (`0` completed without violation, `10` logical violation, `20`
invalid/refused input, `21` unsupported, `22` incomplete and `30` tool
failure). A checked-program invariant failing is a tool failure, so this
path exits 30, FR-285's exit code for internal failure.

### Refusals before S6a

Every refusal before S6a, except the typed FR-1045 resolver outcomes above,
carries no result document. It carries the
command-error envelope (`native-run-result/1` until the change that lands FR-100's clause runner (FR-312's reader plus `run_clause`),
FR-267's `native-run-result/2` from it) as its refusal envelope, holding a stage, a
catalog code, a `message` and a `details` object, and
exits with that code's exit status:

| Refusal | Stage | Code | `details` | Exit |
|---------|-------|------|-----------|------|
| A declared edition other than `1-draft`, `0-draft` included | `profile` | `unknown_edition` | as FR-027 | 20 |
| A `1-draft` function-run request carrying `selection`, `snapshots`, `invocations`, a set `validation_work` or `expression_steps`, `clauses`, `extraction`, or a model in a format other than `semantic-ir/2.0.0` and `native-model-unit/1`; or carrying more than one of `call`, `clause` (FR-312) and `items` (FR-651) | `request` | `invalid-request` | as FR-026 | 20 |
| A run-reading request carrying none of `call`, `clause` (FR-312) and `items` (FR-651), and no member FR-1047 exempts from that group | `request` | `invalid-request` | `{"missing": [...]}` as FR-1047 lists it, unless FR-1047 puts another refusal first; refused before any selected file, the program or package included, is read (FR-100-AC-25) | 20 |
| A request carrying neither `program` nor `package`; or one carrying both that lacks no member FR-1047 lists | `request` | `invalid-request` | neither: FR-1047's missing-members refusal, whose list names `/request/program` and `/request/package`; both: names `program` (a request carrying both that also lacks a listed member gets FR-1047's missing-members refusal). Refused before any selected file is opened | 20 |
| `package` beside `libraries`, `refinement_internals` or `integer_division` (FR-1039), where the request lacks no member FR-1047 lists other than the `call` / `clause` / `items` group | `request` | `invalid-request` | names the second member; refused before any selected file is opened | 20 |
| A clause-run request carrying `extraction` in a build without `filament-extraction` | `request` | `invalid-request` | names `extraction` | 20 |
| A feature-enabled extraction request with `call` instead of `clause`, a package selection, or a clause-binding count other than one | `request` | `extraction-requires-run`; `extraction-package-conflict`; `extraction-clause-count` | as FR-031, produced by the FR-312 request reader; `{"actual": n}` for clause count | 20 |
| A `call` or `bounds` object that is not the closed object above; an argument `value` that is not a JSON object, including any bare integer, naming `/call/arguments/<index>/value` (the canonical object's members are checked against the declared parameter at stage `call`, FR-650) | `request` | `invalid-request` | as FR-026 | 20 |
| A `call.relationships` selection without `call.snapshot`, or a missing, unknown or malformed member of the closed FR-1045 selection | `request` | `invalid-request` | the exact `/call/relationships` member path, before any selected-file read | 20 |
| A malformed or invalid Producer interface 1.2 bundle in `call.relationships.producer` | `request` | `invalid-request` | `{"path":"/call/relationships/producer","cause":<Producer reader's exact cause text>}` | 20 |
| An absent or malformed relationship instance `identity` on an entry that FR-1045's `relationship_identities` maps, or a snapshot relationship type with no declaration in the selected package, when FR-1045 is selected | `request` | `invalid-request` | `{"path":P}`, where `P` is the exact snapshot `identity` or `relationship` JSON Pointer; after snapshot read and before resolver evaluation | 20 |
| A spine compile refusal | the refusing spine stage | that stage's cause code | as FR-027 | that code's |
| A `function` that is empty, holds an empty segment or a segment that is not an identifier, has more than one segment, or names no function of the compiled package | `call` | `missing_declaration` | `{"function": "<the function string>"}` | 20 |
| A function whose declared result type has no FSpec FR-181 form and is not a population (FR-650) | `call` | `unknown_required_feature`, cause `unsupported-feature` | `{"function": "<the function string>"}` | 21 |
| A parameter whose declared type has no FSpec FR-181 form and is not a population (FR-650) | `call` | `unknown_required_feature`, cause `unsupported-feature` | `{"position": <the parameter's zero-based position>}` | 21 |
| A supplied-value helper reached while admitting a call argument has no qualified implementation (FR-277) | `call` | `unsupported_construct`, no cause | `{"position": P}` when the typed stop identifies the argument; `{}` otherwise | 21 |
| An argument naming no parameter, a parameter named twice, or a parameter with no argument | `call` | `invalid_runtime_input` | `{"parameter": "<the parameter name>"}` | 20 |
| A value that is not of its parameter's declared type (`WrongValueKind`), or a defect FR-650's argument table lists | `call` | the code and cause FR-650's argument table gives (`invalid_runtime_input` for a value not of the declared type) | `{"position": <the parameter's zero-based position>, "path": "<JSON pointer inside the value>"}`; a unit bound adds `"constraint"`, `"keyword"` and `"bound"` (FR-650) | 20 |
| `Admission` carrying `ForeignModelSelection` with `OfferedSelection::Document(actual)` | `call` | `foreign_reference`, cause `foreign-model-selection` | Exactly `{"position": P, "model_identity": actual, "expected": E}`; `actual` is the original document's modelIdentity string and `E` the cause's full required DomainPackageRef | 20 |
| `Admission` carrying `ForeignModelSelection` with `OfferedSelection::Population(actual)` | `call` | `foreign_reference`, cause `foreign-model-selection` | Exactly `{"position": P, "population": D, "expected": E}`; `D` is the actual offered population DeclarationKey, not a substitute model selection; `E` the cause's full required DomainPackageRef | 20 |
| `Admission` carrying `ForeignType { member, type_name }` | `call` | `foreign_reference`, cause `foreign-type` | Exactly `{"position": P, "member": member, "type": D}`; `D` is the cause's actual uncovered/absent type DeclarationKey | 20 |
| `Admission` carrying `ForeignUniverse { actual, expected }` | `call` | `foreign_reference`, cause `foreign-universe` | Exactly `{"position": P, "required": H, "supplied": A}`; `H` is the actual expected UniverseId and `A` the actual supplied universe, each the universe object of FR-650 "Identity spellings" | 20 |
| `DanglingReference { position }` | `call` | `dangling_reference`, cause `absent-target-in-complete-population` | Exactly `{"position": P}`; no lookup binding/key or invented locus | 20 |

In these rows, `P` is the declared parameter's zero-based position. `D`
uses the existing DeclarationKey shape `{"package": package, "node": node}`
with the cause's exact strings. `E` uses the existing DomainPackageRef
shape `{"identity": identity, "version": version}`, with the cause's exact
identity/version. Each row preserves the original `ModelRefusal.detail` as the
message. No row reads expected/supplied values from prose, replaces an
offered population key by a guessed package, uses a fallback cause, or
adds a top-level locus outside FR-267's closed command-error envelope.
The underlying typed Admission still retains the full original refusal.

A result type with no FSpec FR-181 form exits 21, where FR-098's predicate
replay refuses a non-`Boolean` selection as `NotAPredicate`
(`invalid_runtime_input`, 20). The difference is deliberate: predicate replay
requires a predicate, so asking it to replay a non-`Boolean` selection is a
bad request (a non-`Boolean` function's claim is replayed by FR-357's
value-parity entry); run calls any function, and a type no value form can
express is an unsupported feature, not bad input. Every other result kind
completes with its FR-650 value.

Writing the result document or the refusal envelope to a stream, and a
stream that fails or closes, are the driver's (FR-287, Overlap).

### The call depth of an outcome

S6a's `Evaluation` SHALL carry, beside `location`, `frame_depth: u32`: the
number of package-function call frames open above the selected call's own
frame when the outcome arose. It is 0 for an outcome of the selected
function's own body, 1 for one inside a function that body calls, and one
more for each further nested call, a recursive call of the same function
included. A `Location` names a place in a body and no frame, so the same
`Location` recurs at every depth of a recursive function; `frame_depth`
tells those apart. A completed call's `frame_depth` is 0. The outcome
document carries no `frame_depth` member. Under `CheckMode::Linked` a division whose divisor
may be zero is refused at check (FR-495), so an undefined stop at a division
site is met only by a body checked under `CheckMode::Kernel`, which is the mode
FR-100-AC-20 uses. FR-098's application claim reads
it to observe only the selected call's own evaluation of its claim site; the
consumer is `fsl-replay`'s replay executor, and the producer is the S6a
session's frame stack (FR-262), which already holds one frame per open call.


## Behavior

- The run command shall read the program source's declared edition once,
  from its header, before any model or
  library source is read, with FR-027's edition reader. A request that
  selects `package` and no `program` has no header: the run command shall
  read the edition from the admitted package's `lock` instead, and refuse
  any edition other than `1-draft` with `unknown_edition` at stage
  `profile`, naming the package (FR-1039). Only a `1-draft`
  program source reaches a runner.
- If the program declares an edition other than `1-draft`, `0-draft`
  included, then the run command shall refuse with `unknown_edition` at
  stage `profile` at the edition literal, naming the file and the edition,
  whatever members the request carries, unless the request is refused from
  its own members before the program is read (FR-1047; FR-100-AC-25).
- If the program does not open with a `language "ix:native" edition
  "<edition>"` header, then the run command shall hand it to
  `fsl_replay::spine::run`, which carries S1's refusal of the header with
  stage `source`.
- If a run-reading request carries none of `call`, `clause` and `items`, and
  no member FR-1047 exempts from that group, then the run command shall
  refuse it with `invalid-request` at stage `request` before it reads any
  selected file, the program or package included, as FR-1047 states: with
  `details.missing` listing the group, and, where the request selects exactly
  one of `program` and `package` and lacks nothing else, with the
  FR-100-AC-25 message. Where FR-1047 puts another refusal first, the
  command gives that refusal.
- If the program declares `1-draft`, the function-run command shall refuse
  a request carrying a member the refusal table names with `invalid-request`
  before it reads any model or library file. A clause-run request may carry
  `extraction` only through the feature-enabled FR-031 reader.
- If the program declares `1-draft` and the request carries `clause`, the run
  command shall pass it to FR-312's request reader and run it through
  `fsl_replay::spine::run_clause`. An extraction clause-run request is admitted
  only through the feature-enabled FR-031 reader; a build without
  `filament-extraction` refuses its `extraction` member at the request stage.
- If a `call` member, an argument `value` or `bounds` member is outside the
  shape Inputs states, then the run command shall refuse with
  `invalid-request` at stage `request`.
- When no `package` is selected, the run command shall hand the `1-draft`
  source, its domain packages, its dependency input, the default spine stage
  limits, the `call` and its bounds to `fsl_replay::spine::run`.
- When `package` is selected, the command shall follow FR-027's checked-package
  reader path and execute only the accepted package, without source-compilation
  fallback.
- The command shall render the selected execution path's result by the
  outcome mapping above.
- `fsl_replay::spine::run` shall compile the source with
  the FR-278 composition and carry a compile refusal unchanged, with
  its stage and cause code.
- If `function` is empty, holds an empty segment or a non-identifier
  segment, or has more than one segment, then the spine run entry shall
  refuse with `missing_declaration` at stage `call`.
- `fsl_replay::spine::run` shall resolve a one-segment `function` by name
  lookup in the compiled package's declarations, as `fsl_replay::replay`
  does (FR-098, OQ-5).
- If the name resolves to no function, then `fsl_replay::spine::run` shall
  refuse with `missing_declaration` at stage `call`.
- If the function's declared result type has no FSpec FR-181 form and is
  not a population (FR-650), then `fsl_replay::spine::run` shall refuse with
  `unknown_required_feature`/`unsupported-feature` at stage `call` before
  any call or charge.
- `fsl_replay::spine::run` shall join each argument to the parameter of the
  same declared name, and order the values by declared parameter position,
  whatever order they arrive in.
- If an argument names no parameter, names a parameter already bound, or
  leaves a parameter unbound, then `fsl_replay::spine::run` shall refuse
  with `invalid_runtime_input` at stage `call`, naming the parameter.
- `fsl_replay::spine::run` SHALL bind shared typed values under the Typed
  public call rules above. The signed-i64 file assignments retain FR-098's
  canonical integer/Boolean conversion and its existing refusal oracles.
- If a value is outside its parameter's declared domain (`12` for
  `Int[0, 9]`), then `fsl_replay::spine::run` shall refuse `WrongValueKind`
  at S6a admission, naming the parameter's position.
- `fsl_replay::spine::run` shall call the function through
  `CheckedPackage::call` under the given bounds and return the
  compiled package's `package_id` with the call's outcome, converted to the
  `outcome` member by the mapping above, a refusal carrying the FR-096
  record the call's `Evaluation` builds, if any, the family cause's
  `catalog_code()` otherwise, and `Evaluation.location`.
- If the call's outcome is the kernel `Refusal::CheckedInvariant`, then
  `fsl_replay::spine::run` shall return an FR-096 `InternalFault` with stage
  `S6a` and invariant `checked-program-invariant`.
- If `CheckedPackage::call` returns `CallFailure::Fault`, then
  `fsl_replay::spine::run` shall return that `InternalFault`.
- If a record's locus names a region whose reference equals no supplied
  source's, then `fsl_replay::spine::run` shall return an `InternalFault`
  with stage `spine-run` and invariant `locus-source-supplied`.
- The `fsl_replay` crate shall name no `fsl_eval` path in a public item of
  `fsl_replay::spine` or in a re-export. The types `fsl_replay::spine::run`
  takes and returns are `fsl_replay`, `fsl_foundation`, `fsl_semantics` or
  `filament_exact` types.
- The entry SHALL pass the borrowed admitted context to the existing S6a
  call exactly once after admission. It SHALL preserve FR-301's enclosing
  family result, StateModel catalog attribution, fields and location for a
  model refusal. It SHALL NOT use a default context for a typed model call,
  precompute lookup as a facade substitute, or use a second evaluator.
- The entry SHALL retain the caller's original Cancel through each
  applicable phase. Requested and Deadline remain distinct, category
  incomplete, exit 22, with no invented cancel cause or evaluated charge.
  Population admission limits, supplied admission/conversion limits and
  semantic evaluation limits retain their existing owners and units.
  Pre-call failure consumes no evaluation work. QSL-681's proposed A/H
  contract requires its owning settlement and IR-714 public helper
  qualification; no default, private helper or full-Tree qualification is
  inferred by this amendment.

## Analyze requests and outcome axes

A `native-analyze/1` request shares FR-026's envelope and this requirement's
source, model and library selections; FR-620 owns its other members. A
function run's `spine-run-result/1` carries no `axes` member: a function call
has no obligation that activates, so the four outcome axes of FR-622 do not
apply to it.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-100-AC-1 | A native-run/1 request selecting `tests/fixtures/spine-compile.native` (`edition "1-draft"`) with `call` `{"function": "seven", "arguments": []}` has exit code 0 and an outcome carrying no refusal envelope and one result document whose `format` is `spine-run-result/1`, whose `source` names the request's two labels and authored path, whose `function` is `seven`, and whose `outcome` is `{"kind": "completed", "value": {"type":"integer","value":"7"}}`. | Test |
| FR-100-AC-2 | In requests that carry `call`, a program declaring `edition "0-draft"`, one declaring `edition "0-draft"` whose request also carries `libraries`, and one declaring `edition "7-draft"` each refuse `unknown_edition` at stage `profile`, exit 20, no result document, with a `message` naming the file and the edition. A program with no header refuses `invalid_syntax` at stage `source`, exit 20, no result document. | Test |
| FR-100-AC-3 | A `1-draft` function-run request carrying each forbidden member refuses `invalid-request` at stage `request`, exit 20, no result document, before model or library reads; a program `extraction` member with no feature refuses `invalid-request`, while the same `call` request in a build with `filament-extraction` refuses `extraction-requires-run`. A feature-enabled FR-031 clause-run request with one `clauses` binding is admitted to extraction; no-feature, package-bearing (`extraction-package-conflict`, from the request reader), missing-clause and duplicate-clause variants refuse as FR-031-AC-6 specifies. A request carrying none of `call`, `clause` and `items`, and no member FR-1047 exempts from that group, refuses `invalid-request`. A malformed or unknown member in `call.bounds` refuses `invalid-request`. A `1-draft` request whose `libraries` supplies an imported library and whose `models` supplies a selected domain package runs successfully. | Test (TC-450, TC-109) |
| FR-100-AC-4 | For a unit declaring `lt(a: Int[0, 9], b: Int[0, 9]): Boolean { a < b }`, `flag(b: Boolean): Boolean { b }`, `id(x: Int[0, 9]): Int[0, 9] { x }` and `px(p: Point): Digit`, write each integer argument `n` as `{"type":"integer","value":"n"}` and each Boolean as `{"type":"boolean","value":B}`. `lt` with integer `b = 3` given before integer `a = 5` completes `{"type":"boolean","value":false}`, exit 0; `flag(true)` completes `{"type":"boolean","value":true}` and `id(4)` completes `{"type":"integer","value":"4"}`. `id(12)` refuses `invalid_runtime_input`/`invalid-value`; `flag` with integer `2` and `px` with integer `1` each refuse `invalid_runtime_input`/`wrong-value-kind`, at stage `call`, exit 20, no result document, with `details` `{"position": 0, "path": ""}`. `flag` with canonical false completes `{"type":"boolean","value":false}`, and `px` with the record `{"type":"record","name":Np,"fields":[{"name":"x","value":{"type":"integer","value":"3"}},{"name":"y","value":{"type":"integer","value":"4"}}]}`, where `Np` is Point's canonical declaration name, completes `{"type":"integer","value":"3"}`. An argument naming `y`, `x` bound twice, and no argument each refuse `invalid_runtime_input` at stage `call`, with `details` `{"parameter": "y"}`, `{"parameter": "x"}` and `{"parameter": "x"}`. A `value` of `true`, `"7"`, `1.5`, `1` or `9223372036854775808` refuses `invalid-request` at stage `request`, exit 20, naming `/call/arguments/0/value`; `{"integer":"7"}` refuses at stage `call`, exit 20, under FR-650's canonical typed reader. | Test |
| FR-100-AC-5 | `function` `nope`, `module.seven`, `""`, `seven.`, and `7x` each refuse `missing_declaration` at stage `call`, exit 20, no result document, with `details` `{"function": <that string>}`. `corner`, whose declared result is the record `Point`, called with the AC-4 record completes with that record in FR-650's record form, exit 0. A function whose declared result type has no FSpec FR-181 form refuses `unknown_required_feature`/`unsupported-feature` at stage `call`, exit 21, before any call, with a non-null `cause` and `details` `{"function": <the function string>}` (FR-650-AC-6). A `1-draft` source with a syntax error refuses at stage `source` (`invalid_syntax`), and one declaring `inv(x: Int[0, 9]): Boolean { 1 / x > 0 }` refuses at stage `check` with `ill_typed` (integer `/` with no `Rational` expected type); each has exit code 20 and no result document (FR-027-AC-8). | Test |
| FR-100-AC-6 | `seven` with a named value limit below the size of its result returns a stopped outcome with `cause` `value-limit`, the setting, bound, exact needed size and operation location, exit 22. | Test |
| FR-100-AC-7 | `fsl_replay::spine::run` called directly over each AC-1, AC-4, AC-5 and AC-6 input returns the same outcome category, value, code, reason, counter, and parameter name or position `command`'s result document or refusal envelope carries for it. The root crate names `fsl-eval` in no normal or build dependency table (TC-390); a dev-dependency for tests is allowed ([ADR-011 §7.1](../decisions/ADR-011-stage-dag-and-dependency-architecture.md#71-target-crate-graph)). | Test |
| FR-100-AC-8 | No public item of `fsl_replay::spine`, and no `fsl_replay` re-export, names a `fsl_eval` path; a `pub use` of a `fsl_eval` item from `fsl_replay`, or a `fsl_eval` type in `spine::run`'s signature, fails the check. | Test |
| FR-100-AC-9 | The outcome mapping converts a constructed `Outcome::Completed` of each value kind, `Outcome::Refused` of each of the fourteen kernel refusals, `Outcome::Undefined` of each of the five kernel reasons, `Outcome::Incomplete`, `FamilyResult::Refused` with and without an FR-096 key-table row, `FamilyResult::Undefined` of each family reason, and a `CallFailure::Fault` into the `outcome` member and exit status the mapping tables state: each of the thirteen kernel refusals other than `CheckedInvariant` renders its record's code, cause, fields (JSON strings) and locus, as the kernel-record table states, exit 20; a family cause with a record renders the same members; a family cause without a record renders its `catalog_code()` with no `fields`, exiting by that code (`TypeMismatch`, `ill_typed`, exits 20); and `CheckedInvariant` and `CallFailure::Fault` are `runtime_invariant` command errors with their stage and invariant in `details`, at the internal-failure exit status. | Test |
| FR-100-AC-10 | With `type Pos = Int[1, 9]` checked under `CheckMode::Kernel`, S6a evaluation of `sum<Pos>(x in q: x)` for an empty `q` of `Sequence<Int[1, 9]>[0, 2]` returns `Outcome::Undefined(Undefined::SumOutOfDomain)` located at the `sum` node, and the outcome mapping renders it `{"kind": "undefined", "reason": "sum-out-of-domain"}`, exit 10. The same `sum` for `q` holding `4` completes with `4`. | Test |
| FR-100-AC-11 | Every exit status `run` returns equals FR-285's exit code of the outcome's O-16 category: FR-100-AC-10's `sum-out-of-domain` outcome and a `FamilyResult::Undefined` with reason `precondition-false` each write outcome kind `undefined` and exit 10; FR-100-AC-4's `invalid_runtime_input` refusals exit 20; FR-650-AC-6's unsupported result type exits 21; FR-100-AC-6 exits 22; a `CallFailure::Fault` exits 30. The `execute` operation (FR-279) over each of these inputs returns an outcome whose FR-285 exit code equals the command's. | Test |
| FR-100-AC-12 | `fsl_replay::spine::run` over FR-100-AC-1's `seven`, with a `Cancel` that trips during the run and not before it, returns `RunRefusal::Cancelled` carrying the handle's cause, category incomplete, exit 22, and never `RunRefusal::Fault`: tripped with `Requested` at the last front-end charge (before S6a starts) and tripped with `Deadline` at the first S6a charge (inside `CheckedPackage::call`), each gives `Cancelled` with that cause. `OutcomeDocument::from_run` over each writes `category` incomplete, `last_stage` `null` and one `cancelled` diagnostic whose cause is `requested` and `deadline` respectively. | Test |
| FR-100-AC-13 | A `1-draft` call accepts the closed `bounds` object and applies each supplied value, live-frame and storage bound unchanged. Omitted value limits use FR-255's finite defaults. An external replay or independent-checking request cannot disable its inherited deadline; an explicitly trusted local run may disable its default deadline. | Test (TC-450, TC-921) |
| FR-100-AC-14 | TC-792's exact source-compiled Value lookup with real admitted Population/Reference inputs reaches S6a through `spine::run`; a reference resolving in the object world but absent from the selected population produces the actual enclosing `FamilyResult::Refused`, StateModel `absent-key` cause, refusal category and exit 20, with the owning fields and source location. Compile/select/admit/unsupported-result failures do not satisfy this criterion. | Test |
| FR-100-AC-15 | With the same compiled lookup and model, selecting a population containing that reference completes with `CallValue::Reference` whose universe, most-specific type and object identity equal the supplied reference, exit 0. The Reference result encoding retains all three components exactly. | Test |
| FR-100-AC-16 | Independently supply a wrong-kind argument, an unregistered PopulationId, a binding whose declared maximum differs from the parameter's, a foreign selected model/universe, and a dangling Reference. Each refuses before evaluation with its owning typed cause and parameter/identity fields. TC-792's actual selected-model exact type and genuine proper subtype both pass Reference admission, retaining the most-specific identity; an in-model unrelated type refuses WrongValueKind. Combined foreign-universe plus nonconforming type retains the foreign-universe cause before conformance. Unknown, duplicate and missing parameter failures retain precedence over value admission, and declared parameter order selects the first failing input. A function ignoring its arguments cannot bypass these checks. | Test |
| FR-100-AC-17 | Malformed identity bytes rejected by the actual constructor/reader never become supplied typed references. A well-formed real object absent only from the query population reaches the AC-14 lookup refusal; an object absent from the complete object world produces dangling-reference admission instead. An unresolved-reference context cannot turn the latter into AC-14. | Test |
| FR-100-AC-18 | The scalar inputs, completed values, refusals, category/exit mapping and internal-fault oracles in AC-1 through AC-12 remain equal after adapting callers to the shared Value field and explicit context. Value and search limits produce equal outcomes across backends. Requested cancellation and deadline stops preserve their causes and are never verdicts. | Test |
| FR-100-AC-19 | Public signatures use the carriers in Typed public call and no fsl_eval path. The source, binding and object context are admitted through their actual owner APIs, with no copied/trusted substitute model view or second engine. The driver executes TC-792 through this reviewed public boundary and retains the absent/present and invalid-admission distinctions. | Test (TC-792) |
| FR-100-AC-20 | Under `CheckMode::Linked`, `function d using v(n: Int[0, 9]): Integer pure decreases(n) { if n = 0 then 0 else d(n - 1) + 10 mod (n - 1) }` refuses `undefined_expression`/`unproved-nonzero` at `10 mod (n - 1)`, as its only refusal (the range of the divisor `n - 1` contains zero, and no exact nonzero guard excludes it), so no package is linked and `run` never calls it. Checked under `CheckMode::Kernel`, which records no nonzero obligation, and called through S6a: `d(1)` returns `Undefined` at the `Location` of `10 mod (n - 1)` with `frame_depth` 0; `d(2)` and `d(3)` return `Undefined` at that same `Location` with `frame_depth` 1 and 2; `d(0)` completes `0` with `frame_depth` 0; and `function e using v(n: Int[0, 9]): Integer pure { d(n) }` called with `1` returns `Undefined` at that `Location` with `frame_depth` 1. | Test (TC-444) |
| FR-100-AC-21 | A completed function run's `spine-run-result/1` document carries no `axes` member. | Test (TC-1582) |
| FR-100-AC-22 | A request whose `package` selects a checked package and which carries no `program` is admitted and runs its `call` from the package, the edition read from the package's `lock`; a request carrying neither `program` nor `package` refuses `invalid-request` at stage `request` naming `program`, exit 20, and one carrying `package` and `integer_division` refuses `invalid-request` naming `integer_division` before the package file is opened. | Test (TC-3019) |
| FR-100-AC-23 | A package request admits the optional top-level `sources` array under FR-1039's caller source contract. The same member beside `program`, both as `[]` and as a non-empty valid array naming an unavailable file, refuses `invalid-request` at stage `request`, exit 20, naming `/request/sources`, before any file is opened. A source request without the member retains its existing compilation sources and outcomes. | Test |
| FR-100-AC-24 | A correlation incomplete result writes `outcome` `{"kind":"incomplete","reasons":[...]}` with each typed reason's exact code and fields; a missing required relationship field is the canonical slot JSON text, a missing valuation field is the exact record identity text, and a resource-limit incomplete keeps the existing `limit` form without `reasons`. | Test (`fsl-command/tests/it/native_run_relationships.rs::resolver_incomplete_reasons_preserve_typed_payloads`) |
| FR-100-AC-25 | A run-reading request that selects exactly one of `program` and `package`, carries none of `call`, `clause` and `items` and no member FR-1047 exempts from that group, lacks no other member FR-1047 lists, has no unknown, repeated or wrong-kind member, and meets no refusal FR-1047 puts first, refuses `invalid-request` at stage `request`, exit 20, with no result document, before any program, package, model or library file is read, and the refusal message is exactly `a 1-draft program runs through the spine; the request selects no call`. Its `details` are those of FR-1047-AC-10. | Test |
| FR-100-AC-26 | A native-run internal fault whose FSL envelope retains a concrete source error renders the unchanged `disposition.internal_fault` object with only `stage` and `invariant`; traversing the in-memory fault with `Error::source` still reaches the original error. | Test |
| FR-100-AC-27 | An executed function's typed run result and outer run report identify the backend that ran. Interpreter and supplied-JIT runs with equal evaluations have byte-equal FR-286 outcome documents despite differing execution metadata. A pre-evaluation refusal carries no claim that an engine ran. | Test |

The typed-call acceptance criteria supplement all existing scalar oracles;
FR-100-AC-13 covers the bounded-execution call limits and inherited deadline.

Verification uses execution-producing Test evidence for AC-19 together
with inspection of the public signatures and actual owning admission and
engine paths; inspection alone cannot discharge its driver-execution
obligation. The existing test-case associations are unchanged: AC-1–3
use TC-450; AC-4–6 TC-451; AC-7–9 and AC-12 TC-452; AC-10–11 TC-786;
AC-14–19 TC-792; AC-20 TC-444. These associations do not replace executable trace tags.

## Dependencies

- [FR-084](FR-084-admit-closed-populations-and-resolve-lookup.md),
  [FR-089](FR-089-carry-population-identity-across-the-kernel-boundary.md)
  and [FR-301](FR-301-render-state-model-causes-under-the-enclosing-family.md)
  own admission, the shared Population carrier and StateModel attribution.
  [I05](ix://agent-ix/filament-specification/interface_005) owns the paired
  native-runtime interface contract.
- [FR-397](FR-397-select-the-ieee-profile-of-a-package-that-declares-or-evaluates-a-float.md):
  evaluates each operand of an IEEE ordering composition once and states its
  `compare_ieee` charge ("Evaluate once"); the outcome mapping here is unchanged.
- [FR-026](FR-026-run-standalone-native-workflow.md): native-run/1, its
  intake limits and its command-error envelope.
- [FR-027](FR-027-export-compiled-native-package.md): checked-package/v2
  verification and execution when native-run/1 selects a compiled package.
- [FR-027](FR-027-export-compiled-native-package.md): the edition reader,
  domain package and `libraries` intake, and spine compile refusals.
- [FR-098](FR-098-execute-a-replay-request.md): name lookup and the canonical
  integer argument rule.
- [FR-099](FR-099-compile-against-supplied-libraries.md): the dependency
  input.
- [FR-001](FR-001-read-exact-source.md): the two source labels.
- [FR-038](FR-038-encode-exact-protocol-numbers.md): the integer decimal
  spelling.
- [ADR-011](../decisions/ADR-011-stage-dag-and-dependency-architecture.md)
  §5 and OQ-1: spine `run` calls a named checked function.
- ADR-013 O-16: the outcome categories.
- [FR-096](FR-096-stage-limits-refusal-records-and-readers-carry-a-locus.md):
  the refusal record a refused outcome renders, and `CheckedInvariant` as an
  `InternalFault`.
- FSpec FR-301: the six exit codes.
- [FR-285](FR-285-map-every-outcome-category-to-one-exit-code.md): the exit
  function, with undefined at 10 (ADR-029 CB-4).
- [FR-279](FR-279-execute-a-checked-entry-as-a-library-operation.md),
  [FR-287](FR-287-reach-fsl-through-the-driver-cli.md): `execute` and the
  driver CLI.
- FSpec `native-diagnostics.md`, `filament.native.diagnostics/v1` revision
  `1-draft.8`: the kernel refusal codes, causes and fields.
- FSpec FR-145: a `sum` seed or running total outside `N`'s domain is a
  located undefined outcome.

## Status

The typed-public-call amendment is proposed for independent review under
QSL-665. Its source, admission, result and TC-792 consumer qualification are
UNRUN. Existing implementation statements below describe the scalar entry
only. Accounting setting member semantics are owned by QSL-656; this branch
does not duplicate that amendment or TC-951. No implementation branch is
created by this spec.

The command reads each named file's bytes as they are (FR-312).

Implemented. `fsl_replay::spine::run` and `command`'s `run` render the
outcome mapping, the internal-failure path (`CheckedInvariant`,
`CallFailure::Fault`, an unresolvable locus, each exiting 30 directly), and
locus resolution over the program's and every supplied library's source.
Every kernel refusal but `CheckedInvariant` renders its record (`code`,
`cause`, `fields` and `locus`), and a `sum` seed or running total outside
`N`'s domain, including an empty sum whose `N` does not admit `0`, is
`Undefined::SumOutOfDomain` rather than `IntegerOutOfDomain`.

The evaluator SHALL convert a `CheckedInvariant` stop to
`Err(InternalFault)` at S6a, returning no `Evaluation` or refusal record
(FR-096-AC-19). `fsl_replay::spine::run` preserves that conversion; it SHALL
not reinterpret the stop as a typed refusal or a completed result.

Every exit status is FR-285's `Category::exit_code` of the outcome's
category, and an undefined outcome exits 10 (FR-100-AC-10, FR-100-AC-11,
TC-786).

The program selection and the `source` member carry the two FR-001 labels
(FSpec STD-150), not a revision namespace and revision.

An internal fault may carry an in-memory source error through FSL's
`diagnostic::FaultEnvelope`. The `native-run-result/2` `disposition.internal_fault`
wire member remains exactly the stable `stage` and `invariant` identifiers;
source errors are runtime diagnostic context and are not serialized.

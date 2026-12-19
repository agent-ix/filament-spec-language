---
id: FR-350
title: "Run the complete-V1 conformance corpus against FSL"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-035
    type: implements
  - target: ix://agent-ix/filament-specification/FR-311
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-336
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-322
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-096
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-003
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-084
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-100
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-106
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-071
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-323
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-072
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-098
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-277
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-752
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-1038
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-1037
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-644
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-567
    type: depends_on
---
# FR-350: Run the complete-V1 conformance corpus against FSL

## Description

When a maintainer runs the `qualify` repository gate (FR-353) over a
conformance corpus,
the runner SHALL execute every vector whose applicability names an FSL
subject through the FSL public entry point for that subject, and SHALL
compare the typed result with the vector's expected disposition.

FSpec FR-336 owns the corpus schema, vector vocabulary, applicability,
expected-value encoding and input adapters. This requirement specifies how
FSL selects its applicable vectors, invokes its public operations and settles
their outcomes against the corpus oracle.

## Inputs

- The corpus, read from the location the caller names (the FSpec
  repository's published corpus). The runner reads the corpus in place.
- An optional capability scope (FR-351).
- The caller's optional cancellation handle. The public field
  `QualifyInputs<'a>::cancel: Option<&'a Cancel>` replaces `_marker`.
  `QualifyInputs::new` defaults it to `None`.
- Resource limits for each vector: the stage limits (FR-096) and the
  evaluation budget the compiler and runtime already take, each with its
  published default, each raisable by the caller.

## Outputs

One outcome for each executed vector: `passed`, `failed`, `unsupported`,
`incomplete` or `tool-failure`, each holding the vector id, its capability
id and, unless `passed`, the expected and actual typed result. A `passed`
outcome holds the output bytes its entry point returned (Determinism).
These bytes are a runner output, not part of the FR-352 report. `incomplete`
and `tool-failure` are FSpec FR-311 `unexecuted` results, kept apart so the
report names why the vector did not run to a result.

## Behavior

### Subjects and applicability

The FSL subjects are three FSpec FR-311 consumer types, each reached through
the entry point a caller of that subject uses:

| Consumer type | FSL subject | Entry point |
| --- | --- | --- |
| `language` | the compiler (S0 to S4 and the checked package) | `compile` |
| `runtime` | the reference runtime, incremental monitor, native analysis and replay facade | `run`, `monitor`, `analyze`, `replay` |
| `tool` | the formatter, native analysis and the prove route | `format`, `analyze`, `prove` |
| `tool` (protocol analysis projection) | one public native local-projection or realizability outcome | `protocol-analysis` |
| `tool` (recording analysis projection) | public native recording outcomes from source or an admitted package | `recording-analysis` |
| `tool` (linked protocol roles) | native compilation and strict package readback | `linked-protocol` |
| `tool` (contextual composition) | the scoped admitted composition settlement | `planner-settlement` |
| `tool` (composition cycles) | the public native cycle outcome and independent control | `composition-analysis` |
| `tool` (protocol refinement) | native check and actual typed replay on source or admitted package | `protocol-refinement` |
| `tool` (linked semantic assembly) | public model-input assembly across independently named source packages | `linked-assembly` |
| `tool` (concrete syntax) | the public lossless parser's round trip and recovery ownership | `parse-cst` |
| `tool` (implementation bindings) | the public per-item abstraction binding export | `export-bindings` |
| `language` (export) | the explicit-export route | `export` |

FSL reads capability applicability from each
`coverage.primary[*].applicability` and vector applicability from each
`vectors[*].applicability`. A primary capability is in the default scope
(FR-351) when its `consumer_types` includes an FSL consumer type and one of
its `semantic_profiles` is a profile identity supported by FSL under FR-110,
FR-230, or FR-361. The supported set is resolved from those closed typed
profile roles; this requirement does not define or compare a second definition
catalog. A vector SHALL run
when its `capability_id` selects that primary row, its own
`applicability.consumer_types` includes its `subject.consumer_type`, and
that subject maps to an FSL entry point in the table above. Vectors of an
out-of-scope capability SHALL NOT execute. The runner calls no internal
function a caller cannot reach.
If applicability filtering leaves the scope empty, then the runner SHALL
refuse before vector execution under
[FR-353](FR-353-settle-the-complete-v1-qualification-verdict.md).

### Corpus and limits ownership

The runner SHALL read the selected FSpec corpus and the files named by each
vector's `input.files` without rewriting its vectors, `expected`
dispositions, `results` or `coverage`. Expected dispositions come from the
corpus's independent oracle; the runner SHALL NOT replace them with results
calculated by FSL. Corpus preflight, expected-result comparison, reporting
and release SHALL retain deeply nested oracle values without native stack
recursion. A schema-valid oracle that differs from the operation result is
`failed`, including when the oracle has thousands of nested containers;
its depth never changes a mismatch into a process abort. Duplicate decoded
object names remain a preflight refusal. A syntactically valid file path
that is not readable is that vector's `tool-failure`, not a corpus preflight
refusal.

The runner SHALL resolve `--limit` operands through the existing
[FR-255 settings operation](FR-255-name-the-setting-that-raises-a-reached-limit.md).
Q1 owns no additional setting names or defaults. The subject receives those
effective limits at its public entry point; a setting for a stage that the
subject does not run does not cause that stage to run. Evaluation uses the
subject's value, storage, live-frame, deadline and owner-specific count
bounds, including any FR-255 override. The runner adds no shared
evaluator-work allowance or charge order.

### Qualification cancellation

The runner SHALL use the caller's original handle throughout the request.
When none is supplied, it SHALL use one fresh handle for the invocation.
It SHALL check that handle immediately before dispatching each selected
vector and again on return from each adapter, including the last, before
publishing any outcome. Every adapter calling an operation that accepts
cancellation SHALL pass through that same handle for checks during the
operation.

For compilation (including linked compilation), CST parsing and formatting,
strict result reading, the refinement gate and corpus admission, the public
entries take no handle. These operations observe cancellation at the vector
boundaries only. The same boundary checks cover local projection and
comparison and steps without a handle such as model input preparation,
replay request decoding and staging.

On observing cancellation, the runner SHALL stop qualification with
`Error::Cancelled(fsl_replay::CancelCause)` carrying the original cause from
the handle, category `Code::Qualification` and exit 2. Its message SHALL
identify cancellation explicitly. It SHALL return no verdict, coverage
report or partial output, even when earlier vectors completed. This is a
runner error outside vector settlement.

### FSL public-operation adapters

The corpus and its adapter encodings are defined by FSpec FR-336 (AC-4 to
AC-8). FSL SHALL consume the input adapters applicable to its public
operations under that contract and invoke only the corresponding FSL public
operations: `compile` (FR-027), `format` (FR-003), `run` (FR-100), `monitor` (FR-644),
`analyze` (FR-620/FR-621), `replay` (FR-071/FR-098), and per-item
`export-bindings` (FR-307). The binding export does not replace the
`language/export` explicit-export route or Driver-owned `tool/generate`.
FSL adds no product request wire or corpus-owned
encoding. Textual operation, disposition, argument, domain and witness tags
are read at the declared shared string-edge intake boundaries. Witness tags
and record-slot tags are decoded once into transient typed traversal state;
collection state uses the native collection kind. Those grammar tags carry
no semantic values or identities. Native owner constructors and the witness
codec remain responsible for semantic admission. Existing model and object-context admission (FR-084, FR-089,
FR-106), supplied-value limits (FR-277), replay result semantics (FR-072),
and all other owning admission and refusal rules remain authoritative.

The compiler adapter supplies every `model` file to the public compiler's
domain-package input. It never substitutes an empty model input for the
documents the vector names. Each operation starts with fresh effective limits;
signature lookup and object admission use those same limits. When adapting
NodeId values requires checked-package emission, that emission receives the
same caller's `emit.output_bytes` bound; the adapter never substitutes a fresh
package limit. The runner's
library entry retains the returned bytes of each passed vector separately
from the FR-352 report, so callers can compare operation bytes without
reconstructing them from the qualification verdict. Population binding admission
retains the original snapshot member order and every reference-valued field
needed by native subsetting checks. Both sides of a subset relation retain
their original field identities even when an inherited or redefining slot
supplies their values; optional, empty and collection values keep their
admitted meanings. Population arguments use the applicable caller-supplied
admission and conversion settings, including `supplied.admission_work_units`;
the runner adds no binding-admission allowance or cumulative evaluator budget.
### Native clause request inputs

For a runtime `run` vector, one listed `kind: input` file MAY carry the
existing `native-run/1` function-call or clause request instead of a corpus `CallInput`.
This mode SHALL invoke the public command run route with the authored source
identities and caller's effective limit overrides. The request and its source,
model and observation references SHALL resolve only to listed input files;
missing, unlisted, unsafe or ambiguous inputs SHALL fail before execution.
A native request together with a `call` input, or multiple native requests,
is ambiguous. Every runtime `kind: input` file SHALL be strictly decoded as
JSON during native request selection; a malformed candidate SHALL fail rather
than fall back to a legacy call or be ignored beside a valid native request.
The supported subset selects exactly one source-backed function call or state clause and
excludes package selections, analysis, requirements and other run families; an attempted excluded
family is a corpus-decode tool failure before routing or negotiation. The
product request reader retains ownership of request admission.

In this mode, `expected.value` SHALL be the complete typed
`filament-outcome/1` envelope returned by that route. Comparison SHALL retain
all members, including `result`, every item and its axes, diagnostics, witnesses,
provenance and artifacts. A null `result` alone never establishes a match.
The existing `CallInput` function and value comparison of AC-8 is unchanged.
This interpretation uses FSpec FR-336's consumer-owned `input` kind and typed
`ValueDisposition`; it adds no shared schema field or product wire.

### Native analysis request inputs

For a runtime `analyze` vector, exactly one listed `kind: input` file SHALL
carry an existing source-backed `native-analyze/1` request. The runner SHALL
invoke the public native analyze route, preserving authored identities,
effective caller limits, cancellation and the product's typed admission.
Its registered engines SHALL match the shipped native driver inventory:
the public analyze route's built-in engines and the linked reference hybrid
engine. The complete outcome retains that actual registry as meaningful metadata.
The caller SHALL settle items through the authoritative shared CG
`negotiate_item` operation using the actual manifest, item requirements,
candidates and classified extent. A bounded-only singleton for an unbounded
extent SHALL settle `requires-bound` with diagnostic
`requires_bound/requires-bound` when a finite bound is available, and
`unsupported` with `unsupported_projection/unbounded-extent` when it is not.
The listed-file controls of native run mode also apply to analysis source,
model, snapshot and recording documents. Missing, unlisted or unsafe references,
multiple requests, mixed native modes or a native request mixed with a `call`
input SHALL fail. Malformed input JSON SHALL never fall back to another mode.
Package handoff selection remains outside this adapter's source-backed subset.

The oracle's `expected.disposition: value` SHALL carry the complete typed
`OutcomeDocument` envelope, including root category, result, items, diagnostics,
witnesses, axes, provenance and meaningful metadata. This carrier is independent
of the vector's class. A category-refusal whose root diagnostics are empty and
result is null SHALL retain the actual nested item diagnostic, including its
code, cause, detail and item attribution. The runner SHALL compare the entire
envelope without extracting a diagnostic or inventing a source region or locus.


### Recording analysis subject

The `tool/recording-analysis` subject SHALL use the same injected native analysis
host, `native-analyze/1` intake, listed-file staging, effective limits and
cancellation as `tool/analyze`. It SHALL admit either the listed source program
or the original listed checked-package handoff. Package selection SHALL NOT
compile a source sibling. Missing hosts SHALL refuse before input I/O; duplicate,
unlisted or unsafe request references SHALL refuse before host execution.

The adapter SHALL pass the actual complete native outcome bytes to the shared
strict outcome reader before projection. The original native host operation
retains context-bearing recording-reference validation; the adapter SHALL NOT
construct a second context, parser, evaluator or subprocess. Ordinary
`tool/analyze` SHALL retain its complete-envelope comparison.

The compared recording value SHALL be
`{items:[{request_index,claim_name,recording,obligations,instance_recovery}]}`.
Recording items SHALL retain their native request order. Each `obligations`
array SHALL contain the actual channel-premise, window and compensation rows in
publication order, preserving whole rows, optional-member presence and equal-looking
entries. The adapter SHALL copy actual recording identity and instance-recovery
facts without grouping, repair, normalization or inference of global success.

Only the shared reader's explicit incomplete-input or typed lifecycle-evidence
refusal form SHALL instead project each actual
`{request_index,claim_name,recording,obligations,record}` without
`instance_recovery`. An ordinary completed result with missing required evidence
SHALL refuse. A native failure without an admitted recording payload SHALL retain
its original complete envelope, including catalog cause and typed locus/limit.
Changing any independently authored projected expectation SHALL fail the vector
and its capability, not classify the mismatch unsupported.

### Protocol analysis and recovering CST subjects

The `tool/protocol-analysis` subject SHALL select exactly one listed
source-backed `native-analyze/1` request with exactly one `local-projection`
or `realizability` item. The existing native analysis host, listed-file
closure checks, caller limits and product admission SHALL remain authoritative.
The compared value SHALL project the public outcome's one item as `label`
(its `record.result`), `counterexample_kind`, `deciding_element` and
`trace_position` (from its counterexample and separating witness), and `cause`
(its `record.cause`). Absent counterexample and cause members SHALL be null.
These are harness comparison members, not a new product result wire. The
adapter SHALL retain the complete public outcome bytes separately and SHALL
NOT invoke the internal protocol-analysis record writer. A settled result,
including an inconclusive horizon, SHALL be compared as a value; malformed
or absent owner output SHALL be a tool failure, never an all-null result.

The `tool/parse-cst` subject SHALL parse exactly one listed source through
`ParserContext::parse`, with its source identity, path, bytes and caller's
effective syntax limits. Its compared value SHALL contain
`round_trip_identical` (whether rendering the CST reproduces those bytes),
`recovered` (whether proposed recovery edits exist), and `recovery_loci_valid`
(whether the CST source retains the supplied identity, path and bytes, and
each recovery range satisfies `start <= end <= input byte length`). This
compares explicit source-correspondent loci without fixing the parser's
choice of insertion or deletion strategy. The projection SHALL contain no constant checked-package
member and SHALL neither apply the edits nor admit a semantic package.

The `tool/linked-assembly` subject SHALL admit exactly one listed
`native-compile/1` request whose `request.models` references resolve to at
least two distinct model package identities and whose source, library and model
references all resolve to files listed in the vector. It SHALL run source admission, cross-unit model
assembly and checked-package admission through the public compiler and
model-intake APIs. Its value projection SHALL retain each protocol and role's
selected model package and original member identity in protocol/role order.
A missing linked member SHALL retain the owning typed refusal and original
source region; it SHALL NOT bind to an equal-named member from another package.
Reordering independent source and model rows SHALL preserve each binding. This
route adds no compile, package or model wire.

### Incremental monitor input

The `runtime` / `monitor` adapter covers the self-contained, itemless clause
streams of the published V1-RUN-004 pair. For this input mode the runner
SHALL invoke FR-644's public incremental `command::monitor` with the effective
caller limits and cancellation handle. Neither Driver target preparation
nor provider negotiation is required. Selection follows FR-351's existing
`runtime` rules. Applicability solely to the `monitor` consumer remains
outside FSL's default scope. The `runtime` / `run` batch route remains separate.

Under FSpec FR-311 the runner SHALL use exactly one listed `source` (the
program named by the request), one listed `input` (the original
`native-monitor/1` request) and one listed `bytes` file (the exact JSONL
stream fed to the monitor). The stream supplies input only. The runner
SHALL preserve the original request, source and stream bytes. A schema
violation in the file roles or expected disposition SHALL refuse the corpus
under FR-353-AC-4 before any vector executes.

For a schema-valid vector the runner SHALL check the listed inputs before
calling the monitor. A batch `request.records` member, a Driver-prepared
`request.target` or provider-routed `request.items` SHALL settle that vector
as `tool-failure` with cause `corpus-decode` at the corresponding JSON
pointer, even when the target or items are valid for a different host.
The runner SHALL neither substitute a host or negotiator nor fall back to
another operation. An unlisted dependency SHALL give the same vector
failure at the referring member, identifying the record index for a stream
reference. The runner SHALL NOT open the unlisted file. An unreadable listed
file SHALL give `tool-failure` with cause `input-io` naming the file.
None of these vector failures invokes the monitor or prevents execution
of a valid sibling. A record-local FR-644 refusal during monitoring SHALL
remain an event at its original index with the monitor's continuation
behavior.

The expected disposition SHALL be `value` with exactly two value members.
`exit_code` is this vector's integer command exit from 0 through 255.
`jsonl` is the original UTF-8 output, with zero or more canonical
`filament.monitor-event/1` documents in emission order followed by one
canonical `filament.monitor-summary/1` document. Each document occupies one
line ending in LF, including the summary. The runner SHALL compare the
actual exit and every byte of the output against those members without
parsing and re-encoding the output or normalizing line endings. A
record-local refusal can accompany exit 0.

### Native batch monitor input

For a `runtime` / `run` vector, one listed `kind: input` document whose
format is `native-monitor/1` SHALL select FR-644's existing batch run route.
This is a distinct input mode from a legacy CallInput or a native-run/1
function or state-clause request. Multiple native request documents, a native
request together with a CallInput, or a native request for another operation
SHALL be refused as ambiguous or mismatched corpus input before the operation
runs. Qualification adds no request member, trace format or monitor algorithm.

The selected FR-567 Driver-owned host SHALL invoke the public batch operation
with the same authoritative negotiation and provider assembly used by its
other native operations. The qualifier SHALL NOT instantiate another registry,
select another host, use a subprocess, or use the clause-only adapter's local
no-analysis negotiator for this mode. A missing required host SHALL refuse
before any qualification part executes under FR-567. A request with provider
items SHALL retain their owning settlement path; a request without items SHALL
retain FR-644's rule that it negotiates no item.

Before invoking the host, the qualifier SHALL establish the request's whole
input closure from the vector's listed files: source and library files, model
and object-context documents, the records file, observation snapshot files,
and any selected ledger, resume state or item document. References in the
record file SHALL be checked as well as references in the request. Inline
snapshots remain inline data and observation keys resolve through the request's
observations map; neither becomes an invented file path. Input resolution
SHALL use the existing owner request/record readers and corpus path rules,
without replacing them with a second request or record DTO. An absolute,
parent-traversing, escaping or unlisted reference SHALL be a per-vector
`tool-failure` with cause `corpus-decode` naming its referring member before
the host executes; an unreadable listed file SHALL retain its `input-io`
failure. Malformed request data SHALL retain its owning diagnostic and member
rather than falling through to another input mode. Malformed record data SHALL
retain FR-644's record-local refusal event and continuation behavior; closure
checking SHALL NOT replace that event with a whole-request refusal. Reference
validation does not evaluate snapshots or formulas: a present snapshot that
fails product admission remains the monitor's diagnostic at its actual record
and trace position. Source identities, model selection, record order and bytes,
and effective caller limits SHALL be preserved. No input or corpus file SHALL
be overwritten by staging or a monitor output.

For a completed batch call, the expected Value disposition SHALL compare the
entire FR-644 `filament.monitor-run/1` document returned by the public operation,
using the existing deep expected-value comparison. This includes every ordered
event, its disposition and settlement, the complete summary, any item records
and registry, and all provenance/witness members the owning writers supply.
Absent or null ordinary result values SHALL NOT reduce that comparison to a
null value, a lifecycle outcome, the first event or an extracted truth. The
library entry SHALL retain the public document's bytes. The returned typed
operation outcome and exit category still select the existing settlement
partition; they do not replace the document being compared. A whole-request
operation error SHALL retain its public monitor outcome diagnostic instead of
manufacturing a completed monitor-run document. Unknown or malformed owner
output SHALL fail closed, retaining identifiable unserved observations under
the existing Required-gap rules.

This mapping qualifies the batch requests actually exercised. It does not
establish timed/through preparation or streaming qualification, or extend
FR-644's batch trace kinds with FR-283's separate lasso-document input.

### The replay-request adapter

The runner reads a `replay-request` file with its own decoder in `xtask`,
because FSL has no byte reader for a replay request (FR-071's wire is an
in-process shape, and the corpus encoding is corpus-owned, not a product wire).
The decoder produces a `ReplayRequestWire` and decides
nothing about the request. A document that does not match the closed schema is
a defect of the corpus, so it is a per-vector `tool-failure`; a request that
matches the schema and that FSL refuses is an FSL result and is settled as one.
The adapter is needed independently of any one request member: FR-350-AC-10
requires every in-scope `replay` vector to run, and `xtask` decodes no
`replay-request` file without it.

The published `$defs.ReplayRequest` (the conformance-corpus `schema.json`) has
14 required properties and is authoritative for the corpus encoding. Its
`package` is the whole checked-package v2 document (`$ref
urn:filament:checked-package:v2`), and its `dependencies` is a separate top-level
array of `DependencyEntry` objects with `identity`, `sources` and optional
`refinement_internals`.
The adapter reads the request from those members and FR-071 stays unchanged:

- the package's name, `package.name`, is the proved package's name in the
  request;
- the package's source references are `package.lock.sources` (`DefinitionRef`
  items) and its optional internals are `package.lock.refinement_internals`;
- each `dependencies` entry becomes a dependency entry with its `identity` and
  `sources`;
- `package.contract_version` must be the constant `filament.checked-package/v2`
  the checked-package schema fixes; the complete package retains that value.

A `replay-request` file without `package`, whose `package` is not a
checked-package document, or whose `contract_version` is another value, is a
`corpus-decode` `tool-failure`. The adapter retains the whole raw package as a
flat canonical document, not a package-name wrapper. It requires the genuine
selected artifact, model and dependency evidence and the caller's finite native
read limits; the native checked-package reader admits the complete package.
Its typed refusal keeps the native cause and prefixes its package-relative
pointer with `/package`. No replay result is returned after a failed admission.

The in-process `decode_replay_request` phase remains a bounded input decoder;
it retains the complete raw package and does not claim native admission from
reading its name or lock. In-process replay admits that same complete package
after the existing source/dependency checks and recompilation, using evidence
from that recompilation's admitted models and closure, before evaluation.

A dependency entry is `{identity, sources}` with the schema's optional
`refinement_internals`; absence means no supplied list. It has no
`package_id` or `checked_package` member. The adapter retains a supplied internal
list, and the dependency recompile remains responsible for consuming it.

An obligation's nullable `model` retains the public owner's exact optional
identity: `null` becomes `None`, and a string becomes that exact model identity.
No model identity is synthesized for a function obligation. Supplied
`refinement_internals` are retained as the owner's typed rows and passed to
that root or dependency's semantic check; a list defect retains its genuine
owner refusal. Absence supplies no list. Neither an unsupported classification
nor dropping a list substitutes for this check.

The replay-result owner serializes function results without re-evaluation,
retaining the settled arm, category, optional value, disagreement, witness
record, source regions, named evaluator charges, evaluated limit and complete
pre-call stop context. A function Witness result retains an explicit
`record: null`, because the native function-call settlement has no decisive
occurrence (ADR-031 SW-7); qualification never invents a separating record.
Each supplied stop preserves its original phase,
parameter, event, locus, consumed prefix and typed native cause. Qualification
compares that result envelope and separately retains the public operation's
returned bytes. Native inconclusive results keep their category; only an
actual limit or cancellation is classified as incomplete.

The decoder refuses, as the consumer of FSpec FR-336-AC-8, a
`bytes_path` that is absent, not listed as `kind: bytes` in the vector, absolute
or parent-traversing, and a `stage_limits` key that names no FR-255 setting,
each before the request is constructed.

The published provision-path schema requires an explicit `authority`. Its
absence is a `corpus-decode` schema refusal at the provision's `authority`
locus. The adapter carries a present authority unchanged and never infers one
from a package, dependency or path.

### Specialized native Runtime requests

For a `runtime`/`run` vector, one listed `kind: input` file MAY carry a
source-backed `native-run/1` request selecting exactly one of
`model_based_test` (FR-752), `verification_plan` (FR-1038), or value
`synthesis` (FR-1037). The value-synthesis selection is a declaration whose
grammar and domain are a type, as FR-1037 specifies. This extends Runtime
applicability only for these three selections. They are separate input modes,
not function calls or state-clause requests; the function/clause subset and
the legacy `CallInput`, native analysis, replay and batch-monitor mappings
retain their own admission and result contracts. Package selections, other
native families and state-model or hybrid-plan synthesis gain no
applicability from this extension.

The runner SHALL strictly decode every candidate native request and select
one mode before execution. Multiple requests, multiple selections, a native
request mixed with `CallInput`, malformed JSON or an attempted excluded mode
SHALL fail under the existing corpus-decode rules, never fall back to another
mode. A genuine defect in a selected product request remains the product
reader's refusal; an intentionally excluded consumer mode is not a semantic
refusal oracle for that product.

The runner SHALL resolve and stage the complete listed input closure: the
selected program, models, supported library or extension provisions, and
every initial-state or universe snapshot the selected request reads. This
includes path strings such as `model_based_test.initial` and
`verification_plan.initial`, not only object members named `file`. Each
reference SHALL resolve to its listed input with its authored identity and
relative path preserved. Missing, unlisted, absolute, parent-traversing,
ambiguous or escaping references SHALL fail before the host executes; an
unreadable listed file keeps its input-I/O tool failure. Inline data SHALL
NOT be interpreted as a path. This closure rule admits no new product member
or provision format.

The runner SHALL invoke the selected public Driver host under
[FR-567](FR-567-qualify-fsl-on-the-final-path-the-driver-calls.md), with the
original request path, effective caller limits and cancellation. A plan
execution SHALL use that host's actual negotiation and registered providers,
including the methods its steps select. A clause-only sentinel that refuses
all negotiation, emit-only plan construction, or a private registry SHALL
NOT substitute for plan execution.

The public run operation chooses the returned representation. When
`RunResult.outcome` is present, the runner SHALL retain its complete public
outcome document. When it is absent for these specialized results, the runner
SHALL retain the complete `NativeResult.value` document and the owner's exit
classification, without manufacturing an FR-286 lifecycle envelope:

| Selection | Complete specialized value |
| --- | --- |
| `model_based_test` | The `native-model-based-test-result/1` document, including its `model_based_test` record (FR-752) |
| `verification_plan` | The `verification_plan` wrapper and complete `filament.verification-plan-outcome/v1` document (FR-1038, FSpec FR-824) |
| value `synthesis` | The `synthesis` wrapper and all thirteen members of the `filament.synthesis-outcome/v1` document, retaining nullable members (FR-1037, FSpec FR-823) |

The actual operation and its existing result contract select the carrier and
classification; arbitrary JSON key resemblance does not. A recognized
semantic result with a nonzero exit is not an adapter fault merely because
the exit is nonzero. A genuine command refusal SHALL keep the public
`Operation::Execute` outcome document, its exit, original diagnostic and
pointer, rather than a helper's bare error value or a specialized success
document. Unknown or malformed owner output is a tool failure, not an empty
successful value.

For settlement, `expected.value` SHALL equal the entire parsed public value,
including its outer wrapper, conditional members, retained nulls, actual
identities, evidence, provenance, limits, counters and lineage. The runner
SHALL NOT flatten a plan or synthesis result into analyze items, compare only
one candidate or status, insert empty accounting, or replace the independent
oracle from actual output. Determinism separately retains and compares the
public operation's returned document bytes; it adds no comparison between
JSON whitespace in an oracle file and those output bytes.

### Worked specialized Runtime cases

The following source-backed cases use the existing product contracts. Each
vector lists its complete source, model and snapshot closure; its independent
oracle describes the complete document, not only the facts in this table.

| Case | Required observation and adverse control |
| --- | --- |
| Model-based trace testing | FR-752's Counter has `value: Int[0,5]`, `inc` enabled below 5, `reset` at 5 and unreachable `jam`; `Low` is `value <= 3`. From value 0 with seed 7, `max_cases` 100 and `max_trace_length` 8, retain the four-`inc` failure, replayable 1-minimal trace and real operation coverage. `max_cases:0` or `max_trace_length:0` is the owning member refusal before sampling. The scalar shrinker is not this case, and its `max_value_bits` selection is not added to an all-finite model. |
| Verification-plan execution | Execute FR-1038's source `Release` plan with its actual ConfigVersion model, complete initial snapshot and `max_trace_length:8`. Retain the complete plan inputs and step dispositions, including the refuted `safe` check, each actual method, evidence and dependency result. A seed of JSON string `"7"` or selection `plan:"Nope"` retains its owning typed refusal; a consumer-family rejection or emitted plan alone does not exercise this control. |
| Value synthesis | Over `Digit = Int[0,9]`, `Pick * Pick = 49` selects canonical integer candidate 7 with an independently validated check and the owner's actual explored/work counts, limits and lineage. Retain the complete thirteen-member outcome. Selection `Nope` or `limits.max_work:0` retains FR-1037's genuine selection or bound refusal; a bare candidate 7 is not the expected value. |

The `Release` source used here declares `Never { false }` and `Ready { true }`:
`safe` checks `Never` by `model_based_test` with bound 20, `tested` checks
`Ready` by that method with bound 20, and `timely` checks `Ready` with
`depends [safe]`. The adapter retains that declared edge and the coordinator's
actual dependency result; it does not infer or insert a `requires` edge.
These model-based steps do not themselves need negotiation. A separate
existing negotiated-method plan control under FR-753-AC-5 SHALL reach the
selected host's negotiation callback; retaining only an all-model-based plan
cannot establish that the negotiation path works.

Changing one expected nested trace witness, provenance member, plan step
disposition or synthesis candidate SHALL make the vector fail, even if its
outer status is unchanged.

The shared native-request intake also has a parity caller.
[FR-563](FR-563-run-the-parity-gate-and-fail-on-any-difference-from-the-interpreter.md)
selects function-entry cases only. The recognized `model_based_test`,
`verification_plan` and value-`synthesis` modes are therefore outside that
parity scope and SHALL be counted as not selected, never decoded as function
calls or counted as executed or passed comparisons. This extension adds no
parity backend support or report member. Existing selected function cases
keep FR-563's build, refusal and `unbuildable-case` rules. A successful corpus
comparison never substitutes for a parity comparison that did not run.

### Additional lowering and plan-family modes

A `runtime`/`run` vector MAY select one source-backed `native-run/1`
`tl_lowering` request as a distinct mode, through the existing selected
Driver host. This does not widen the function/clause intake or FR-563 parity.
The public reader owns lowering admission and correspondence support. The
consumer SHALL preserve the complete `native-tl-lowering-result/1` value,
including supported and unsupported records, or the original public Execute
refusal. It SHALL retain original identities, effective limits and cancellation.
Listed input staging and path confinement apply to every selected provision.
The shared lowering selection SHALL be used by execution, host preflight and
parity. After ambiguity and malformed-input checks, a valid exclusive lowering
request is not selected for function parity; mixed selections remain unbuildable.
A readable listed lowering envelope still requires its host when another listed
dependency is unreadable, before any qualification part executes.

The synthesis adapter additionally admits the shared `filament.plan-outcome/v1`
result family under its original `synthesis` wrapper. The product's checked
declaration determines its producer; today both state-model and hybrid plan
synthesis produce this family. Every producer of that format is admitted by
the same rule. A future producer needs its own complete-value control when its
vector is listed. Qualification SHALL discriminate value synthesis and plan
results by typed format, never by field resemblance, source spelling or a new
product interface. Unknown, missing or mistyped formats fail closed. The
existing value-synthesis mode retains its own result contract. No plan result
is converted into value synthesis, a scalar candidate or an analysis item.

Both additive modes compare the entire independently expected typed JSON value
and retain the original canonical operation bytes. A changed material expected
byte fails comparison; this adds no oracle whitespace or JSONL framing rule.
The existing batch monitor mode and AC-32 through AC-36 are unchanged.

### Settlement

If executing a vector panics, returns an internal fault, or cannot read a
file the vector names, then its outcome SHALL be `tool-failure`, holding
the panic message, the fault or the I/O error. If an input file the vector
names is not a valid document of its kind (a `replay-request` file that does
not match `$defs.ReplayRequest`), then its outcome SHALL be `tool-failure`
holding the cause `corpus-decode` and the JSON pointer of the first defect. Otherwise the runner SHALL
settle the vector by the first of these, in this order, that holds:

1. `passed`: the actual result matches the expected disposition. A value,
   verdict or checked package identity matches when it is equal. A refusal
   matches when it has the same catalog code and cause, and the same locus
   when the vector names one. This includes an expected limit refusal
   (a boundary or `incomplete`-class vector) and an expected
   `unknown_required_feature` or `unsupported_projection` refusal.
2. `unsupported`: FSL returned `unsupported_projection` or
   `unknown_required_feature`, holding the code and cause FSL returned.
3. `incomplete`: the vector reached a resource limit, retaining its kind,
   bound and actual charge/count, and the setting or request field through
   which the subject's public contract raises it.
4. `failed`: any other result, holding the expected and the actual result.
   A refusal with the right code and a different cause is `failed`, as is a
   success where a refusal was expected and the reverse.

### Isolation

The runner SHALL settle each vector independently: a `tool-failure`,
`incomplete` or `failed` vector SHALL change no other vector's outcome, and
the runner SHALL continue with the next vector unless the request is cancelled.
Each vector SHALL start with its effective limits and fresh owner-local
counters; a previous vector's counts cannot reduce the next vector's bounds.

### Determinism

For a vector that completes under the same corpus, FSL build, seed and
effective limits, the runner SHALL give the same semantic outcome on every
run. A finite deadline or direct cancellation may stop at a different valid
prefix; the runner preserves the direct `deadline` or `cancelled` cause and
publishes no verdict for that vector. The runner reads no environment
variable or search path to decide a semantic outcome; the deadline owner may
read its monotonic clock only to enforce the configured elapsed-time bound.

The runner SHALL execute the selected vectors one after another on the
calling thread; it starts no thread and runs no two vectors concurrently.
Thread count is therefore not a runner input. Each vector's outcome, and
for a `passed` vector the bytes its subject's entry point returned, SHALL be
the same whatever number of other threads the calling process runs, so
state shared between vectors or between threads cannot change a result.

Settlement compares the subject's typed result with `expected.value`. The
bytes used for determinism are a separate observation and are never substituted
for that expected value. For replay, the adapter SHALL map the FR-072
`ReplayResult` into the FR-323 envelope `{"results":[one FR-072 result]}` for
settlement. Separately, determinism compares the raw FR-286 outcome-document
bytes returned by two executions of the same replay request; those bytes are
compared only with each other, never with `expected.value`.

For a `passed` vector, settlement and determinism use these representations:

| Entry point | Value compared with `expected.value` for settlement | Output bytes compared between repeated executions for determinism |
| --- | --- | --- |
| `compile` | the encoded checked package | the encoded checked package |
| `monitor` | the command exit and exact UTF-8 JSONL output under FSpec FR-311 | the original event and summary bytes including every LF |
| `run` | the typed result defined by its public entry point, including the complete specialized value above when selected | the public document returned by that operation: its [FR-286](FR-286-serialize-every-outcome-as-one-json-outcome-document.md) outcome document or its complete specialized document |
| `replay` | the FR-323 `{"results":[one FR-072 result]}` envelope mapped from the typed FR-072 `ReplayResult` | the raw FR-286 outcome-document bytes |
| `format` | the formatted text | the formatted text |

Vector ids are ordered bytewise on their id strings, as FR-075 orders
`BackendId`s. This is also the ascending vector-id order of the FR-352
report.

The determinism sample of the published FSpec corpus is chosen by rule,
not by a recorded list. Within each capability of the default scope, for
each vector class, it takes the smallest id among the vectors of that class
that the runner executes, that is, those whose own applicability names an FSL
consumer type. A class with no such vector contributes none.

### Required-policy classification

The runner SHALL consume the pinned standard's inventory and policy views
through its published API, including the staged binding preflight of
[FSpec FR-336](ix://agent-ix/filament-specification/FR-336). It SHALL NOT
maintain a private inventory, policy schema, ticket registry or diagnostic
classification table. Inventory membership does not replace the applicability
resolution of [FR-351](FR-351-settle-each-capability-from-its-executed-vectors.md).

The classifier SHALL select its interpretation from the actual subject adapter
and request mode. An ordinary typed successful value is not a native outcome
document merely because user data contains `format`, `category`, `code` or
`items` members. The runner SHALL retain that adapter's existing typed
success/error interpretation. It SHALL invoke the complete native-envelope
reader only for a mode whose public operation returns that envelope.

For an FSL-owned native diagnostic, the runner SHALL reuse the operation's
existing O-16 code/category API. The O-17 refusal-record map does not replace
the unsupported category. For Driver-owned command refusals, it SHALL obtain
the operation owner's classifier through the production host of
[FR-567](FR-567-qualify-fsl-on-the-final-path-the-driver-calls.md). The host
method is `NativeAnalysis::classify_expected(&self, subject:
&crate::qualification::Subject, expected:
&crate::qualification::Expected) -> Option<bool>`. It borrows the existing
expected disposition and the qualifier's existing exact consumer/operation subject;
it returns whether this carrier is a whole policy-eligible unsupported outcome.
Promoting and re-exporting
`Expected` SHALL retain its existing closed value/refusal arms and payloads;
no mirrored request, result or expected-disposition type is introduced.
The callback is a required host method, not a local fallback. No affirmative
owner classification is inferred from a prefix, route name or code string
unrecognized by that owner. Only an unrecognized legacy command-refusal carrier
may consult its Driver owner callback; an unknown native category cannot fall
back to that callback. Classification starts no subprocess and executes no bound
vector.

For each relevant published binding, the runner SHALL perform the standard's
public preflight stage before execution. Only its private-constructed
preflighted wrapper may carry policy permission forward. Absent, unknown or
non-unsupported expected classification refuses preflight; raw metadata cannot
grant permission. This does not require a classifier for an operation outside
the resolved execution scope, and grants that operation no FSL applicability.

For a genuine native envelope, the runner SHALL validate the complete owner
document and resolve the root and every item category through the shared owner
category vocabulary. It SHALL distinguish:

- known unserved facts at the root and at each item;
- unknown or missing classification, retaining every known unserved fact;
- whole unsupported eligibility: a known unsupported root with no items or
  with only known unsupported items, after complete validation.

The normal-build shared entry is `fsl_qualification::qualify::assess_native_outcome(value:
&serde_json::Value)`. It returns the existing types
`(Result<Result<fsl_replay::OutcomeDocumentRead, fsl_replay::OutcomeReadError>,
fsl_foundation::canonical_json::CanonicalJsonError>,
Option<filament_semantic_value::catalog::Category>,
Vec<Option<filament_semantic_value::catalog::Category>>)`: the original canonical
encoding result, complete owner read, root category and every item category in
original order. It SHALL
resolve categories once through the owner's `Category::ALL` vocabulary and
retain recognizable category observations even when the complete read fails.
Callers SHALL establish native-envelope adapter mode before calling it; field
resemblance never establishes that mode. The accessor introduces no native
outcome DTO, new wire or category table.
Any temporary encoding used by the owner reader SHALL leave the authored
oracle and original public-operation bytes unchanged for comparison and
determinism evidence.

A mixed envelope is not whole unsupported. Neither an unsupported first item
nor `result: null` permits skipping the remaining items. Reader failure or an
unknown category grants no policy permission; diagnostic assessment retains
known category facts without admitting a partial document. No item-level
policy binding or normalized envelope is invented.
An operation owner's decoded item diagnostic or result type may retain an
additional known unserved observation where needed; a `Code` or `ItemLabel`
read at its defined native item member does not excuse missing category
validation. The runner SHALL NOT recursively search arbitrary user payloads
for diagnostic-looking strings, and such observations grant no permission
while the root or any item category is unknown.

After real execution, the runner SHALL retain the existing complete oracle
comparison before considering policy. A mismatch keeps its existing nonpassing
settlement. Whole unsupported permission additionally requires the actual
operation-owned classification and the standard wrapper's exact identity and
full-oracle checks. Any-item unserved coverage facts and whole-outcome policy
eligibility SHALL remain separate decisions. Policy does not erase any known
Required item gap, including one in a non-first item or below a refusal root.
The additional qualification consequences belong to
[FR-351](FR-351-settle-each-capability-from-its-executed-vectors.md); class counts
retain the per-vector oracle settlements defined above.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-350-AC-1 | Over a fixture corpus holding one positive compile vector, one positive `run` vector, one `replay` vector and one `format` vector, each with the expected result FSL returns, each vector is `passed` and each ran through its subject's public entry point. | Test |
| FR-350-AC-2 | A refusal vector expecting `ill_typed`/`unit-mismatch` is `passed` when FSL returns that pair, and `failed` when FSL returns `ill_typed`/`type-mismatch`, the failure holding the expected and the actual code and cause. A refusal vector over source FSL admits is `failed`, holding the expected refusal and the actual success. | Test |
| FR-350-AC-3 | A vector that expects a success, which FSL answers with `unknown_required_feature`/`unknown-feature`, is `unsupported`, holding that pair; the same answer to a vector that expects that pair is `passed`. A vector that expects a success, run with an evaluation budget of zero, is `incomplete`, retaining its budget kind, bound, actual count and the subject's setting or request field that raises it, and with the default budget is `passed`. A boundary vector that expects the zero-budget limit refusal, run with a budget of zero, is `passed`. A vector expecting `ill_typed`/`type-mismatch` that FSL answers with `unknown_required_feature` is `unsupported`. A positive compile vector checked under `--limit s3.nodes=0` is `incomplete` naming `s3.nodes`; raising that setting to fit yields `passed`, with actual typed results equal to direct public calls under the same effective limits. | Test |
| FR-350-AC-4 | A vector naming a source file absent from the corpus is `tool-failure` holding the I/O error, and the vectors before and after it in the corpus keep the outcomes they have when it is removed. | Test |
| FR-350-AC-5 | Two runs over the same fixture corpus with the same build and limits give equal per-vector outcomes. Two identical successful vectors, each requiring the full configured budget, both pass in either corpus order. The corpus and its named input bytes are unchanged after execution, including its recorded results and coverage. | Test |
| FR-350-AC-6 | One test starts four child `cargo test` processes over the determinism sample of the published FSpec corpus. Two run with `RUST_TEST_THREADS=1`. Two run with `RUST_TEST_THREADS=2`, and in each of those a second test runs the runner over the same sample at the same time, both starting at one barrier. Each child writes its FR-352 JSON report, and the output bytes of each `passed` outcome, to its own output directory. The parent finds the four reports byte-equal, and for each vector `passed` in all four children, finds its four output byte strings byte-equal. | Test |
| FR-350-AC-7 | The runner's source starts no thread, uses no thread pool or async executor, and calls each vector's entry point only after the previous vector has settled. | Inspection |
| FR-350-AC-8 | For each in-scope legacy `CallInput` `run` vector, FSL adapts the corpus input to the existing FR-100 `Call` and invokes the public runtime with the effective evaluation and supplied-value limits. Arguments retain their authored order and bind to the selected function's declared parameters; a value that cannot be adapted is refused under the corpus adapter or FR-100 admission, never silently dropped. | Test (TC-875) |
| FR-350-AC-9 | For an in-scope `run` vector with object context, FSL admits the selected model and object environment through FR-084/FR-089/FR-106 and resolves any population argument to the binding established by that admission before S6a. Native-run/1 does not gain a population argument wire from qualification. | Test (TC-875) |
| FR-350-AC-10 | For each in-scope `replay` vector, FSL adapts the corpus input to the existing FR-071 `ReplayRequestWire`, supplies its bytes to FR-098, and settles the FR-072 typed result. Byte-path resolution follows FSpec FR-336-AC-8; malformed request data retains the owning refusal and an unreadable named file is a per-vector `tool-failure`. | Test (TC-875) |
| FR-350-AC-11 | The `replay-request` adapter of the runner decodes a vector's `replay-request` file, a closed document of FSpec FR-336 `$defs.ReplayRequest`, into `ReplayRequestWire` member by member as FR-336's mapping states, and gives the result to `fsl_replay::replay`; a corpus whose replay vectors the runner could not decode before this adapter now executes them. | Test (TC-1325) |
| FR-350-AC-12 | The adapter maps each `sources` entry, of the package and of each `dependencies` entry, to its authority and identity as the file states them, with no revision label, and maps the `byte_provision` rows by reading each sibling `bytes_path` file as raw bytes. | Test (TC-1325) |
| FR-350-AC-13 | The adapter maps `object_environment` to the closed `{authority, identity}` identity and refuses a file whose `object_environment` identity carries any other member. | Test (TC-1325) |
| FR-350-AC-14 | A `replay-request` file that does not match `$defs.ReplayRequest` (an unknown member, a missing required member such as a `sources` entry's `identity`, a wrong JSON kind) is that vector's `tool-failure` with cause `corpus-decode` naming the JSON pointer of the defect, and not an FSL refusal. | Test (TC-1325) |
| FR-350-AC-15 | **RETIRED (source-byte integrity removed).** Withdrawn with no replacement. | Test (TC-1325), retired |
| FR-350-AC-16 | A `replay-request` file whose `package` is the checked-package document named `orders` with `contract_version` `filament.checked-package/v2`, whose `lock.sources` holds the one `{authority, identity}` entry `("repo", "orders.fsl")`, and whose `dependencies` holds `{identity: "lib/money", sources: [("repo", "money.fsl")]}`, decodes to a request with package name `orders`, that one source and one dependency entry with `identity` `lib/money` and its one source, and no version member; the same file with `package` removed, with `package` set to the string `"orders"`, with `contract_version` set to `filament.checked-package/v1`, and with the dependency entry holding an extra `checked_package` member is each a `tool-failure` with cause `corpus-decode` and pointer `/package`, `/package`, `/package/contract_version` and `/dependencies/0` respectively. | Test (TC-1325) |
| FR-350-AC-17 | A `byte_provision` row whose `bytes_path` is `missing.bin` (absent from the vector directory), `unlisted.bin` (present but not listed as `kind: bytes`), `/etc/hostname` (absolute) or `../x.bin` (parent-traversing) is a `tool-failure` with cause `corpus-decode` and pointer `/byte_provision/0/bytes_path`, and no request is constructed; a listed `kind: bytes` path is read as raw bytes. | Test (TC-1325) |
| FR-350-AC-18 | A `stage_limits` map holding the key `depth` (no FR-255 setting of that name) is a `tool-failure` with cause `corpus-decode` and pointer `/stage_limits/depth`; the key `s1.input_bytes` with the value `"1024"` decodes to the entry `("s1.input_bytes", 1024)`. | Test (TC-1325) |
| FR-350-AC-19 | A compile vector whose source selects its supplied `model` document passes and retains the public compiler's exact output bytes; removing that model gives the compiler's typed refusal rather than an adapter success. The runner exposes passed operation bytes separately from the FR-352 JSON report. | Test (TC-875) |
| FR-350-AC-20 | The pinned published FSpec package supplies the authoritative fixture bytes; the finite-window `window` group is translated to native temporal source and run through public parse, check, emission authentication and temporal execution. Each case asserts its independently authored outcome, activation, deadline, reason, evidence position and, when present, settlement basis and decision support. Changing an expected outcome reports the case id and the unequal expected and actual values. A missing published fixture fails before any case can pass. | Test |
| FR-350-AC-21 | The finite-window source runner accounts for every fixture case by id as executed or lacking an adapter. Unsupported groups do not count as executed. The window runner is a required conformance selection with a nonzero execution summary; with `FSPEC_FULL_QUALIFICATION` unset, a case that lacks an adapter is listed and does not fail the run; with it set, the run fails while any case of the window runner or of the state-core runner (FR-350-AC-22) lacks a source adapter, while any keyed state-core case of FR-350-AC-23 remains, or while any required source-coverage entry of FR-350-AC-24 remains. Forms outside native source coverage under FSpec FR-322-AC-567 are not registry entries and do not block full qualification. | Test |
| FR-350-AC-22 | The state-core source runner runs every case of the pinned published state-core fixtures through public parse, check, admission and evaluation, compares each case's disposition and refusal code with the fixture, and accounts for every case by id as matched, keyed or failed. A case that does not match, or that cannot execute, fails the run unless a checked-in registry keys it to an open Linear issue and pins its failure reason. A missing published fixture fails before any case runs, and a fixture case present in no account is a failure. | Test |
| FR-350-AC-23 | The ticket-key registry of AC-22 holds, for each keyed case, the case id, one ticket key naming an open Linear issue and the pinned failure reason (the actual disposition and code, or the execution error). A case missing from the registry that does not match fails the run; a registry entry whose case id is in no fixture (stale), whose ticket key is empty, malformed or names a closed issue, or whose case matches the fixture, fails the run; a keyed case that fails with a reason other than the pinned one, or that errors where it pinned a mismatch, fails the run. The registry shrinks only by deleting entries whose cases now match, and the run reports each such entry as removable. A keyed case that still does not match passes the default run and is listed in its summary; only `FSPEC_FULL_QUALIFICATION` set fails the run while any key remains (FR-350-AC-21), so a keyed case is a tracked gap and never a qualified result. | Test |
| FR-350-AC-24 | Every checked catalog operation identity and every FSpec FR-322 node form mapped from complete-V1 source by an FSpec source requirement is emitted by a checked-in native source case or is listed as unproduced with a Linear ticket key. The coverage set excludes forms classified as intentionally no producer and `state`/`snapshot` under FSpec FR-322-AC-567; these forms remain subject to package-reader conformance. Adding a source mapping makes the operation or node form coverage-required, and the listed set shrinks only by adding a covering case. | Test (TC-3218) |
| FR-350-AC-25 | The unproduced list is checked as a whole over the required source-coverage set of AC-24: an operation identity or node form that is neither produced by a case nor listed fails the run; an entry whose operation or node form a case now produces fails the run as stale; an entry with an empty or malformed ticket key fails the run. A listed entry passes the default run and is listed in its summary; only `FSPEC_FULL_QUALIFICATION` set fails the run while any required source-coverage entry remains (FR-350-AC-21). Forms outside native source coverage under FSpec FR-322-AC-567 are not listed and do not block full qualification. | Test (TC-3218) |
| FR-350-AC-28 | Native `ill_typed` is classified non-unsupported by its existing operation-owned O-16 catalog; a known unsupported native code is classified unsupported, and an unrecognized code remains unknown. A genuine Driver unrouted command is classified only through the required host callback over the existing Expected and qualifier-owned Subject types. With that callback absent or unable to classify a bound expected result, preflight fails before any vector or qualification part executes; no local whitelist or subprocess substitutes for it. Unknown native item classification cannot be overridden by a legacy command callback returning true. | Test |
| FR-350-AC-29 | Raw standard policy metadata cannot grant permission before public binding preflight. An ordinary-refusal or unknown expected classification rejects its binding before execution. After preflight, changing code, cause, locus, one nested item or actual success preserves the existing oracle mismatch and grants no permission. Removing the binding revokes permission; its ticket is not a comparison substitute. | Test |
| FR-350-AC-30 | A native envelope with an unsupported second item below a refusal root and null result records that known item gap. Unknown root or other item classification prevents admission or qualification while retaining every known unserved fact. An unsupported root with one successful item is mixed and receives no whole-vector policy permission; a fully validated unsupported root with no items or only unsupported items remains eligible for the standard's whole-vector check. | Test |
| FR-350-AC-31 | A successful typed scalar or record containing diagnostic-looking fields retains its ordinary value result and creates no unserved or unknown-classification gap. The same holds for diagnostic-looking user data inside a native envelope's result. Changing a genuine native root or item category still exercises AC-30; the adapter's carrier mode, not JSON field resemblance, selects the classifier. | Test |
| FR-350-AC-32 | A runtime/run vector carrying one listed native-monitor/1 request over independently authored snapshots of the same counter at 0, 1 and 2 executes through the selected host's public batch route. The complete monitor-run document matches its independent oracle: eventually[0,2] reaching 2 succeeds while eventually[0,1] reaching 2 violates, with their distinct event and summary settlements and observed provenance retained. The compared bytes are the operation's complete document even when it has no ordinary result member. | Test |
| FR-350-AC-33 | Independently changing an expected event's truth/disposition, settlement, trace position, or witness/provenance member makes AC-32's vector failed and retains the unequal complete expected and actual documents. A change to a summary item record also fails comparison for a request carrying provider items. Comparing only a null result, first event, lifecycle category or summary truth cannot pass these controls. | Test |
| FR-350-AC-34 | Removing or unlisting each referenced source, model, object-context, records or snapshot file refuses before the host executes, naming the referring member and preserving the specified corpus-decode or input-io failure. Absolute, parent-traversing and escaping paths likewise refuse. The record stream's snapshot keys are checked against the request's observations map; valid inline snapshot data is not interpreted as a path. Malformed requests, duplicate/ambiguous native requests and mixed CallInput/native requests cannot execute another input mode. | Test |
| FR-350-AC-35 | A valid listed snapshot at the second trace position that fails the owning snapshot admission produces the public monitor diagnostic at that position and record, with its owning cause/member retained in the complete batch document. It is neither a temporal Boolean result nor an unrelated source error. This control uses the batch route's actual snapshot-refusal constructor; FR-283's separate empty-loop document refusal does not substitute for it. | Test |
| FR-350-AC-36 | Under the same selected host, existing legacy function, native-run state-clause, native analyze and replay controls retain their previous complete results. A monitor request with provider items uses that host's existing negotiation and records all item settlements in its summary; a request without items invokes no negotiator/provider. A missing host refuses before any qualification part. The public operation receives unchanged authored source/model identities and effective caller limits, and no second host, registry or subprocess is used. | Test |
| FR-350-AC-37 | Exactly one listed source-backed native model-based-test, executing verification-plan or value-synthesis request selects its specialized Runtime mode. Every selected program, model, extension, initial and universe file is staged with its real identity and relative path. Removing or unlisting each reference, supplying an unsafe path, malformed or duplicate request, mixed selectors or a legacy call beside it prevents host execution with the owning corpus-decode or input-I/O failure; valid inline data is not a path. Existing function, clause, analyze, replay and monitor controls retain their respective modes and results. | Test |
| FR-350-AC-38 | The worked Counter/Low request reaches the public model-trace tester and matches its independent complete native-model-based-test-result/1 value, retaining the four-inc replayable minimal counterexample and actual operation coverage. Its zero max_cases and zero max_trace_length controls keep the genuine product member refusal, and do not pass by hitting an excluded-family guard or scalar shrinker. | Test |
| FR-350-AC-39 | The worked Release request executes the selected plan with its actual source, model and initial snapshot, max_trace_length 8 and the selected host's provider assembly. The full verification_plan wrapper, inputs, methods, step dispositions, evidence and actual declared dependency results match the independent oracle. Its string seed or missing-name selection gives the genuine public Execute refusal document; emitted plan syntax alone establishes no executed result. A negotiated-method plan control additionally reaches the real selected negotiation callback. | Test |
| FR-350-AC-40 | The worked Pick request independently checks canonical integer candidate 7 for square 49 and matches the whole synthesis wrapper and thirteen-member outcome, including actual explored/work counts, limits, lineage and nulls. Missing declaration or zero work bound retains the owning public Execute refusal document. A bare 7 or a generator-only assertion cannot satisfy comparison. | Test |
| FR-350-AC-41 | Independently changing an expected retained trace witness, provenance member, plan step disposition or synthesis candidate fails full-value comparison although the outer status is unchanged. Real conditional members and nulls are preserved. Two equal executions retain their actual complete public document bytes for determinism; an absent lifecycle outcome on a valid specialized success is not a tool failure and never causes a fabricated lifecycle wrapper. | Test |
| FR-350-AC-42 | In a fixture holding one valid function-entry vector and one valid vector of each recognized specialized family, the shared parity caller builds only the function case and reports the three specialized vectors not selected under FR-563. No function call, executed comparison, parity PASS or unbuildable finding is attributed to those three specialized modes. Selected defective function cases retain their existing unbuildable-case behavior; corpus equality does not establish specialized parity. | Test |
| FR-350-AC-43 | Every vector whose subject is `tool/prove`, `tool/analyze`, `language/export`, `tool/protocol-analysis`, `tool/recording-analysis`, `tool/parse-cst`, `tool/linked-protocol`, `tool/linked-assembly`, `tool/planner-settlement`, `tool/composition-analysis` or `tool/protocol-refinement` executes instead of being skipped; no vector of those subjects settles `uncovered` because of its subject. Each pair is claimed in one table that the runner dispatches from, so a later subject adds its pair in one place. | Test |
| FR-350-AC-44 | A `tool/prove` vector runs its one listed `native-prove/1` request, else its one listed `source` file as the operand, through the public prove route (`prove_with_limits`) under the effective limits and compares the settled outcome's first diagnostic, else its result, with the category's exit code as `exit_code`, to the authored expectation as a value. A corpus expectation that the route no longer gives settles `failed`, never `unsupported`; the runner simulates no route it does not call. A prove request that negotiates claim items, or a vector with no request or source, is a corpus-decode failure. A `tool/analyze` vector runs the same native analyze route as AC-27. | Test |
| FR-350-AC-45 | A `language/export` vector carrying one listed `native-run/1` request with an `export` member runs the public explicit-export route and matches its authored value or refusal; a request without an `export` member, or a vector with no request, is a corpus-decode failure. | Test |
| FR-350-AC-46 | Every `(consumer_type, operation)` pair of the pinned published fixture is executed by an adapter or named, with a reason, in the runner's out-of-scope list; a pair in neither fails the test. `tool/generate` is listed out of scope because its public route needs a driver-owned `GenerateExecutor` (lowering and backend dispatch) that FSL does not supply. | Test |
| FR-350-AC-47 | Changing one expected member of a `tool/prove`, `tool/analyze` or `language/export` vector in a copy of the fixture settles that vector `failed` and the capability `failed`, not `unsupported`. | Test |
| FR-350-AC-48 | Qualification requires an authored `positive` and `refusal` vector for every `coverage.primary` capability in scope, counted from the corpus whether or not a selected subject executes it. A capability with none of a required class reports a gap `{capability, class, code: "missing-required-vector"}` in its row's `gaps` (printed in text output too), apart from the per-class `selected`/`executed`/`unexecuted` counts, and settles `incomplete` instead of `passed` (a worse outcome or `uncovered` is kept). `deciding_vector_ids` names vectors only, so it is empty when a gap is the sole reason; readers use `gaps`. The pinned fixture authors both required classes for V1-TOOL-010; removing its generate-refusal vector reports a refusal-class gap, while adding an authored refusal vector counts even when its subject is not executed. A corpus copy without `V1-SRC-001-positive` does not settle V1-SRC-001 `passed`. | Test |
| FR-350-AC-26 | A runtime `run` vector carrying one listed `native-run/1` function-call or clause request invokes the public command route and matches an independently authored complete `filament-outcome/1` envelope. Mutating an expected item's truth or settlement, or any emitted witness or provenance member, fails even when top-level `result` is null. Missing, unlisted or unsafe source, model and snapshot references, multiple requests and a native request mixed with a `call` input fail before execution. Authored identities and effective caller limit overrides are preserved; legacy AC-8 function/value vectors retain their behavior. | Test |
| FR-350-AC-27 | A runtime `analyze` vector carrying one listed source-backed `native-analyze/1` request executes through the public native analyze route and matches its independently authored complete typed outcome envelope. A category-refusal with only a nested item diagnostic preserves that diagnostic's actual code, cause, detail and item attribution. Mutating item truth or settlement, a nested diagnostic, witness or provenance member fails comparison while root result remains null. Missing, unlisted or unsafe source, model, snapshot or recording references, mixed native modes, multiple requests, call inputs and malformed requests fail under existing file and limit controls. Authored identities, effective caller limits and cancellation remain owned by the native route; AC-8 and AC-26 retain their closed subsets and behavior. | Test |
| FR-350-AC-60 | A `tool` vector whose operation is `read-result` and whose single `input` file is a typed result document passes the file's exact bytes to the strict `native-run-result/2` reader, with explicit unbounded reader limits (the caller limits have no member for it). An admitted document settles as a value equal to the whole document read back: a protocol-analysis record is re-encoded from its typed record. A clause record has no public re-encoder, so its value is the admitted input document and the vector proves admission only, not that each member decoded correctly. A refused document settles as a refusal. Changing any one expected member makes the vector failed, never unsupported or passed. | Test |
| FR-350-AC-61 | A document whose identifier is `native-run-result/1`, or has none, refuses with code `unknown_wire`, cause `unsupported-version` (FR-014-AC-3, FR-352-AC-2) and `details.member` `format`. Every other reader refusal carries code `invalid_runtime_input`, the fixed harness cause `read-refused` and, as a harness projection, `details.member` set to the member the reader names (the last segment of its path; a missing analysis-key member by its path), and none when the reader names none. A vector is compared on code and `details.member` only; the cause is never the library error kind. | Test |
| FR-350-AC-62 | A `read-result` vector that lists more than one `input` file settles `tool-failure` with the runner's `qualification_input` / `corpus-decode` failure and never calls the reader; a failure to re-encode an admitted protocol record is a `qualification_fault`, not `corpus-decode`. | Test |
| FR-350-AC-63 | A `tool` vector whose operation is `refinement-gate` carries one listed `refinement-gate/1` request naming `gate` `versioning` or `layering` and its `entries`, each the gate's existing `pair.json` or `entry.json` document, with every other listed file staged beside each entry at its corpus-relative path. The adapter runs `xtask::refinement::versioning::run` or `layering::run` over the staged entries and compares the typed gate result, projected so that no staging path, defect text or gate-internal label is a member: each case is named by the request's own source identities (and, for layering, parent and child layers); a versioning selection is the function name with positional tagged input values; a pair or case that cannot be compared keeps its name, result `tool failure`, the verdict and exit 30. The projection covers, for `versioning`, every case entry, the verdict and the exit code; for `layering`, every case, edge and layer result and every tool failure of the supplied entries, with the verdict and exit code derived from those results alone (missing-edge, distinguishing-unit and layer-witness coverage failures for items the request does not supply name no supplied entry and are omitted). A report is a typed result even when its verdict is a violation or tool failure; it is never reported as `unknown_required_feature` or `unsupported_projection`. Staged paths in the report are relative to the staging root. Changing any one member of an expected case entry, the verdict or the exit code makes the vector `failed`. A missing, duplicate or malformed request, a path member of an entry (`prior`, `superseding`, `parent`, `child`, `unit`, `packages`, `dependencies`, `observations`) that is unsafe, absolute, `repo:`-prefixed or not a listed file (the gate reads only listed bytes; no repository checkout is staged), or a `gate` other than `versioning` or `layering` is a `tool-failure` with cause `corpus-decode`. | Test |
| FR-350-AC-64 | A `tool` vector whose operation is `qualify-corpus` and whose listed `qualify-corpus/1` request has mode `admit` removes each JSON-pointer member named by `remove` from a copy of the listed `corpus` input, canonicalizes the copy and asks the runner's own corpus preflight (its schema, canonical-encoding and semantic checks) to admit it. The preflight reasons are one shared type, read by the CLI message and by this adapter. The result is `{"admitted": true}`, or `{"admitted": false, "refusals": [...]}` holding each preflight reason in order as structured members (`instance` pointer, schema `keyword` and, for a missing required member, `missing`), never message text (a refusal that is not a schema refusal is `{"instance": "", "keyword": "unreadable"}`, `"not-canonical"` or `"semantic"`); the unmutated published corpus is admitted and the copy without `class` on vector index 0 is refused as `{"instance": "/vectors/0", "keyword": "required", "missing": "class"}`. A pointer that names no member is a `tool-failure` with cause `corpus-decode` and the pointer of the removal. The adapter does not execute any vector of the copy. | Test |
| FR-350-AC-65 | A `tool` vector whose operation is `qualify-corpus` and whose listed `qualify-corpus/1` request has mode `scope-report` supplies, per named scope, each required vector with a status of `passed`, `failed`, `unsupported` or `unexecuted`, and the result lists per scope `complete` (true only when every listed vector is `passed`) and its `gaps` (each non-passed vector with its status), in the request's order, so that a gap in one scope leaves every other scope's completion unchanged (FSpec FR-311-AC-2). A vector the request takes from the corpus (the default) must exist there and list the scope's name among its applicable consumer types; a vector marked `"source": "supplied"` is not looked up. An unknown status, an empty scope, an unknown corpus vector or one not applicable to the scope is a `tool-failure` with cause `corpus-decode` and the pointer of the defect. | Test |
| FR-350-AC-66 | A `tool/protocol-analysis` vector selecting one local projection reaches the public native analysis operation and compares its result label, counterexample kind, deciding element, decimal trace position and settlement cause as specified above. Independently authored positive, refuted and horizon cases retain their distinct results. Changing an expected witness position makes the vector and capability failed. A missing or duplicate request, more than one requested item, an item kind outside the two protocol-analysis kinds, or an unlisted reference is a corpus-decode tool failure before host execution. | Test |
| FR-350-AC-67 | A `tool/protocol-analysis` realizability vector compares the same public item projection for independently authored positive, refuted and horizon cases. The request preserves the distinct JSON-encoded strings `null` and `[]` in its realizability-only `options.role_knowledge` and `options.environment`; it neither adds these options to local projection nor substitutes default premises. Changing an expected counterexample kind or cause makes comparison failed. | Test |
| FR-350-AC-68 | A `tool/parse-cst` vector over a complete source with retained trivia reports byte-identical round trip, recovered false and valid recovery loci. Removing its final closing brace preserves byte-identical round trip, reports recovered true and retains valid recovery loci. Foreign source ownership, an inverted range or a range beyond input bytes makes recovery_loci_valid false. Changing expected recovered or recovery_loci_valid makes the vector and capability failed. Multiple source inputs fail as corpus-decode, and fatal source or limit diagnostics retain the public parser's typed result. | Test |
| FR-350-AC-81 | A tool/export-bindings vector selects through the shared subject table and ordinary applicability/scope path, compiles its one listed source and listed Semantic IR models under the original effective CallerLimits with one operation-local cancellation token shared across the stages, decodes its one listed input as an ordered array of the shared OccurrenceWire type, and invokes FR-307's production export once for those occurrences. The complete compared items retain request order, original occurrence identities, all bound keys and lexical binding values, or the original missing_declaration/missing-name refusal with every unbound key and owning model. ConfigVersion bump and ParentOrder are both bound with the object/population relation; the object-only relation preserves bump's binding while refusing only ParentOrder's exact population. A source-checked Updated postcondition with an object-only relation refuses with population then operation frame, both owning model identities and no partial bindings; dropping either missing entry or reversing them fails comparison. Its fully bound companion retains the frame's declaring package/type, operation, function, receiver and parameter mappings; mutating a lexical value while retaining bound status fails comparison. Repeated, reordered and unknown selectors preserve independent sibling results; an element-free item is bound with no bindings. Complete independently authored expected values pass ordinary vector and capability settlement; mutating an expected binding, key, model owner or occurrence fails both settlements with unchanged outer status. Executable-pair coverage includes this pair while language/export and tool/generate retain their separate boundaries. Malformed selector wires, duplicate JSON members, ambiguous source/input files and unsafe or unlisted files refuse through the existing corpus intake. Source/check/emission failures keep their original typed outcome, and internal export faults remain tool failures. This adapter emits no implementation code and claims no backend execution. | Test |
| FR-350-AC-82 | The two published V1-RUN-004 vectors execute through the incremental monitor with the original listed inputs and effective limits. The positive stream settles Reaches true and Never false at step 3 with exit 10. The refusal stream exits 0 with record index 4 refused, five records, one refusal and two covered positions. Both match their own complete output including the summary and its LF. | Test |
| FR-350-AC-83 | A missing, duplicate or additional file role fails corpus preflight with the validator instance path, exit 2, no vector execution and no verdict. In separate schema-valid cases a batch records member, a valid inline target with monitor.max_activations supplied and valid inline provider items yield vector tool-failure with cause corpus-decode at /request/records, /request/target and /request/items respectively. An unlisted request or stream dependency yields corpus-decode at the referring member, including the stream record index where applicable, even if the file exists. An unreadable listed file yields input-io naming the file. Each vector failure skips the monitor for that vector and leaves a valid sibling executing and passing. AC-82's record refusal instead remains a monitor event. Monitor-only selection under FR-351 and runtime/run batch execution are unchanged. | Test |
| FR-350-AC-84 | Independently changing the expected exit, removing, adding, reordering or mutating an output line, or losing the final LF prevents a match. A schema-valid mismatch settles failed. Preflight rejects an invalid disposition, missing or additional result member, non-integer or out-of-range exit, or non-string, empty, CR-containing or unterminated expected stream. | Test |
| FR-350-AC-85 | A handle tripped before dispatch of a selected operation without a cancellation parameter executes no vector. Cancellation at a vector boundary prevents the next dispatch, and cancellation on return from the last vector suppresses the completed results. Each returns Error::Cancelled with the original cause, Code::Qualification, exit 2 and a message identifying cancellation, with no verdict, report or partial output. | Test |
| FR-350-AC-86 | In separate runs, tripping the supplied handle during incremental monitoring and during a second cancellable adapter stops the active operation through that handle. Each qualification returns Error::Cancelled with the original cause, Code::Qualification, exit 2 and a message identifying cancellation, with no verdict, report or partial output. | Test |


| FR-350-AC-69 | A tool/linked-protocol vector compiles its original native source array and reads the emitted package using evidence from its listed models. Its ordered protocol/role projection retains the original model_member package and node strings. A missing role type retains the typed refusal's role, context, source owner and byte region. Reordering source/model listings preserves ownership; substituting an expected foreign package or member fails comparison. | Test |
| FR-350-AC-70 | A tool/planner-settlement vector admits its full FR-492 request through the original admitted analyze operation and selected effective composition, retaining the bound declaration, effective profile policy, original cumulative native ledger and complete original request references/settings. Its semantic projection retains all slot outcomes and discharge sources. Wrong source-authorized assumptions and mismatching embedded full request/result pairs retain their distinct typed refusal pointers. | Test |
| FR-350-AC-71 | A tool/composition-analysis vector compares the actual public native cycle disposition, ordered cycle members and absent backend/basis, alongside its independent Local result. Changing the expected cycle cause or a discharge pool index fails comparison. No supplied premise authorizes another declaration or operation. | Test |
| FR-350-AC-72 | A tool/protocol-refinement vector reaches actual native admission, checking and replay and compares label, proof basis, certification, settlement basis, typed failure and actual typed replay status/cause/limit. Source and genuinely admitted-package routes agree for the independently authored CAS and lost-update cases; a changed expected failure position fails comparison. No Boolean or result label supplies replay authority. | Test |
| FR-350-AC-73 | A tool/linked-assembly vector's `request.models` references resolve to at least two distinct model package identities through public model intake; it compiles and reads the checked package, and compares each selected role member's original package and node identity. Equal local port names across packages remain distinct; an unresolved port retains its typed source-owned refusal. Reordering independent listed units preserves each binding; substituting the expected package/member makes comparison fail. | Test |

| FR-350-AC-74 | A tool/recording-analysis vector invokes the original injected native analysis host with its listed source or genuine checked-package handoff, original request paths, selected recording identity, effective limits and cancellation. A missing host refuses before input I/O; duplicate requests, duplicate listed paths, unlisted dependencies and absolute or parent-traversing source/package references prevent host execution. Package vectors never compile a source sibling; ordinary tool/analyze keeps its complete outcome envelope. | Test |
| FR-350-AC-75 | After shared strict outcome reading and the host's original-context recording validation, recording-analysis compares native recording items in request order with actual request_index, claim_name, recording identity and instance_recovery. Its obligation subsequence retains each complete channel-premise/window/compensation row in publication order, including equal-looking rows, witnesses, attempt outcomes and actual optional-member presence. Independent pending/violated rows never infer global success; changing any expected selected identity, verdict, order or summary fails vector and capability comparison. | Test |
| FR-350-AC-76 | Only explicit incomplete-input and precisely typed lifecycle-evidence-refusal recording dispositions admitted by the shared strict reader replace instance_recovery with the actual native record, retaining actual raw obligation rows. Missing required witness, attempt outcomes or summary on ordinary completed output refuses before comparison; no null/empty/default summary is inserted. Native failures without an admitted recording payload retain their complete original catalog-coded envelope and typed member locus/limit. | Test |
| FR-350-AC-77 | A listed source-backed lowering request executes through the selected host with original identities, limits and cancellation, retaining its complete native-tl-lowering-result/1. Low retains formula G[0,3] p0 and its atom; requesting origin-complete-history retains the real unsupported direction classification and no formula. Genuine request failure retains its complete public Execute outcome. | Test |
| FR-350-AC-78 | Execution, preflight and parity share distinct lowering intake. After ambiguity, malformed-input and listed-file checks, valid exclusive lowering is NotSelected for parity; mixed function/lowering or malformed selections remain unbuildable. In a mixed corpus one function builds while lowering and plan are unselected with no findings or comparisons for either. A readable lowering envelope with a missing listed dependency and no host refuses before any qualification part. Missing, unsafe or unlisted references retain their ingress failures with a host. Changing an expected formula or atom byte fails vector and capability comparison. | Test |
| FR-350-AC-79 | The source-backed state-plan policy case runs through the existing selected host and compares its complete synthesis wrapper and filament.plan-outcome/v1, retaining plan, replayed states, objective, certificate, certification, limits, counters and actual conditional/null members. The policy excluding value 4 yields the optimal certified plan through 1,2,3,6,7,8; missing policy retains the original missing_declaration/missing-name outcome at /request/synthesis/policy/0. | Test |
| FR-350-AC-80 | The typed result format admits every producer of the shared plan family, including state-model and hybrid planning, while retaining the original value-synthesis contract. A genuine hybrid control compares its complete wrapper; changing an expected retained hybrid member fails comparison. Unknown, missing or mistyped formats fail closed. Changing a state-plan operation/state/certificate byte fails vector and capability comparison with unchanged status. Original closure, ambiguity and function-parity boundaries remain. A future producer needs its own control when its vector is listed. | Test |

## Dependencies

- FSpec FR-311 (qualification behaviour), FR-336 and interface_019 (the
  corpus and its vectors).
- [FR-096](FR-096-stage-limits-refusal-records-and-readers-carry-a-locus.md)
  (stage limits and catalog-coded refusals the comparison reads).
- [FR-351](FR-351-settle-each-capability-from-its-executed-vectors.md)
  settles each capability from these outcomes.

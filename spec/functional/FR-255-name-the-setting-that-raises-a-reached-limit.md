---
id: FR-255
title: "Name the setting that raises a reached limit, at every entry point"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-027
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-030
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-014
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-096
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-098
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-010
    type: traces_to
  - target: ix://agent-ix/filament-specification/FR-146
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-126
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-166
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-184
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-191
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-194
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-203
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-209
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-225
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-239
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-245
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-247
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-250
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-297
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-312
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-640
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-810
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-1015
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-254
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-315
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-531
    type: references
---
# FR-255: Name the setting that raises a reached limit, at every entry point

## Description

A limit outcome SHALL tell the caller everything needed to run the input
again under a larger limit (ADR-030 D-3). Every configurable resource limit
of FSL's front end and engines has one stable setting name. The same name
raises the limit from the library, from a replay request (the settings replay
consumes, see "Lifecycle caller-limit coverage") and from the driver CLI
(`quire`, ADR-029 CB-1), which exposes the caller limits through FSL's
settings operation, wherever that entry point takes the setting. Every
`stage_limit_exceeded` outcome names the
limit, its value and its setting. Each execution budget under
`filament.value.accounting/v1` also has a setting name, `accounting.` and its
counter name (see Accounting setting names), and a reached budget names it.

The ecosystem rule that depth is never a limit kind, and that a reached
limit names how to raise it, is FSpec's (ADR-030 D-1; FSpec FR-460 and
FR-461). This requirement specifies how FSL's
compiler, readers and engines carry it.

### Resolved limit views

The resolved bounds of one resource group SHALL have one declared data type
shared by its callers and engines. An envelope may combine that type with
other groups, but SHALL NOT copy its members or keep a positional array with
the same bounds. Its defaults and setting-name mapping SHALL come from the
shared type. Request overlays and independently checked resource allowances
remain distinct from a resolved view.

## Setting names

A setting name follows FSpec FR-461's naming rule. The table is the set of
names accepted by FSL's settings operation and the entry points that expose
each bound, and lists every limit of the
requirements named below. Each row's default is the published default a
caller gets when it does not configure the limit (ADR-014 §2, "inherited"),
except a row marked "required caller-supplied value", which has no default
below the outer caller.
Every limit has no ceiling beyond the width of the quantity it bounds: a
caller raises or lowers it, and the value is used as given (a limit over a
`u32` quantity, `model.sequence_maximum`, takes at most `u32::MAX`; FR-506). The requirement that owns each limit defines its counter:
NFR-001 (`s1.*`; FR-762 for `s1.diagnostics`), NFR-011 (`s3.*`), FR-082 (`environment.*`), FR-260 (`intake.*`), FR-297 (`inspect.*`), FR-298 (`render.*`),
NFR-012 and FR-506 (`model.*`, `admission.*`), FR-106 (`observation.*`), FR-523 (`temporal_evidence.*`), FR-111
(`library.*`), FR-099 (`dependency.*`), FR-098 (`replay.*`), FR-264 (`i2.*`, `emit.*`), FR-1015 (`export.*`),
FR-003 (`format.*`), FR-294 (`prepare.*`), FR-101 (`explore.*`), FSpec FR-834 and FSL FR-280 (`generate.*`), and NFR-130 (`evaluation.live_occurrences`). Analysis
engine limits and the typed inspection operation's limit have their own table
(Engine limit setting names).

| Setting | Stage | Limit kind | Library field | Default |
| --- | --- | --- | --- | --- |
| `extraction.source_bytes` | S0 | input bytes | `fsl_source::SourceReadLimits.source_bytes` through `CheckLimits.extraction`; a library caller can change it, while `check --markdown` uses the default and exposes no override | 1048576 bytes |
| `extraction.lines` | S0 | line count | `fsl_source::SourceReadLimits.lines` through `CheckLimits.extraction`; a library caller can change it, while `check --markdown` uses the default and exposes no override | 4096 lines |
| `s1.input_bytes` | S1 | input bytes | `fsl_cst::SyntaxLimits` source bytes | 1048576 bytes |
| `s1.tokens` | S1 | token count | `fsl_cst::SyntaxLimits` tokens | 100000 tokens |
| `s1.nodes` | S1 | node count | `fsl_cst::SyntaxLimits` nodes | 50000 nodes |
| `s1.work_units` | S1 | work budget | `fsl_cst::SyntaxLimits` parser work | 288 units per significant token, plus 288 |
| `s1.diagnostics` | S1 | diagnostic count | `fsl_cst::SyntaxLimits` reported syntax diagnostics (FR-762; reaching it cuts the report and keeps the refusal) | 100 diagnostics |
| `s3.nodes` | S3 | node count | `CheckingLimits` nodes | 100000 units |
| `s3.input_bytes` | S3 | input bytes | `CheckingLimits` declaration preimage bytes | 16777216 bytes |
| `s3.work_units` | S3 | work budget | `CheckingLimits` work budget | 16777216 units |
| `s3.rational_bits` | S3 | rational bits | `CheckingLimits` rational bits | 65536 bits |
| `s3.decimal_scale` | S3 assembly | work budget | `AssemblyLimits` decimal scale | 4096 digits |
| `s3.decimal_literal_scale` | S3 | work budget | `AssemblyLimits` decimal literal limits (`DecimalLiteralLimits` scale), carried onto the package declarations and into checking | 65535 digits |
| `s3.decimal_literal_scale_total` | S3 | work budget | `AssemblyLimits` decimal literal limits (`DecimalLiteralLimits` total per checked package), carried onto the package declarations and into checking | 1048576 digits |
| `environment.ancestor_steps` | S3 type-environment admission | edge count | `TypeEnvironmentLimits` ancestor_steps | 16777216 edges |
| `environment.work_units` | S3 type-environment admission | work budget | `TypeEnvironmentLimits` work_units | 16777216 units |
| `intake.input_bytes` | I1 semantic-IR intake | input bytes | the intake limits' document bytes | 67108864 bytes |
| `model.declaration_records` | model normalization | node count | `ModelNormalizationLimitsV1` declaration_records | 100000 records |
| `model.sequence_maximum` | model intake | collection maximum | the largest declared collection maximum model intake admits (FR-506) | 10000 items |
| `model.derivation_facts` | model normalization | node count | `ModelNormalizationLimitsV1` derivation_facts | 1600000 facts |
| `model.effective_declarations` | model normalization | node count | `ModelNormalizationLimitsV1` effective_declarations | 1600000 declarations |
| `model.dispatch_candidates` | model normalization | node count | `ModelNormalizationLimitsV1` dispatch_candidates | 1600000 candidates |
| `model.work_units` | model normalization | work budget | `ModelNormalizationLimitsV1` work_units | 16777216 units |
| `model.ancestor_steps` | model normalization | edge count | `ModelNormalizationLimitsV1` ancestor_steps | 16777216 edges |
| `model.family_steps` | model normalization | edge count | `ModelNormalizationLimitsV1` family_steps | 16777216 edges |
| `progress.covered_positions` | progress ledger | node count | the `ProgressLedger` capacity for covered positions (FR-502) | 1000000 positions |
| `temporal_evidence.formula_nodes` | temporal evidence call | node count | `TemporalEvidenceLimits` formula nodes | 100000 nodes |
| `temporal_evidence.instances` | temporal evidence call | node count | `TemporalEvidenceLimits` instances | 10000 instances |
| `temporal_evidence.positions` | temporal evidence call | node count | `TemporalEvidenceLimits` positions inspected | 1000000 positions |
| `temporal_evidence.valuations` | temporal evidence call | node count | `TemporalEvidenceLimits` valuation lookups | 1000000 lookups |
| `temporal_evidence.captures` | temporal evidence call | node count | `TemporalEvidenceLimits` retained captures | 100000 captures |
| `temporal_evidence.support` | temporal evidence call | node count | `TemporalEvidenceLimits` retained support | 1000000 pairs |
| `temporal_evidence.history_span` | temporal evidence call | tick count | `TemporalEvidenceLimits` history span | 18446744073709551615 ticks |
| `temporal_evidence.evaluation_steps` | temporal evidence call | work budget | `TemporalEvidenceLimits` evaluation steps (`temporal.visit`) | 1000000 units |
| `temporal_evidence.lineage` | temporal evidence call | node count | `TemporalEvidenceLimits` result lineage | 1024 results |
| `temporal_evidence.visited` | temporal evidence call | work budget | `TemporalEvidenceLimits` visited units | 2000000 units |
| `temporal_evidence.request_bytes` | temporal evidence call | input bytes | `TemporalEvidenceLimits` request bytes | 8388608 bytes |
| `temporal_evidence.result_bytes` | temporal evidence call | input bytes | `TemporalEvidenceLimits` result bytes | 8388608 bytes |
| `temporal_evidence.member_bytes` | temporal evidence call | input bytes | `TemporalEvidenceLimits` longest member bytes | 1048576 bytes |
| `admission.population_members` | population admission | node count | `PopulationAdmissionLimitsV1` population_members | 100000 members |
| `admission.work_units` | population admission | work budget | `PopulationAdmissionLimitsV1` work_units | 16777216 units |
| `admission.ancestor_steps` | population admission | edge count | `PopulationAdmissionLimitsV1` ancestor_steps | 16777216 edges |
| `observation.input_bytes` | observation admission | input bytes | `ObservationLimits` document bytes | 1048576 bytes |
| `observation.objects` | observation admission | node count | `ObservationLimits` objects per document | 10000 objects |
| `observation.values` | observation admission | node count | `ObservationLimits` values per document | 100000 values |
| `library.definitions` | library resolution | node count | `PackageLimits` definitions | 4096 definitions |
| `library.dependency_edges` | library resolution | edge count | `PackageLimits` dependency edges | 16384 edges |
| `library.artifact_bytes` | library resolution | input bytes | `PackageLimits` artifact bytes | 16777216 bytes |
| `library.single_artifact_bytes` | library resolution | input bytes | `PackageLimits` single artifact bytes | 1048576 bytes |
| `dependency.libraries` | S4 source resolution | node count | `DependencyLimits` libraries | 4096 libraries |
| `dependency.import_edges` | S4 source resolution | edge count | `DependencyLimits` import_edges | 16384 edges |
| `dependency.source_bytes` | S4 source resolution | input bytes | `DependencyLimits` source_bytes | 16777216 bytes |
| `identity.input_bytes` | identity encoding | input bytes | `AssemblyLimits` identity (`IdentityLimits` input_bytes), carried into checking, bundle linking and exploration keys | 16777216 bytes |
| `replay.input_bytes` | replay envelope readers | input bytes | the replay readers' encoded-byte bound | 1048576 bytes |
| `format.output_bytes` | format | input bytes | `fsl_cst::format::FormatLimits` output_bytes | 1048576 bytes |
| `render.output_bytes` | render | input bytes | `fsl_replay::RenderLimits` output_bytes | 16777216 bytes |
| `i2.input_bytes` | I2 v2 reader | input bytes | the v2 read limits' artifact bytes | 16777216 bytes |
| `i2.nodes` | I2 v2 reader | node count | the v2 read limits' nodes | 10000 nodes |
| `i2.edges` | I2 v2 reader | edge count | the v2 read limits' edges | 100000 edges |
| `i2.occurrences` | I2 v2 reader | occurrence count | the v2 read limits' occurrences | 100000 occurrences |
| `i2.diagnostics` | I2 v2 reader | diagnostic count | the v2 read limits' diagnostics | 10000 diagnostics |
| `i2.work_units` | I2 v2 reader, native identity joins and package input preparation | work budget | the v2 read limits' work and shared native-join/input-preparation budget work; not the checked views' separate formula-visit bound (FR-515) | 16777216 units |
| `i2.native_join_storage` | I2 v2 reader native identity join | logical storage | `V2ReadLimits.storage`; native-join budget storage | 16777216 logical units |
| `i2.read_storage_bytes` | I2 v2 strict read | input bytes | `V2ReadLimits.read_storage_bytes`; strict-read native budget | 16777216 bytes |
| `emit.output_bytes` | E4 emit | input bytes | `fsl_package::EmitLimits` output_bytes; `fsl_replay::spine::PackageLimits` output_bytes | 16777216 bytes |
| `emit.use_location_work_units` | E4 consuming-use metadata producer | work budget | `EmitLimits` and spine `PackageLimits` producer work | 16777216 units |
| `emit.use_location_storage` | E4 consuming-use metadata producer | logical storage | `EmitLimits` and spine `PackageLimits` producer storage | 16777216 logical units |
| `export.output_bytes` | export | input bytes | the export limits' output_bytes: the bytes of the TLA+ or Lean target text (FR-1015) | 16777216 bytes |
| `export.nodes` | export | node count | the export limits' nodes: the nodes of the dependency closures the mapper reads | 100000 nodes |
| `export.work_units` | export | work budget | the export limits' work: one unit per node mapped and per region written | 16777216 units |
| `generate.output_bytes` | generation artifact output | input bytes | `GenerateLimits.output_bytes`: exact artifact payload bytes across items | 16777216 bytes |
| `generate.work_units` | generation item-target dispatch | work budget | `GenerateLimits.work_units`: one unit per dispatched item-target call | 16777216 units |
| `export_evidence.max_wall_time` | export_evidence | work budget | the evidence limits' max_wall_time: whole seconds of wall clock a target tool run may take (FR-1022) | 120 seconds |
| `export_evidence.max_memory` | export_evidence | input bytes | the evidence limits' max_memory: the peak summed resident bytes of the tool's process group (FR-1022) | 2147483648 bytes |
| `export_evidence.max_output` | export_evidence | input bytes | the evidence limits' max_output: the bytes of a tool's standard output and error (FR-1022) | 4194304 bytes |
| `export_evidence.max_artifact` | export_evidence | input bytes | the evidence limits' max_artifact: the bytes of each artifact or trace file read (FR-1022) | 16777216 bytes |
| `explore.states` | exploration | node count | exploration `Limits` max_states | 10000000 states |
| `explore.transitions` | exploration | edge count | exploration `Limits` max_transitions | 100000000 transitions |
| `evaluation.live_occurrences` | S6a evaluation | occurrence count | the evaluator's live-occurrence bound (NFR-130): call frames in progress and their bound argument values | 1048576 occurrences |
| `prepare.compile_work_units` | execution-backend prepare | work budget | `PrepareLimits` compile_work_units | 16777216 units |
| `prepare.code_bytes` | execution-backend prepare | input bytes | `PrepareLimits` code_bytes | 67108864 bytes |

S2 has no limit of its own (FR-257). `replay.input_bytes` bounds the replay
request and envelope bytes themselves, so it is raised from the library and
the CLI, and a request's own `stage_limits` does not carry it. A configurable
limit FSL adds later takes a name by the same rule and a row in this table.
Another exception, besides the supplied-value ceilings of FR-277, is the
monitor target's event rate, an exact fraction owned by FR-251 under the
setting name `monitor.max_event_rate`: it is a member of the monitor target
and not a table row, because every table row is an unsigned integer.
`monitor.max_activations` is an unsigned caller setting in the table. It is
available only when a `native-monitor/1` request has `target`; the effective
value is required in the monitor caller limits and supplies
`MonitorTarget.max_activations`, without a duplicate value in `target`.

For native identity joins performed by an I2 v2 read (FR-531), the reader
builds one `NativeJoinBudget` for the pass. Its work allowance is the existing
`i2.work_units` value; `i2.native_join_storage` supplies its independent
logical-storage allowance. The setting operation, replay `stage_limits` entry,
and library limit value bind those names to `V2ReadLimits.work` and
`V2ReadLimits.storage`, respectively. `i2.read_storage_bytes` separately
bounds heap bytes requested by a strict I2 read; it is not the logical
ownership allowance of `i2.native_join_storage`. The FR-517 handoff request's
`native_join` member states the same two ceilings; its work and storage are the
values of `i2.work_units` and `i2.native_join_storage` respectively, and the
request's configuration supplies them under those names.

That `NativeJoinBudget` is the one authority for I2 native-join work and
logical storage. It is configured from `i2.work_units` and
`i2.native_join_storage`, it alone counts their charges, and every reported
I2 native-join bound, consumed count and attempted count is read from it. The
shared item `Budget` of FR-255 Behavior 1 holds no row for either setting: its
bound and consumed reads return none for them, and a charge naming one is
refused as a setting the budget does not hold, never as a reached limit. The
setting ids and their refusal names are unchanged.

For a native operation, the measured need for a resource is the cumulative
charge on that pass's `NativeJoinBudget` through the operation with ample
allowances. Hold the input fixed, fund earlier stages and leave the other
limits sufficient. The operation succeeds at its measured need. One unit
below a positive need the native budget denies the charge, naming the setting
and configured bound. A refusal in an earlier stage gives no evidence about
this boundary.

The following routes use the caller's `i2.work_units` and
`i2.native_join_storage` for native joins.

- Package `run` and `call` settlement report `stage_limit_exceeded` naming
  the setting on denial.
- Package `analyze` admission reports `stage_limit_exceeded` naming the
  setting. A denied engine read settles the item as `incomplete` with a
  `limit-reached` diagnostic.
- Source `analyze` applies the limits to the emitted package's read-back
  and settlement when the source is eligible for admitted-package execution.
- A value synthesis uses one allowance through checked-package admission,
  witness construction and the supply join. A denied supply join refuses
  the synthesis request.

Replay re-reads take the run's two bounds from the replay request's
`stage_limits` and settle as FR-255-AC-58 states. The checked compile
handoff takes its work and storage bounds from the request's
`handoff.native_join` members (FR-255-AC-16) and refuses the compile
naming the denied setting.

`V2ReadLimits.storage` is a required field with no `Default`. The published
table default 16777216 applies only where the outer configuration (the compile
or import entry that reads the `i2.*` settings table, such as
`SpineLimits.imports`) supplies the value; no layer below that entry supplies
one, and fixtures state explicit values. `V2ReadLimits::bounded(storage)` uses
the supplied storage value and the other bounded-reader defaults, including the
published `i2.work_units` default. It does not create a second work setting or
derive storage from input bytes.

`emit.output_bytes` bounds the canonical bytes the E4 emitter writes for one
`filament.checked-package/v2` package (FR-264 Behavior 5). `EmitLimits.output_bytes`
is a required field with no `Default`, and every emit entry of `fsl-package`
takes the `EmitLimits` value as an argument, so no emit path below the outer
configuration is unbounded. The published table default 16777216 applies only
where the outer configuration supplies it: `PackageLimits::default()` of the
compile lifecycle's E4 entry; no layer below that entry supplies one, and
fixtures state explicit values. The bound is a `u64` allowance, used as given,
from zero through `u64::MAX`.

For each checked authoring navigation or completion request (FR-003), the
request's existing `OutputAdmission` uses the effective `emit.output_bytes`
bound as its cumulative native materialization ceiling. The authoring
operation charges reservations and initialization for its output, including
intermediate facts retained to construct it, before performing the work.
Those charges measure native output storage. The E4 emitter continues to
count the canonical package bytes of its own emission.

The independent `emit.use_location_work_units` and
`emit.use_location_storage` settings bound construction of FR-531's
consuming-use metadata and FR-621 graph-only identity indexes for one
emission. Each has the published default
16777216, resolved by the public limits/configuration boundary when omitted,
including the compatibility `EmitLimits::new(output_bytes)` constructor.
Both remain explicit finite fields in the limits passed to lower emit
helpers, with zero used unchanged. One shared producer ledger covers every
root and delegated ID/text/path operation. No read-back limit or earlier
checking ledger supplies this allowance, and neither setting changes the
output-byte limit. An operation that accepts `emit.output_bytes` for its E4
work SHALL also accept these producer settings through the same limits and
stage-limit mapping. Exhaustion is `stage_limit_exceeded` naming the actual
producer setting, configured bound and attempted count. Physical allocation
failure, checked-size overflow and original cancellation retain their
distinct causes.

The `export.*` settings bound one TLA+ or Lean export (FR-1015, FSpec FR-817).
Their defaults are the compile lifecycle's: `export.output_bytes` takes
`emit.output_bytes`'s 16777216, `export.nodes` takes `s3.nodes`'s 100000 and
`export.work_units` takes `s3.work_units`'s 16777216, so a model the default
compile emits also exports under the defaults, and a caller who raised a
compile limit raises the matching export limit by the same rule. An export
request sets them in its `export.limits` member by these names, and
`fsl export` through `--limit`. Each is a `u64` allowance, used as given.

The `export_evidence.*` settings bound one run of a target tool over an export
(FR-1022): `export_evidence.max_wall_time` is wall-clock whole seconds,
`export_evidence.max_memory` the peak summed resident bytes of the tool's process
group as sampled, `export_evidence.max_output` the bytes of its output and
`export_evidence.max_artifact` the bytes of each artifact or trace read. They are
`export_evidence`-stage settings, read by no compile stage, and an
`export_evidence` run applies them and every other route refuses them
(Behavior 16). Unlike the counters of every other stage, the wall-clock and
memory bounds depend on the host's speed and load, so a run that reaches one is
not reproducible: two runs of the same request can differ in whether they
reach it, and a result under them never claims determinism. A nested `export.limits` entry and a caller value of the same `export.*` setting are refused as
Behavior 15 states.

Both native-join bounds are `u64` allowances and accept every value from zero
through `u64::MAX`. A native join that cannot admit its next work or storage
charge is a reached limit of the reader's own limits type: it returns the
`stage_limit_exceeded`-class refusal of Behavior 1 (the `i2.*` row of its
refusal-mapping table), with kind `work budget` and setting `i2.work_units` for
a denied work charge, or kind `logical storage` and setting
`i2.native_join_storage` for a denied storage charge, the configured bound, and
the count the refused charge would have reached. IR's typed
`ExactTypeProjectionError` (`exhausted_work` or `exhausted_storage`) is the
library-level form of the same refusal and carries the same setting name; it has
no separate public `cause` field, and the shared `NativeJoinBudget` exposes the
first unpaid charge's kind and attempted amount.

## Engine limit setting names

Every limit member of an analysis engine's or separately typed operation's limits type is a limit (FSpec
FR-461 Behavior 5); a method setting such as FR-254's `q` is not a limit
member. Its limit name is the member name, which matches the
backend-provider `LimitName` pattern `^[a-z][a-z0-9_]*$`; its setting name
is the engine's name, a dot and the member name, which matches the
`SettingName` pattern `^[a-z][a-z0-9_]*(\.[a-z][a-z0-9_]*)+$`. The table
lists every engine limit. The FR-101 `Limits` that `ModelCheckLimits`
embeds as `limits` are model-checker limits there: their settings are
`model_check.max_states` and `model_check.max_transitions` wherever
EN-1's `ModelCheckLimits` is read (EN-1 and the refinement checks of
FR-141, FR-142 and FR-149). EN-5's `ExactProbLimits` is FSpec FR-411's
flat limits object: every member, including the product bounds FSL holds
in `ExactProbLimits.model` (`max_states`, `max_transitions`,
`max_automaton_states`), takes the setting `exact_prob.<member>`, so EN-5's
product bounds are raised apart from EN-1's. EN-5 reads only those three
members of `ExactProbLimits.model`; its other four `ModelCheckLimits`
members (`witness_samples`, `max_walk_steps`, `max_witness_set`,
`max_relation_tuples`) bound nothing EN-5 does and take no `exact_prob.*`
row. `explore.states` and
`explore.transitions` raise FR-101's exploration, simulation (FR-634) and
the reachability exploration of model-based testing (FR-752) only, and
`simulation.max_steps` raises the trace positions of a simulation item and
of one model-based test trace (FR-752 "Entry").

Each engine row's value is a positive count (FSpec backend-provider
`PositiveCount`), except `model_check.witness_samples` and
`exact_prob.max_witness_paths`, whose owners give 0 a meaning (FR-166 turns
phase 0 off; FR-202 carries subsystem evidence in place of paths).
`hybrid.max_solver_time` is wall-clock whole seconds, outside the request
key (FR-250); reaching it stops the solver with `TimedOut`, never
`LimitReached`. `smt.max_solver_time` is wall-clock whole seconds outside
the request key too, but it is a limit the request names on an EN-2 or EN-3
query, so reaching it settles `LimitReached` naming it, never `TimedOut`
(FR-315 "Solver run limits", FR-182's stop order). The `smt_encoding.*`
rows bound FR-315's encoding of each query, and a `too-large` refusal names
its row (FR-315 "Size limits").

| Setting | Limit | Engine or typed operation | Library field | Default | Owner |
| --- | --- | --- | --- | --- | --- |
| `model_check.max_states` | `max_states` | EN-1 model checker | `ModelCheckLimits.limits` max_states | 10000000 states | FR-126 |
| `model_check.max_transitions` | `max_transitions` | EN-1 model checker | `ModelCheckLimits.limits` max_transitions | 100000000 transitions | FR-126 |
| `model_check.max_automaton_states` | `max_automaton_states` | EN-1 model checker | `ModelCheckLimits` max_automaton_states | 1048576 states | FR-126 |
| `model_check.witness_samples` | `witness_samples` | EN-1 phase 0 | `ModelCheckLimits` witness_samples | 64 walks | FR-166 |
| `model_check.max_walk_steps` | `max_walk_steps` | EN-1 phase 0 | `ModelCheckLimits` max_walk_steps | 4096 steps | FR-166 |
| `model_check.max_witness_set` | `max_witness_set` | EN-1 hyper runs | `ModelCheckLimits` max_witness_set | 65536 members | FR-184 |
| `model_check.max_relation_tuples` | `max_relation_tuples` | EN-1 hyper runs | `ModelCheckLimits` max_relation_tuples | 16777216 tuples | FR-184 |
| `model_check.max_live_instances` | `max_live_instances` | EN-1 protocol subjects | `ModelCheckRequest` max_live_instances | 3 instances | FR-209 |
| `model_check.max_store_buffer` | `max_store_buffer` | EN-1 weak memory | `ModelCheckRequest` max_store_buffer | 4 entries | FR-225 |
| `model_check.max_messages` | `max_messages` | EN-1 weak memory and protocol channels: the live messages per location after garbage collection under `ra`, and each channel's occupancy, counted per channel | `ModelCheckRequest` max_messages | 4 messages | FR-225 |
| `model_check.spill_memory_ceiling_bytes` | `spill_memory_bytes` | EN-1 resident frontier and seen-set memory ceiling | `ModelCheckRequest.spill_memory_ceiling_bytes` | unset (in-memory) | FR-126 |
| `expansion.max_candidates` | `max_candidates` | model-subject expansion; independent local per-expansion ceiling | `ExpansionLimits.max_candidates`, including `AnalyzeLimits.expansion.max_candidates` | `AnalyzeLimits::published` publishes 200000 candidate units; a caller may set the value through the caller-limit interface; native analyze probability items retain their 1000000 default (FR-741, FR-641) | FR-120, FR-281 |
| `simulation.max_steps` | `max_steps` | simulation and model-based test traces | `SimulationLimits` max_steps; a `simulation` item's `max_steps` | 16777216 steps | FR-634, FR-752 |
| `exact_prob.max_states` | `max_states` | EN-5 product | `ExactProbLimits.model.limits` max_states | 10000000 states | FR-203 |
| `exact_prob.max_transitions` | `max_transitions` | EN-5 product | `ExactProbLimits.model.limits` max_transitions | 100000000 transitions | FR-203 |
| `exact_prob.max_automaton_states` | `max_automaton_states` | EN-5 product | `ExactProbLimits.model` max_automaton_states | 1048576 states | FR-203 |
| `exact_prob.max_iterations` | `max_iterations` | EN-5 | `ExactProbLimits` max_iterations | 1000000 sweeps | FR-203 |
| `exact_prob.precision_bits` | `precision_bits` | EN-5 | `ExactProbLimits` precision_bits | 64 bits | FR-203 |
| `exact_prob.max_precision_bits` | `max_precision_bits` | EN-5 | `ExactProbLimits` max_precision_bits | 4096 bits | FR-203 |
| `exact_prob.max_rational_bits` | `max_rational_bits` | EN-5 | `ExactProbLimits` max_rational_bits | 65536 bits | FR-203 |
| `exact_prob.max_policy_iterations` | `max_policy_iterations` | EN-5 | `ExactProbLimits` max_policy_iterations | 10000 iterations | FR-203 |
| `exact_prob.max_witness_paths` | `max_witness_paths` | EN-5 | `ExactProbLimits` max_witness_paths | 1024 paths | FR-203 |
| `exact_prob.max_clocks` | `max_clocks` | EN-5 timed regions | `ExactProbLimits` max_clocks | 10 clocks | FR-922 |
| `exact_prob.max_clock_scale` | `max_clock_scale` | EN-5 timed regions | `ExactProbLimits` max_clock_scale | 1048576 ticks per base unit | FR-922 |
| `exact_prob.max_clock_cap` | `max_clock_cap` | EN-5 timed regions | `ExactProbLimits` max_clock_cap | 1048576 ticks | FR-922 |
| `statistical.max_samples` | `max_samples` | EN-4 | `StatisticalLimits` max_samples | 16777216 samples | FR-191 |
| `statistical.max_draws` | `max_draws` | EN-4 | `StatisticalLimits` max_draws | 67108864 draws | FR-191 |
| `statistical.max_cycle_steps` | `max_cycle_steps` | EN-4 | `StatisticalLimits` max_cycle_steps | 16777216 steps | FR-191 |
| `statistical.max_sample_steps` | `max_sample_steps` | EN-4 timed sampling | `TimedSampling` max_sample_steps | 16777216 steps | FR-254 |
| `zone_check.max_symbolic_states` | `max_symbolic_states` | EN-6 zone search | `ZoneCheckLimits` max_symbolic_states | 1048576 zones | FR-239 |
| `zone_check.max_symbolic_transitions` | `max_symbolic_transitions` | EN-6 zone search | `ZoneCheckLimits` max_symbolic_transitions | 16777216 edges | FR-239 |
| `zone_check.max_automaton_states` | `max_automaton_states` | EN-6 zone search | `ZoneCheckLimits` max_automaton_states | 1048576 states | FR-239 |
| `zone_check.max_zone_bytes` | `max_zone_bytes` | EN-6 zone search | `ZoneCheckLimits` max_zone_bytes | 1073741824 bytes | FR-239 |
| `zone_check.max_check_work` | `max_check_work` | EN-6 task-product search pass, liveness product when explicitly supplied, and certificate checker | `ZoneCheckLimits` and `CertificateCheckLimits` max_check_work | 100000 work units for task-product search and certificate checking | FR-239 |
| `task_product.max_work` | `max_work` | EN-6 timed task-product search | `TaskProductSearchLimits` max_work | 100000 expansions | FR-249 |
| `analysis.retained_bytes` | `retained_bytes` | analysis item retained exploration state | the item's retained-byte allowance, carried in `AnalyzeLimits.engines` | 4294967296 bytes | FR-255 |
| `certificate_check.max_certificate_edges` | `max_certificate_edges` | certificate checkers | `CertificateCheckLimits` max_certificate_edges | 16777216 edges | FR-245 |
| `certificate_check.max_certificate_bytes` | `max_certificate_bytes` | certificate checkers | `CertificateCheckLimits` max_certificate_bytes; EN-5 `ExactProbLimits.document.bytes` | 1073741824 bytes | FR-245, FR-201 |
| `certificate_check.max_working_bytes` | `max_working_bytes` | probability document writer/reader, the EN-5 dense linear solver (`dense_system`, FR-203-AC-28) | `ExactProbLimits.document.storage_bytes`; source checker document storage ceiling | 1073741824 working bytes | FR-201, FR-203, FR-282 |
| `certificate_check.max_rank` | `max_rank` | exact reachability document writer | closed-profile Count representability ceiling; a stop requires a different supported representation, not a larger Count | 9007199254740991 rank units | FR-201 |
| `schedule.max_demand_points` | `max_demand_points` | schedulability analysis | `ScheduleLimits` max_demand_points | 1048576 points | FR-247 |
| `monitor.max_activations` | `max_activations` | unbounded temporal monitor instances | `MonitorTarget.max_activations` / plan-root `activation_capacity` (FR-251) | required caller value when `native-monitor/1` has `target`; no default for target preparation | FR-251 |
| `monitor.max_window_values` | `max_window_values` | window aggregates | the monitor run's max_window_values | 1048576 values | FR-194 |
| `monitor.retained_positions` | `retained_positions` | monitor evidence retention | the monitor run's retained_positions | 1048576 positions | FR-194, FR-643 |
| `monitor.retained_identities` | `retained_identities` | monitor evidence retention | the monitor run's retained_identities | 1048576 identities | FR-194, FR-643 |
| `monitor.preparation_work_units` | `work_units` | monitor plan preparation | `MonitorPreparationLimits.work` | required caller-supplied value; no default specified here | FR-194 |
| `monitor.preparation_storage` | `storage` | monitor plan read storage | `MonitorPreparationLimits.storage` | 268435456 bytes in `fsl monitor` (driver FR-003); other library callers supply their own value | FR-194 |
| `inspect.max_view_entries` | `max_view_entries` | typed view construction | `fsl_inspect::InspectLimits` max_view_entries | 10000000 entries | FR-297 |
| `hybrid.max_solver_steps` | `max_solver_steps` | hybrid provider; `fsl-hybrid-reference` publishes this default in its descriptor `bounds` and counts one step per Picard attempt (FR-1019) | `hybrid.limits` max_solver_steps | 1000000 steps | FR-250, FR-1019 |
| `hybrid.max_solver_time` | `max_solver_time` | hybrid provider; `fsl-hybrid-reference` publishes this default in its descriptor `bounds` (FR-1019) | `hybrid.limits` max_solver_time | 60 seconds | FR-250, FR-1019 |
| `smt_encoding.max_constants` | `max_constants` | SMT proof-query encoding | `SmtEncodingLimits` max_constants | 1048576 constants | FR-315 |
| `smt_encoding.max_applications` | `max_applications` | SMT proof-query encoding | `SmtEncodingLimits` max_applications | 65536 applications | FR-315 |
| `smt_encoding.max_monitor_atoms` | `max_monitor_atoms` | SMT proof-query encoding | `SmtEncodingLimits` max_monitor_atoms | 8 atoms | FR-315 |
| `smt_encoding.max_monitor_states` | `max_monitor_states` | SMT proof-query encoding | `SmtEncodingLimits` max_monitor_states | 64 states | FR-315 |
| `smt_encoding.max_candidates` | `max_candidates` | SMT proof-query encoding | `SmtEncodingLimits` max_candidates | 65536 candidates | FR-315 |
| `smt_encoding.max_script_bytes` | `max_script_bytes` | SMT proof-query encoding | `SmtEncodingLimits` max_script_bytes | 268435456 bytes | FR-315 |
| `smt.max_solver_steps` | `max_solver_steps` | SMT backend (EN-2, EN-3) | `SmtRunLimits` max_solver_steps | 100000000 steps | FR-315 |
| `smt.max_solver_time` | `max_solver_time` | SMT backend (EN-2, EN-3) | `SmtRunLimits` max_solver_time | 60 seconds | FR-315 |
| `plan_search.max_states` | `max_states` | plan search | `PlanSearchLimits` max_states | 10000000 search nodes | FR-1011 |
| `plan_search.max_work` | `max_work` | plan search | `PlanSearchLimits` max_work | 100000000 work units | FR-1011 |
| `plan_search.max_certificate_entries` | `max_certificate_entries` | plan search | `PlanSearchLimits` max_certificate_entries | 16777216 entries | FR-1011 |
| `plan_search.max_check_work` | `max_check_work` | plan certificate checker | `PlanSearchLimits` max_check_work | 100000000 work units | FR-1011 |
| `plan_search.max_state_key_bytes` | `max_state_key_bytes` | plan search | `PlanSearchLimits` max_state_key_bytes | 1048576 bytes | FR-1011 |

## Lifecycle caller-limit coverage

The `analyze`, `monitor` and `replay` command entry points SHALL accept the
settings listed below through the caller-limit interface. Each spelling is
the exact `--limit <setting>=<value>` operand and corresponding replay
`stage_limits` key, except `replay.input_bytes`, which is supplied to the
replay reader by the caller and is not a `stage_limits` entry. A setting is
accepted only when that operation exposes the bound; an unavailable setting
is refused before work starts. The lists name bounds each operation constructs
or consumes, not every registered setting or default.

When an item states an engine limit in its own member (a `simulation` item's `max_steps`, a probabilistic item's `limits` or `timed_sampling.max_sample_steps`, a hybrid item's `hybrid.limits`, an explicit-state item's `temporal.limits`, `temporal.witness_samples` or `temporal.smt_encoding`) and the caller passes the setting that names the same bound, the request SHALL be refused `invalid-request` naming the item and the setting before any item runs, as FR-312 and FR-1015 refuse a bound stated twice; no run depends on which of the two bounds is larger. `certificate_check.max_rank` is accepted by `analyze` and `monitor` and carried with the caller's engine bounds; no item member states it.

`analyze` SHALL accept these source, package, normalization, admission,
observation, identity, I2-read and accounting settings:
`s1.input_bytes`, `s1.tokens`, `s1.nodes`, `s1.work_units`, `s1.diagnostics`, `s3.nodes`,
`s3.input_bytes`, `s3.work_units`, `s3.rational_bits`, `s3.decimal_scale`,
`s3.decimal_literal_scale`, `s3.decimal_literal_scale_total`,
`environment.ancestor_steps`, `environment.work_units`,
`model.declaration_records`, `model.sequence_maximum`,
`model.derivation_facts`, `model.effective_declarations`,
`model.dispatch_candidates`, `model.work_units`, `model.ancestor_steps`,
`model.family_steps`, `admission.population_members`, `admission.work_units`,
`admission.ancestor_steps`, `observation.input_bytes`, `observation.objects`,
`observation.values`, `identity.input_bytes`, `i2.input_bytes`, `i2.nodes`,
`i2.edges`, `i2.occurrences`, `i2.diagnostics`, `i2.work_units`,
`i2.native_join_storage`, `i2.read_storage_bytes`, all eleven `accounting.*` settings,
`dependency.libraries`,
`dependency.import_edges`, `dependency.source_bytes`, `library.definitions`,
`library.dependency_edges`, `library.artifact_bytes`,
`library.single_artifact_bytes`, `intake.input_bytes`, and
`replay.input_bytes`. It SHALL also accept the limits consumed by analysis
items: `emit.output_bytes`, `expansion.max_candidates`, `simulation.max_steps`,
all eleven `model_check.*` settings, all twelve `exact_prob.*` settings, all four
`statistical.*` settings, all five `zone_check.*` settings,
`analysis.retained_bytes`, `schedule.max_demand_points`, `hybrid.max_solver_steps`,
`hybrid.max_solver_time`, `smt_encoding.max_constants`,
`smt_encoding.max_applications`, `smt_encoding.max_monitor_atoms`,
`smt_encoding.max_monitor_states`, `smt_encoding.max_candidates`,
`smt_encoding.max_script_bytes`,
`certificate_check.max_certificate_edges`,
`certificate_check.max_certificate_bytes`,
`certificate_check.max_working_bytes` and `certificate_check.max_rank` when
the corresponding analysis items are selected. Analyze does not consume
`render.*`, `prepare.*`, `explore.*`, `progress.covered_positions`,
`evaluation.live_occurrences`, `monitor.*`, `temporal_evidence.*` or
`plan_search.*`.

`smt.max_solver_steps` and `smt.max_solver_time` are not accepted by `analyze` or `monitor` and are refused as unavailable settings, because no engine reads a caller's bound for them. Accepting them, as an `analyze` and `monitor` caller limit when SMT items are selected, remains required and is pending an SMT consumer (QSL-2946); they stay accepted by the settings operation (FR-255-AC-14). FR-255-AC-24 enumerates the accepted settings and so excludes them until then.

`monitor` SHALL accept the source, package, admission and evidence settings
it uses: `s1.input_bytes`, `s1.tokens`, `s1.nodes`, `s1.work_units`, `s1.diagnostics`,
`s3.nodes`, `s3.input_bytes`, `s3.work_units`, `s3.rational_bits`,
`s3.decimal_scale`, `s3.decimal_literal_scale`,
`s3.decimal_literal_scale_total`, `environment.ancestor_steps`,
`environment.work_units`, `model.declaration_records`,
`model.sequence_maximum`, `model.derivation_facts`,
`model.effective_declarations`, `model.dispatch_candidates`,
`model.work_units`, `model.ancestor_steps`, `model.family_steps`,
`admission.population_members`, `admission.work_units`,
`admission.ancestor_steps`, `observation.input_bytes`, `observation.objects`,
`observation.values`, `identity.input_bytes`, `i2.input_bytes`, `i2.nodes`,
`i2.edges`, `i2.occurrences`, `i2.diagnostics`, `i2.work_units`,
`i2.native_join_storage`, `i2.read_storage_bytes`, all eleven `accounting.*` settings,
`dependency.libraries`,
`dependency.import_edges`, `dependency.source_bytes`, `library.definitions`,
`library.dependency_edges`, `library.artifact_bytes`,
`library.single_artifact_bytes`, `intake.input_bytes`,
`monitor.max_window_values`, `monitor.retained_positions`,
`monitor.retained_identities`, `progress.covered_positions`, `monitor.preparation_work_units`, and
`monitor.preparation_storage`. It SHALL also accept `monitor.max_activations`
if and only if the request has `target`; a present target requires an
effective value for that setting. Without a target, an explicit
`monitor.max_activations` is operation-unavailable and is refused before
work. The preparation settings are accepted but unused without a target; with
a target they bound plan preparation. If `items` requests provider-routed analysis,
monitor also accepts all eleven `model_check.*`, all twelve `exact_prob.*`, all
four `statistical.*`, all five `zone_check.*`, `analysis.retained_bytes`,
`schedule.max_demand_points`,
`hybrid.max_solver_steps`, `hybrid.max_solver_time`, all six
`smt_encoding.*`,
`expansion.max_candidates`, `simulation.max_steps`, and the four applicable
certificate-check settings `certificate_check.max_certificate_edges`,
`certificate_check.max_certificate_bytes`,
`certificate_check.max_working_bytes` and `certificate_check.max_rank`.
With routed analysis items, it also accepts `emit.output_bytes`, because
that path emits the checked dependency package. Without routed items, these
engine and emit settings are operation-unavailable. Monitor does not execute
`plan_search.*`.

`replay` SHALL accept the source, package, admission and evidence settings its
request can execute: `s1.input_bytes`, `s1.tokens`, `s1.nodes`, `s1.work_units`, `s1.diagnostics`,
`s3.nodes`, `s3.input_bytes`, `s3.work_units`, `s3.rational_bits`,
`s3.decimal_scale`, `s3.decimal_literal_scale`,
`s3.decimal_literal_scale_total`, `environment.ancestor_steps`,
`environment.work_units`, `model.declaration_records`,
`model.sequence_maximum`, `model.derivation_facts`,
`model.effective_declarations`, `model.dispatch_candidates`,
`model.work_units`, `model.ancestor_steps`, `model.family_steps`,
`admission.population_members`, `admission.work_units`,
`admission.ancestor_steps`, `observation.input_bytes`, `observation.objects`,
`observation.values`, `identity.input_bytes`, `i2.input_bytes`, `i2.nodes`,
`i2.edges`, `i2.occurrences`, `i2.diagnostics`, `i2.work_units`,
`i2.native_join_storage`, `i2.read_storage_bytes`, all eleven `accounting.*` settings,
`dependency.libraries`,
`dependency.import_edges`, `dependency.source_bytes`, `library.definitions`,
`library.dependency_edges`, `library.artifact_bytes`,
`library.single_artifact_bytes`, `intake.input_bytes`, `replay.input_bytes`,
`model_check.max_states`,
`model_check.max_transitions`, and `model_check.max_automaton_states`. It SHALL
also accept `emit.output_bytes`, because replay's recompile emits the checked
package (FR-263, FR-264). Replay does not execute
`exact_prob.*`, `statistical.*`, `zone_check.*`, `schedule.max_demand_points`,
`hybrid.*`, `smt_encoding.*`, `smt.*`, `certificate_check.*`
or `plan_search.*`; it also does not consume
`model_check.witness_samples`, `model_check.max_walk_steps`,
`model_check.max_witness_set`, `model_check.max_relation_tuples`,
`model_check.max_live_instances`, `model_check.max_store_buffer`,
`model_check.max_messages`, `prepare.*`, `simulation.max_steps`,
`expansion.max_candidates`,
`evaluation.live_occurrences`, `temporal_evidence.*`, `progress.covered_positions`,
or `monitor.*`. It does not render output or explore a state graph. These
settings SHALL be refused as operation-unavailable.

A limit an analysis item states in its own `limits` or engine member and the
same setting the caller passes through the caller-limit interface are one
bound given twice: `analyze` and `monitor` SHALL refuse the request
`invalid-request` at stage `request`, naming the item and the setting,
before any work, so no run depends on which of the two bounds wins (as FR-312
refuses `observation_limits` and FR-1015 refuses `export.limits`). A caller
setting no item states takes effect for every item whose engine reads it.
An item's `temporal.limits.max_states`, `max_transitions` and
`max_check_work` state the `zone_check.*` settings only when the item reads a
timed model; that refusal is made once the program is compiled, before any
item runs.

“All eleven `accounting.*` settings” expands to `accounting.integer_bits`,
`accounting.decimal_digits`, `accounting.scale_expansion`,
`accounting.text_input_bytes`, `accounting.text_scalars`,
`accounting.normalized_scalars`, `accounting.unit_edges`,
`accounting.value_occurrences`, `accounting.work_units`,
`accounting.result_units`, and `accounting.projection_bytes`. The thirteen `temporal_evidence.*` names are
`temporal_evidence.formula_nodes`,
`temporal_evidence.instances`, `temporal_evidence.positions`,
`temporal_evidence.valuations`, `temporal_evidence.captures`,
`temporal_evidence.support`, `temporal_evidence.history_span`,
`temporal_evidence.evaluation_steps`, `temporal_evidence.lineage`,
`temporal_evidence.visited`, `temporal_evidence.request_bytes`,
`temporal_evidence.result_bytes`, and `temporal_evidence.member_bytes`. The
eleven `model_check.*` settings are the eleven rows in the engine table. For every
accepted setting, the implementation SHALL map the name to exactly that
bound and preserve all omitted bounds at their operation defaults. The
listing of the settings `analyze` and `monitor` accept names every one of
them, `expansion.max_candidates` included, at its published default until
the caller sets it.

`exact_prob.max_iterations` bounds EN-5's iterative sweeps and, in one meter
shared by every grid refinement, the search for the refuting chain of an
expected-elapsed claim (FR-922): one unit for each state the search visits,
one for each delay it tries, one for each cell of the equation row a new state
adds (the state's width), and one for each row its elimination rewrites. A
search that reaches the bound where the claim is not already held settles
`incomplete` naming the setting.

The operation lists' grouped names expand to these exact `--limit` spellings:

- The eleven `model_check.*` names are `model_check.max_states`,
  `model_check.max_transitions`, `model_check.max_automaton_states`,
  `model_check.witness_samples`, `model_check.max_walk_steps`,
  `model_check.max_witness_set`, `model_check.max_relation_tuples`,
  `model_check.max_live_instances`, `model_check.max_store_buffer`, and
  `model_check.max_messages` and `model_check.spill_memory_ceiling_bytes`.
- The twelve `exact_prob.*` names are `exact_prob.max_states`,
  `exact_prob.max_transitions`, `exact_prob.max_automaton_states`,
  `exact_prob.max_iterations`, `exact_prob.precision_bits`,
  `exact_prob.max_precision_bits`, `exact_prob.max_rational_bits`,
  `exact_prob.max_policy_iterations`, `exact_prob.max_witness_paths`,
  `exact_prob.max_clocks`, `exact_prob.max_clock_scale`, and
  `exact_prob.max_clock_cap`.
- The four `statistical.*` names are `statistical.max_samples`,
  `statistical.max_draws`, `statistical.max_cycle_steps`, and
  `statistical.max_sample_steps`.
- The five `zone_check.*` names are `zone_check.max_symbolic_states`,
  `zone_check.max_symbolic_transitions`,
  `zone_check.max_automaton_states`, `zone_check.max_zone_bytes`, and
  `zone_check.max_check_work`.
- The six `smt_encoding.*` names are `smt_encoding.max_constants`,
  `smt_encoding.max_applications`, `smt_encoding.max_monitor_atoms`,
  `smt_encoding.max_monitor_states`, `smt_encoding.max_candidates`, and
  `smt_encoding.max_script_bytes`.
- The four certificate names are `certificate_check.max_certificate_edges`,
  `certificate_check.max_certificate_bytes`,
  `certificate_check.max_working_bytes`, and `certificate_check.max_rank`.
- The eleven accounting names are `accounting.integer_bits`,
  `accounting.decimal_digits`, `accounting.scale_expansion`,
  `accounting.text_input_bytes`, `accounting.text_scalars`,
  `accounting.normalized_scalars`, `accounting.unit_edges`,
  `accounting.value_occurrences`, `accounting.work_units`,
  `accounting.result_units`, and `accounting.projection_bytes`.
- The thirteen temporal-evidence names (not accepted by replay under this
  operation matrix) are
  `temporal_evidence.formula_nodes`, `temporal_evidence.instances`,
  `temporal_evidence.positions`, `temporal_evidence.valuations`,
  `temporal_evidence.captures`, `temporal_evidence.support`,
  `temporal_evidence.history_span`, `temporal_evidence.evaluation_steps`,
  `temporal_evidence.lineage`, `temporal_evidence.visited`,
  `temporal_evidence.request_bytes`, `temporal_evidence.result_bytes`, and
  `temporal_evidence.member_bytes`.

The method bounds `max_live_instances` (FR-209), `max_store_buffer` and
`max_messages` (FR-225) are members of FSpec's `TemporalLimits`, so they
take rows; reaching one settles its owner's V-6 outcome
(`InstanceBoundReached{bound, states}`, `MemoryBoundReached{bound,
states}`), not `LimitReached`. That outcome names the request member and
its value, as FR-209 and FR-225 state (`bound: max_live_instances 1`), and
carries no setting; the row's setting is the name the settings operation
accepts to raise the bound (a replay request does not carry it, "Lifecycle
caller-limit coverage"). These request members are not limits and take
no row: the search horizon `max_depth`, a method parameter that settles
V-5 and is never a limit (FSpec FR-460); the method settings `q` (FR-254), the seed,
the statistical method, `min_cycles` and `max_witnesses` (FR-191), which
stop no run; the worker counts `explore.workers`, `model_check.workers` and
`statistical.workers`, which are resource choices that take no row in any limit table
and no limit name (they are request settings registered below); and the monitor target members `max_reading_gap` and
`max_event_rate` (FR-251). The evaluation meter an engine reads is the
call's accounting limits, whose setting names are the accounting table's.

## Worker count setting names

A worker count is a resource choice, not a limit: it stops no run and
changes no result (FR-101 "Workers"). Its settings are request settings,
not engine limits, and they take no row in the engine limit table:

| Setting | Member | Engine | Request member | Default | Owner |
| --- | --- | --- | --- | --- | --- |
| `explore.workers` | `workers` | exploration | `explore_request_parallel` `workers` | 1 | FR-101 |
| `model_check.workers` | `workers` | EN-1 model checker | `ModelCheckRequest.workers` | 1 | FR-126 |
| `statistical.workers` | `workers` | EN-4 | the statistical request's `workers` | 1 | FR-191 |

The settings operation SHALL accept each name with a positive integer
value, and SHALL refuse the value 0 with `invalid_runtime_input`/
`invalid-value`. These names are the exception to the reservation of
`explore.*`, `model_check.*` and `statistical.*` for engine limits; no
other non-limit name is registered under those prefixes. FSpec FR-408 owns
the statistical settings, so `statistical.workers` is FSL's name until FSpec
registers it.

## Accounting setting names

The S6a evaluation of a call charges the eleven counters of
`filament.value.accounting/v1` (FSpec FR-323 `limits`), which the call's
accounting limits (`filament_exact::ScalarLimits`) bound. Each counter's
setting name is `accounting`, a dot and its `filament.value.accounting/v1`
member name, which is also the `ScalarLimits` field of the same name, for
example `accounting.work_units` (FSpec FR-461 Behavior 6, FR-461-AC-5). That
one name raises it in the library, in a replay request's `stage_limits` and on
the CLI (FSpec FR-461 Behavior 3). The counters of the other accounting limit
objects are setting-table rows named by their stage, as FSpec FR-461
Behavior 6 names them: `PopulationAdmissionLimitsV1`'s as `admission.*` and
`ModelNormalizationLimitsV1`'s as `model.*`, so `accounting.work_units`,
`admission.work_units` and `model.work_units` are three settings of three
independent counters. No setting-table or engine-table name starts with
`accounting.`, so no accounting name equals another table's name. A bare
counter name is no setting. The table lists all eleven. Each row's default is the
bound a call gets when the caller does not configure that counter, the
defaults FR-100 gives a `1-draft` run.

| Setting | Counter | Default |
| --- | --- | --- |
| `accounting.integer_bits` | `integer_bits` | 18446744073709551615 (`u64::MAX`) |
| `accounting.decimal_digits` | `decimal_digits` | 18446744073709551615 (`u64::MAX`) |
| `accounting.scale_expansion` | `scale_expansion` | 18446744073709551615 (`u64::MAX`) |
| `accounting.text_input_bytes` | `text_input_bytes` | 18446744073709551615 (`u64::MAX`) |
| `accounting.text_scalars` | `text_scalars` | 18446744073709551615 (`u64::MAX`) |
| `accounting.normalized_scalars` | `normalized_scalars` | 18446744073709551615 (`u64::MAX`) |
| `accounting.unit_edges` | `unit_edges` | 18446744073709551615 (`u64::MAX`) |
| `accounting.value_occurrences` | `value_occurrences` | 18446744073709551615 (`u64::MAX`) |
| `accounting.work_units` | `work_units` | 1000000 units |
| `accounting.result_units` | `result_units` | 18446744073709551615 (`u64::MAX`) |
| `accounting.projection_bytes` | `projection_bytes` | 18446744073709551615 (`u64::MAX`) |

For an EN-4 or EN-5 model-subject run, `accounting.work_units` is the one
cumulative candidate and clause-work allowance of
[FR-120](FR-120-simulate-a-checked-package-s-state-family.md), with no
reset across expansions or clause evaluations. Its 1000000-unit default
is separate from the local `expansion.max_candidates` ceiling; an explicit
caller accounting bound replaces the default without being raised by the
native adapter.

A reached evaluation budget settles the call `Incomplete`, never
`LimitExceeded` (FSpec FR-461 Behavior 6), so Behaviors 1 to 4 do not
apply to the evaluation counters in this table. The settings operation sets
these names through the same operand grammar as the stage settings
(Behavior 8), and a replay request's `stage_limits` takes them as entries
(Behavior 10).

Output preparation copies the effective `accounting.work_units` bound
into `OutputAdmissionLimits.work_units`. Each request's output owner starts
its own cumulative work count at zero. A charge to that count leaves the
evaluation meter unchanged. Behavior 1 governs a denial by the output owner.

For a checked authoring request, checker observation and output projection
share one output owner for work and native materialization. Use the effective
`accounting.work_units` and `emit.output_bytes` supplied by the retained
request, including zero. The original cancellation handle applies through
projection. An output denial carries the original `OutputAdmissionFailure`
and the zero-width query position in the request's admitted source, with no
partial answer. It keeps the denial's bound, consumed and requested amounts,
and names the setting and attempted cumulative count through the existing
catalog projection.

## Behavior

1. **The outcome names the setting.** When a stage or operation refuses a charge because
   it would exceed a configured limit, FSL SHALL return that stage's limit
   outcome carrying the limit kind, the configured bound, the count the
   refused charge would have reached, the setting name of that limit, and
   the locus FR-096 defines for the producer. For a stage limit the outcome
   is `LimitExceeded`. The type that carries the limit decides the code, not
   the stage that reads it (ADR-014 section 1, ADR-013 T-4):

   | Carrying type | Code | Settings |
   | --- | --- | --- |
   | `OutputAdmissionLimits.work_units` for output preparation and retention | `stage_limit_exceeded`/`work-budget-exceeded` | `accounting.work_units` |
   | `OutputAdmissionLimits.output_bytes` for native authoring output materialization | `stage_limit_exceeded`/`output-bytes-exceeded` | `emit.output_bytes` |
   | `ModelNormalizationLimitsV1`, `PopulationAdmissionLimitsV1` (caller budgets) | `resource_exhausted`/`insufficient-next-charge` for a denied charge, a walk ceiling (`model.ancestor_steps`, `model.family_steps`, `admission.ancestor_steps`) being a denied one-edge charge (FR-082-AC-3, FR-083, FSpec FR-150-AC-11), wherever the ceiling is read, observation admission's re-run walks included | `model.*`, `admission.*` |
   | the format, intake and library resolution budgets | `resource_exhausted`/`input-bytes-exceeded`, `resource_exhausted`/`intake-limit-exceeded`, `resource_exhausted`/`insufficient-next-charge` | `format.output_bytes`, `intake.input_bytes`, `library.*` |
   | a stage's or reader's own limits type | `stage_limit_exceeded` | `s1.*`, `s3.*`, `environment.*`, `i2.*`, `replay.input_bytes`, `observation.*`, `dependency.*`, `identity.input_bytes`, `inspect.max_view_entries`, `render.output_bytes`, `emit.output_bytes`, `monitor.preparation_work_units`, `monitor.preparation_storage` |
   | the supplied-value limits type (pre-call phase budgets) | no catalog code: the phase-marked pre-call limit record of FR-277 (replay: `inconclusive`/`NoValue`), never a kernel charge point | FR-277's `supplied.admission_work_units` and `supplied.conversion_work_units`, which are not setting-table rows |
   | exploration limits | no catalog code: exploration returns `Outcome::Bounded` (FR-101) | `explore.*` |
   | `TemporalEvidenceLimits` and the progress ledger capacity (FR-523, FR-502) | no catalog code: the call returns `Incomplete(LimitReached{limit, value, setting})` with `limit` one of `node count`, `work budget`, `input bytes` or `tick count` (the kind of `temporal_evidence.history_span`) and the call's stop scope as FR-523 states | `temporal_evidence.*`, `progress.covered_positions` |
   | an engine's limits type | no catalog code: the engine stops and the item settles `incomplete`, `LimitReached{limit, value, setting}` (FR-127 V-7, FSpec FR-461 Behavior 5) | the engine table's names |
   | the export limits (FR-1015) | no catalog code: the export stops with `status` `incomplete` naming the setting, no package and no target file, category incomplete (FSpec FR-817) | `export.output_bytes`, `export.nodes`, `export.work_units` |
   | the export evidence limits (FR-1022) | no catalog code: the evidence run stops `incomplete`, exit 22, `limit-reached{limit, value, setting}`, never a verdict; the tool process group is killed | `export_evidence.max_wall_time`, `export_evidence.max_memory`, `export_evidence.max_output`, `export_evidence.max_artifact` |
   | `PrepareLimits`, an execution backend's prepare limits (FR-294) | `stage_limit_exceeded`, carried as `PrepareFailure::Limit` and, from `execute`, as `CallFailure::Limit(PrepareLimitReached)` | `prepare.compile_work_units`, `prepare.code_bytes` |

   Each `stage_limit_exceeded` outcome carries `kind`, `bound`, `actual` and
   `setting`. So does `resource_exhausted`/`intake-limit-exceeded`, wherever
   intake runs (replay `select`, the compile path and observation admission),
   because it is a size ceiling. A denied charge, `resource_exhausted`/
   `insufficient-next-charge`, carries `setting`, `limit` (FSpec FR-272's
   canonical name for the effective limit), `actual` (for a cumulative counter
   the prior usage plus the denied amount; for a high-water counter, which keeps
   the largest size admitted (`model.declaration_records`,
   `model.derivation_facts`, `model.effective_declarations`,
   `model.dispatch_candidates`, `admission.population_members`), the size the
   refused step reaches, which is its `next_charge`), `stage`, `accounting_contract`, `limit_kind`, `consumed`, `next_charge`
   and `charge_point`, wherever the budget is read: the compile path, replay
   `select`, observation admission's re-run walks and the S6a family
   refusals. A `model.*` or `admission.*` walk ceiling is a denied one-edge
   charge, so its `consumed` is the limit, its `next_charge` is 1 and its
   `charge_point` is `model.ancestor-edge`, `model.family-edge` or
   `admission.ancestor-edge`.
2. **One mapping per limits type.** Each stage's limits type SHALL map each
   of its fields to its setting name in one place, and every producer of a
   `LimitExceeded` for that stage SHALL take the setting from that mapping.
   Each engine limits type of the engine table SHALL map each of its limit
   members to its (limit name, setting name) pair in one place, and every
   producer of that engine's stop at one of those members SHALL take the
   pair from that mapping.
   `FormatLimits` SHALL map its `output_bytes` field to
   `format.output_bytes` through the shared `SettingLimits` interface; the
   formatter's byte-budget diagnostic SHALL use that mapping.
3. **Rendering.** When FSL renders a `stage_limit_exceeded` diagnostic, the
   text SHALL follow FSpec FR-461's rendering, filled from the outcome of
   Behavior 1.
4. **The library raises every limit by its field.** Each stage's,
   operation's or engine's limits type SHALL offer a builder method for each
   field in its table, which sets that field's bound and changes nothing
   else.
5. **The replay request raises every limit it consumes by name.** Replay SHALL read the
   request's `stage_limits` as a map from setting name to bound and pass
   every entry through to its stage (FR-263).
6. **The settings operation raises every limit by name.** The driver CLI
   exposes the caller limits as `--limit <name>=<value>`, repeatable
   (ADR-029 CB-1). FSL SHALL provide the library settings operation that the
   driver CLI calls with those operands: given a list of `<name>=<value>`
   operands, where `<name>` is a setting name from any of the three tables or the
   worker table of "Worker count setting names" and `<value>` a
   non-negative decimal integer, it SHALL return the caller limits with each
   named limit at that value, and with each named worker count at that value
   in `workers` (`WorkerCounts { explore, model_check, statistical }`, each
   default 1, read by `explore_request_parallel`, `check_model` and
   `check_statistical`). For `format.output_bytes`, the returned caller
   limits SHALL expose the resulting `FormatLimits` to the formatter, and
   for an engine-table name, the engine limits type that row's library field
   names (`ModelCheckLimits`, `ModelCheckRequest`'s method bounds,
   `ExpansionLimits`, `ExactProbLimits`, `StatisticalLimits`,
   `TimedSampling`, `ZoneCheckLimits`, `CertificateCheckLimits`,
   `ScheduleLimits`, the monitor run's window limit, `hybrid.limits`,
   `InspectLimits`, `SmtEncodingLimits` or `SmtRunLimits`), with that member
   at `<value>` and every other member at its default. When
   `<name>` is in none of the three tables and not in the worker table, `<value>` is
   not a non-negative decimal integer, `<value>` is 0 for an engine row
   whose value is a positive count, or one name is given twice, it SHALL
   return a usage refusal that names the operand, and no stage runs; a worker name whose `<value>` is 0 returns that refusal with cause `invalid_runtime_input`/`invalid-value`.
7. **Absent settings take their defaults.** When a caller does not
   configure a limit at an entry point, FSL SHALL run the stage with that
   limit at its default from the table, and a call with each accounting
   counter at its default from the accounting table.
8. **The settings operation sets every accounting budget by name.** Given
   an operand `accounting.<counter>=<value>` whose setting name is in the
   accounting table,
   the settings operation SHALL return the call's accounting limits with
   that counter at `<value>` and every counter no operand names at its
   default. The grammar, value, duplicate and unknown-name rules are
   Behavior 6's, with the same usage refusal naming the operand and its
   cause: a name in neither table (`depth`, the bare counter `work_units`)
   is an unknown setting; a value above `u64::MAX` is not an integer that fits a
   bound; the same name given twice is refused at the second operand.
9. **A reached budget names its setting.** When an evaluation charge would
   exceed an accounting counter's bound, the call SHALL settle `Incomplete`
   (FSpec FR-461 Behavior 6), and the outcome SHALL name the counter, the
   configured bound, the count the denied charge would have reached, and
   the setting `accounting.<counter>`, so the caller can raise it with
   `--limit accounting.<counter>=<n>`. An engine item stopped by the
   evaluation meter names the same setting in its `LimitReached` (FR-203-AC-7:
   `LimitReached{work_units, B, accounting.work_units}` for a `work_units`
   stop), an EN-1 model check's meter stop included (FR-126
   `EvaluationMeter { counter }`, FR-127-AC-16). FR-286 serializes the setting as the
   incomplete limit's `setting` member. FR-100's `incomplete` outcome, in a
   `spine-run-result/1` and in a `native-run-result/2` clause-run document
   (monitor events included), carries the bound as `value` and the setting as
   `setting` (FR-100 Outputs, FR-267).
10. **A request's `stage_limits` sets an accounting budget.** When a replay
   request's `stage_limits` holds an entry whose name is in the accounting
   table, replay SHALL run its call with that counter at the entry's bound,
   in place of the value the request's accounting limits give it; every
   counter with no such entry keeps the request's accounting-limits value.

11. **Engine limit names.** When an engine item stops at a limit of its
   limits type, its `LimitReached` SHALL name `limit` as the engine
   table's limit name and `setting` as that row's setting name, never a
   hyphenated or undotted spelling, and the settings operation SHALL raise
   that limit by that setting name, as SHALL a replay request's `stage_limits`
   for an engine limit replay consumes ("Lifecycle caller-limit coverage").

12. **Charge before the step.** Every bounded count, work unit and retained
    byte SHALL be charged before the allocation or loop step it pays for. The
    first denied charge SHALL stop the operation with the outcome of its
    setting's row, and nothing past the bound SHALL be allocated or run. A
    loop bounded by a setting SHALL also poll the caller's `Cancel` handle. A
    certificate checker that reaches a limit SHALL settle `incomplete` and
    SHALL never accept the certificate.

13. **Effective value.** The effective value of a setting SHALL be the
    caller's value when the caller names it; otherwise the value the request
    states for it; otherwise the published default for the operation. A
    caller value that equals the published default still replaces the
    request's. No layer below SHALL substitute a literal, the value of another
    setting, or the maximum of the bound's type unless that maximum is the
    published default. "Two sources of one bound" below states the bounds that
    are refused, and not ranked, when both sources state them.

14. **Retained bytes.** `analysis.retained_bytes` SHALL bound a deterministic
    estimate computed from lengths: for each retained entry, a fixed overhead
    per entry kind plus the lengths of the buffers the entry owns (the bytes
    of its keys, 8 bytes for each limb of a big integer, and length times
    element size for a sequence), never an allocator capacity or a resident
    set size. The fixed overhead of an EN-1 stored state, of a product state
    of an EN-1 hyper search, of a successor a model expansion returns and the
    graph stores, and of a protocol closure path is 256 bytes each. A protocol
    closure path also counts the bytes of the keys it owns and the size of
    each step it holds. The retained entries are an EN-6 symbolic vertex, a protocol closure path,
    an EN-1 stored state and a model-expansion successor. Each entry SHALL be charged before it is stored, the charges of one item SHALL
    accumulate and SHALL NOT be refunded, and the item's producer, certificate
    checker and witness replay SHALL charge one shared allowance. A per-engine
    byte setting remains a separate local ceiling.

15. **Two sources of one bound.** A caller's value SHALL replace the
    request's value for what the caller names and for nothing else: a caller's
    `accounting.<counter>` value replaces that counter, every other counter
    keeps the request's value, and a caller's stage or observation setting
    replaces the request's value of that setting, a `native-replay/1`
    request's `stage_limits` entry included. A setting given twice by one
    source SHALL be refused. Four bounds are refused when both sources state
    them: a bound an item states in its own member and the caller states by
    setting, `observation_limits` beside a caller observation setting,
    `export.limits` beside the same caller setting, and `clocks`, each as its
    owner states. A request's `output` member beside a caller output override
    is refused likewise.

16. **Every override member is applied or refused.** The override members are
    each accounting counter, `clocks`, `output`, and each stage and
    observation setting. Every run, compile and export route, over source or
    over a checked package, SHALL apply each member the caller gives or SHALL
    refuse it `invalid-request` at stage `request`, exit 20, naming the member
    or setting. No route SHALL ignore one. This holds for the `synthesis`,
    `model_based_test`, `refinement_transfer`, monitor, replay, `call`,
    `clause`, `tl_lowering`, items, verification-plan, compile, export,
    export-evidence and `check` routes. A member the route never
    reads SHALL be refused. A member the route applies SHALL reach every part
    of the run that reads it. Only compile and export write the file an
    `output` override names, so every other route SHALL refuse that override.
    A `synthesis` or `model_based_test` run reads no clock selection, so it
    SHALL refuse a `clocks` override and a non-empty `clocks` member of its own
    request, naming `clocks`. A `native-replay/1` run SHALL apply the caller's
    stage limits and SHALL refuse a `clocks` override and an `output`
    override.

    A caller's `model_check.spill_memory_ceiling_bytes` SHALL apply to every
    FR-126 exact state-key search in the request. Other items SHALL run
    unchanged and receive no spill option. If no item requests such a search,
    the command SHALL refuse the whole request before dispatch with
    `invalid-request`, exit 20, naming the setting.

17. **Finite replay setup.** Source and admitted-package finite replay
    (FR-941) SHALL use the caller's one item meter for model admission and
    claim binding, including admission for each instance. Each stage SHALL
    retain the work already charged. Admission SHALL charge one
    `accounting.work_units` unit per universe and one per key before
    copying it. Binding SHALL charge one unit per population visited and
    one per member type inspected for overlap. It SHALL also charge
    membership comparisons before performing them.

### Settings for successor evaluation

When a route selects `filament.value.accounting/v2`, its supported
`accounting.*` names and bound types are those in the selected policy.
`accounting.work_units` counts successor grants as defined by that policy.
A v1 work quantity or captured oracle is never interpreted under v2.
Route, stage, live-occurrence and named storage caps remain independent.
The selected revision of the accounting definition determines event order
and record shape. The setting names identify counters, not policy selection.

S1, S3, model normalization, monitor preparation and backend preparation
retain their own settings and typed outcomes at their respective
handoffs. A short execution allowance does not deny owning stage work. A
standalone export uses its own export allowance and admits no execution
override. Its incomplete cause follows [FR-1015](FR-1015-request-an-export-and-write-the-export-outcome.md)
and does not attach a runtime location.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-255-AC-1 | For each row of the setting table, driving its stage or operation past that limit at a configured bound `B` returns the code Behavior 1's table gives for the limit's carrying type, with the row's limit kind, bound `B`, the count the refused charge would have reached, and the row's setting name, and, for a `stage_limit_exceeded` row, its catalog record carries fields `kind`, `bound`, `actual` and `setting` holding those values; the caller-budget rows are as Behavior 1 states. The `explore.*` rows return their `Outcome::Bounded` instead, and the supplied-value ceilings, which are not setting-table rows and travel in the typed `limits.supplied` member, return FR-277's phase-marked pre-call limit record. The `format.output_bytes` case uses FR-003's `resource_exhausted` outcome over emitted UTF-8 bytes. | Test (TC-720, TC-931) |
| FR-255-AC-2 | A function `f` whose body is `1 + 1 + 1` (five expression nodes), checked with `s3.nodes` at 4 through a native-run/1 request, renders as "S3 node limit 4 reached (5) at <locus>; raise it with `--limit s3.nodes=<n>`" and does not mention a request entry; checked through a replay request, it renders as "S3 node limit 4 reached (5) at <locus>; raise it with `--limit s3.nodes=<n>` or the replay request's `stage_limits` entry `s3.nodes`". In both messages <locus> renders FR-096's locus of the node whose entry failed, in FSpec FR-461's rendering. | Test (TC-720) |
| FR-255-AC-3 | Each stage's and operation's limits type, including `FormatLimits`, and the call's accounting limits, maps every one of its fields to exactly one setting name, the names across all of them are distinct, and the union of those names equals the names of the setting table and the accounting table together, except that the supplied-value ceilings of FR-277 are not setting-table rows and travel in the typed `limits.supplied` member, and the monitor target's `max_event_rate` (setting name `monitor.max_event_rate`, FR-251) is not a setting-table row because it is an exact fraction and every table row is an unsigned integer. Setting a field through its builder method changes that field's bound and leaves every other field at its prior value. | Test (TC-720) |
| FR-255-AC-4 | For each row of the setting table, an input or operation that reaches that limit at its default succeeds once the row's setting is raised to fit it, through each applicable entry point: the library limits type's builder method, the replay request's `stage_limits` entry of that name, and the settings operation given the operand `<name>=<value>`. `replay.input_bytes`, `format.output_bytes`, and a row whose stage a replay does not run are exercised through the builder and the settings operation; the formatter receives the resulting `FormatLimits`. The supplied-value ceilings of FR-277 are not setting-table rows and travel in the typed `limits.supplied` member, not in `stage_limits`. | Test (TC-721, TC-931) |
| FR-255-AC-5 | The settings operation given `s9.nodes=1`, given `s3.nodes=ten`, given `s3.nodes=-1`, and given `s3.nodes=5` and `s3.nodes=6` together, each returns a usage refusal naming the offending operand, and no stage runs. | Test (TC-721) |
| FR-255-AC-6 | A compile with no limit configured at any entry point runs each stage at the defaults the table lists, and the effective limits a checked package records equal those defaults; an unconfigured format operation uses 1048576 output bytes. | Test (TC-721, TC-931) |
| FR-255-AC-7 | FR-100's `seven` (`tests/fixtures/spine-compile.native`), called under the accounting limits the settings operation returns for the operand `accounting.work_units=0`, settles `Incomplete` naming counter `work_units`, bound 0, count 1 and setting `accounting.work_units`; its outcome names setting `accounting.work_units`. Under the operand `accounting.work_units=1000000` the same call completes with 7. | Test (TC-921) |
| FR-255-AC-8 | For each of the eleven rows of the accounting table, the settings operation given `accounting.<counter>=123456789` returns accounting limits with that counter at 123456789 and the other ten at their accounting-table defaults; given no operand, it returns accounting limits equal to the accounting-table defaults; given `accounting.work_units=18446744073709551615`, it returns `work_units` at `u64::MAX`. | Test (TC-921) |
| FR-255-AC-9 | The settings operation given `depth=1`, the bare counter `work_units=1` and `accounting=1` each returns a usage refusal with cause unknown setting; given `accounting.work_units=ten`, `accounting.work_units=-1` and `accounting.work_units=18446744073709551616` each returns cause not an integer; given `accounting.work_units=5` and `accounting.work_units=6` together returns cause repeated naming `accounting.work_units=6`. Each refusal names its operand, and no stage runs. | Test (TC-921) |
| FR-255-AC-10 | A replay request whose `stage_limits` holds the entry `accounting.work_units` at `B` decodes, and its call runs with `work_units` at `B` whatever the request's accounting limits give `work_units`, and with every other counter at the request's accounting-limits value. For FR-098-AC-9's counterexample, the entry `accounting.work_units` one below the argument's node count settles `inconclusive` with cause `NoValue`, naming `work_units`, and the entry raised to fit replays. | Test (TC-921) |
| FR-255-AC-11 | Two replay requests that differ only in how they reach the same effective accounting limits, one carrying every counter in its accounting limits and no accounting entry in `stage_limits`, the other carrying `accounting.work_units` and `accounting.value_occurrences` only as `stage_limits` entries over accounting limits holding other values for them, give the same function-level value-parity claim identity (`claim()`, FR-357) on every outcome, settle the same, and charge the same. | Test (TC-921) |
| FR-255-AC-12 | Every limit name of the engine table matches `^[a-z][a-z0-9_]*$`; every setting name in the setting and engine tables matches `^[a-z][a-z0-9_]*(\.[a-z][a-z0-9_]*)+$`; and setting names are distinct across the setting, engine and accounting tables. Each engine limits type and the typed inspection operation maps each limit member to the table's (limit name, setting name) pair (`ExactProbLimits.model`'s members map to the `exact_prob.*` product rows; `InspectLimits.max_view_entries` maps to `max_view_entries`/`inspect.max_view_entries`; `TimedSampling.q` maps to none). Each engine's `LimitReached` names its member's pair. The inspection operation's `StageFailure::Limit` identifies `max_view_entries`, its configured bound and attempted count, and `inspect.max_view_entries` (FR-277, FR-297). Method-bound stops (`max_live_instances`, `max_store_buffer`, `max_messages`) retain their owner's member and value naming; their row's setting raises them through the settings operation. `spill_memory_ceiling_bytes` names `spill_memory_bytes` with `model_check.spill_memory_ceiling_bytes` and the configured byte ceiling. A stop outside the listed limits (evaluation meter, `MaxCandidates` of an engine without `ExpansionLimits`, `Time`, `ClauseMeter` or cancellation) is not covered here. Given `model_check.max_states=0`, the settings operation returns a usage refusal naming the operand; given `model_check.witness_samples=0`, it returns `ModelCheckLimits` with `witness_samples` 0. | Test (TC-1161, TC-3245) |
| FR-255-AC-13 | FR-126-AC-8's run stopped by `max_states` 2 settles `incomplete`, `LimitReached{limit: max_states, value: 2, setting: model_check.max_states}`, and the settings operation given `model_check.max_states=3` raises it; FR-101-AC-15's exploration with `max_states` 2 returns `Outcome::Bounded` at `Limit::States` with value 2 under setting `explore.states`, and `explore.states=3` leaves a model check's `max_states` at its default. FR-126-AC-6's `max_automaton_states` 50 stop names `max_automaton_states` and `model_check.max_automaton_states`; a ceiling of 1024 bytes that stops after spill names `spill_memory_bytes`, value 1024 and `model_check.spill_memory_ceiling_bytes`; FR-254-AC-3's `max_sample_steps` 1 stop names `statistical.max_sample_steps`. | Test (TC-1161, TC-3245) |
| FR-255-AC-14 | The settings operation given `smt_encoding.max_constants=8` returns `SmtEncodingLimits` with `max_constants` 8 and its other five members at their defaults, and given `smt.max_solver_steps=1000` and `smt.max_solver_time=5` returns `SmtRunLimits` with those values; given no operand it returns both at the engine table's defaults; given `smt.max_solver_time=0` or `smt_encoding.max_monitor_states=0` it returns a usage refusal naming the operand. A replay request's `stage_limits` entry `smt_encoding.max_constants` at 8 refuses at decode, naming the entry: a replay encodes no SMT query, so it consumes no `smt_encoding.*` setting ("Lifecycle caller-limit coverage"). FR-315-AC-40's `max_constants` 7 refusal names the row's limit name and setting, and FR-182-AC-14's solver stops name `max_solver_steps` with `smt.max_solver_steps` and `max_solver_time` with `smt.max_solver_time`. | Test (TC-1250) |
| FR-255-AC-15 | With no I2 limits supplied by the outer configuration, an I2 v2 read uses work limit 16777216 from `i2.work_units`, logical storage limit 16777216 from `i2.native_join_storage`, and read-storage byte limit 16777216 from `i2.read_storage_bytes`; `V2ReadLimits.storage` has no `Default`, so a limits value built without a native-join storage value does not compile and a fixture states an explicit value. | Test (TC-721) |
| FR-255-AC-16 | Setting `i2.work_units` through the library limits, a replay request's `stage_limits`, and the settings operation changes only `V2ReadLimits.work`; setting `i2.native_join_storage` the same three ways changes only `V2ReadLimits.storage`; setting `i2.read_storage_bytes` changes only `V2ReadLimits.read_storage_bytes`; the FR-517 handoff request's `native_join` work and logical storage follow the first two names. | Test (TC-721) |
| FR-255-AC-17 | `i2.work_units`, `i2.native_join_storage` and `i2.read_storage_bytes` accept 0 and `u64::MAX`; a zero logical-storage bound refuses the nonempty identity join at its first positive storage charge, and a zero read-storage bound refuses the first positive strict-read heap charge; with `u64::MAX` each operation is admitted. | Test (TC-721) |
| FR-255-AC-18 | For an identity-join fixture with measured charges W (work) and S (storage), limits (W, S) admit the join, (W - 1, S) refuses it as a work-budget limit naming `i2.work_units`, and (W, S - 1) refuses it as a logical-storage limit naming `i2.native_join_storage`. | Test (TC-721) |
| FR-255-AC-19 | A refused native join returns the `stage_limit_exceeded`-class refusal with `kind`, `bound`, `actual` and `setting` of FR-255 Behavior 1; IR's `ExactTypeProjectionError` has code `exhausted_work` or `exhausted_storage` and no separate public `cause` field, and `NativeJoinBudget::first_unpaid()` reports the first denied kind and amount. | Test (TC-721) |
| FR-255-AC-20 | Setting `emit.output_bytes` through the emit limits' builder, a replay request's `stage_limits` and the settings operation changes only `EmitLimits.output_bytes` (`PackageLimits.output_bytes` of the compile lifecycle); `EmitLimits` has no `Default`, so a limits value built without an output-byte value does not compile and a fixture states an explicit value; the outer configuration's `PackageLimits::default()` supplies 16777216; and the setting accepts 0 and `u64::MAX`. | Test (TC-721) |
| FR-255-AC-21 | The settings operation given `explore.workers=4` returns caller limits whose `workers.explore` is 4, `workers.model_check` and `workers.statistical` are 1 and every limit is at its default; likewise `model_check.workers=2` and `statistical.workers=8`. Given `explore.workers=0` it returns a usage refusal naming the operand with cause `invalid_runtime_input`/`invalid-value`; given `explore.threads=4` it refuses an unknown setting. None of the three worker names appears in the engine limit table, and `explore.workers=2` leaves `explore.states` at 10000000. | Test (TC-720) |
| FR-255-AC-22 | The settings operation lists `export.output_bytes`, `export.nodes` and `export.work_units` with defaults 16777216, 100000 and 16777216, equal to the defaults of `emit.output_bytes`, `s3.nodes` and `s3.work_units`; given `export.nodes=7` it changes only that export limit; and an export of FR-756-AC-1's counter under `export.work_units` 1 stops `incomplete` naming `export.work_units`, bound 1, exit 22. | Test (TC-2993) |
| FR-255-AC-23 | Native analyze probability items with omitted candidate and accounting settings use local `expansion.max_candidates` 1000000 and cumulative `accounting.work_units` 1000000 for either engine; an analyze verification-plan `model_based_test` step with omitted candidate setting uses `AnalyzeLimits.expansion.max_candidates` 200000. Supplying a different candidate bound B preserves B in that member, and a different accounting bound C preserves C. The local ceiling stops as `max_candidates` with `expansion.max_candidates`; the cumulative bound stops as `work_units` with `accounting.work_units`. Neither default is `u64::MAX`, and starting an expansion or clause does not renew cumulative work. | Test |
| FR-255-AC-24 | The `analyze`, `monitor` and `replay` command entry points accept exactly the operation-relevant caller-limit settings enumerated in “Lifecycle caller-limit coverage”; each accepted setting changes only its corresponding bound, while recognized but operation-unavailable settings are refused before work. Monitor accepts `monitor.preparation_work_units` and `monitor.preparation_storage`; for a request with `target`, it requires and accepts `monitor.max_activations`, which sets only `MonitorTarget.max_activations` / plan-root `activation_capacity`; without `target`, `monitor.max_activations` is operation-unavailable and no preparation occurs. With a target, each preparation setting is enforced: if its bound is one less than the preparation charge, the request returns `stage_limit_exceeded` before reading records with the exact `kind`, `bound`, `actual` and setting name of FR-255 Behavior 1; setting it to the measured charge permits preparation. Replay accepts the stage settings it executes plus `replay.input_bytes` through its replay-reader argument, but not as a `stage_limits` member. | Test (TC-721) |
| FR-255-AC-25 | An `analyze` request whose item states an engine limit in its own member (for example a `simulation` item with `max_steps` 5 or a probabilistic item with `limits.max_states` 5) and whose caller also passes that setting (`--limit simulation.max_steps=2`) is refused `invalid-request` naming the item and the setting, exit 20, with no item run; with the item silent, the caller's bound takes effect on the source route and the package route alike. | Test (TC-721) |
| FR-255-AC-26 | For every setting-table row, setting its value to the maximum representable value of the bound's type is accepted and preserved unchanged by every entry point listed for that row; a setting above that type's maximum cannot be represented and is refused at the entry point's input boundary. No setting applies an additional configured ceiling. | Test (TC-720) |
| FR-255-AC-27 | Given no setting, the settings operation returns `s1.tokens` 100000, `emit.output_bytes` 16777216, `zone_check.max_symbolic_states` 1048576, `zone_check.max_check_work` 100000 and `analysis.retained_bytes` 4294967296. Given `analysis.retained_bytes=0` or `zone_check.max_check_work=0`, it returns a usage refusal naming the operand. | Test |
| FR-255-AC-28 | A setting bound of 3, charged one unit at a time by two parts of one item that share its allowance, admits the first three charges and refuses the fourth with bound 3, count 4 and the setting's name; the step the fourth charge would have paid for does not run. | Test |
| FR-255-AC-29 | A refinement check (`check_refinement`) with a protocol binding, run with `analysis.retained_bytes=1`, stops at its first closure path, before that path is stored, with `LimitReached{limit: retained_bytes, value: 1, setting: analysis.retained_bytes}`. Two runs give equal outcomes. | Test |
| FR-255-AC-30 | Replaying a protocol refinement step whose check needs at least three transitions, with the `ModelCheckLimits` the caller gives the replay holding `max_transitions` 2 (the protocol closures of the replay share that allowance), stops naming `max_transitions`, value 2 and setting `model_check.max_transitions`, and expands no third transition. | Test |
| FR-255-AC-31 | A replay of a clause over a model with caller setting `emit.output_bytes` 1 returns `stage_limit_exceeded` with bound 1 and setting `emit.output_bytes`. A hyper clause whose body has five expression nodes (`1 + 1 + 1`), checked with `s3.nodes` 4, returns `stage_limit_exceeded` with bound 4, count 5 and setting `s3.nodes`. An 11-byte snapshot read with `observation.input_bytes` 10 refuses with bound 10, count 11 and that setting. | Test |
| FR-255-AC-32 | A synthesis request whose own accounting gives `work_units` 1000000, run with the caller override `accounting.work_units=0`, settles `incomplete` naming `work_units`, bound 0, count 1 and setting `accounting.work_units`. A `refinement_transfer` request and a monitor request whose checked source holds `1 + 1 + 1`, each run with `s3.nodes` 4, return `stage_limit_exceeded` with bound 4, count 5 and setting `s3.nodes`. | Test |
| FR-255-AC-33 | A synthesis run given a clocks override both by its request and by its caller, and any run given one `--limit` setting twice, are refused before work starts. A `native-replay/1` run given a clocks override or an output override is refused `invalid-request` naming it. | Test |
| FR-255-AC-34 | A synthesis request whose own accounting gives `work_units` 1, run with the caller override `accounting.work_units=1000000`, runs under 1000000 and does not stop on `work_units`; the same request with the caller naming only `accounting.value_occurrences` keeps `work_units` 1 and settles `incomplete` naming it. A `native-replay/1` run whose request's `stage_limits` gives `s1.tokens` 1, run with the caller setting `s1.tokens` at its published default 100000, runs under 100000. | Test |
| FR-255-AC-35 | A `synthesis` request and a direct `model_based_test` request that each carry a non-empty `clocks` member are refused `invalid-request` naming `clocks`, exit 20; each request without the member, run with a caller `clocks` override, is refused the same way. A `clause` run over a selected package and an export, each given a `clocks` override, are refused naming `clocks`. | Test |
| FR-255-AC-36 | Given a caller `output` override naming a new path, each of these runs is refused `invalid-request` naming `output`, exit 20, and no file exists at the path afterwards: `synthesis`, `model_based_test`, `refinement_transfer`, monitor, `native-replay/1`, `call` and `clause` (each from source and from a package), `tl_lowering`, an items run with a clause selection, an items run with only a `value_invariants` selection, a verification-plan run and `check`. | Test |
| FR-255-AC-37 | A `call` run from source and a `clause` run from source, each given the caller setting `export.output_bytes` 1, are refused `invalid-request` naming `export.output_bytes`, exit 20. A `call` run over a package and a synthesis over a package, each given `s1.tokens` 1, are refused naming `s1.tokens`, since neither reads source text. | Test |
| FR-255-AC-38 | An export and an export-evidence run, each given the caller override `accounting.work_units=5`, and a compile given `accounting.work_units=5` or an observation setting, are refused `invalid-request` naming the counter or setting. A `check` run given a `clocks` override or an accounting counter is refused naming it; given `s1.tokens` 1 over a source of more than one token, it either stops at that bound or is refused naming `s1.tokens`, and never reports the source as checked. | Test |
| FR-255-AC-39 | A `clause` run over a selected package, given the caller setting `observation.input_bytes` one byte below the length of its observation file, stops at that bound naming `observation.input_bytes`, as the same run from source does. | Test |
| FR-255-AC-40 | A deadlock-freedom analyze item over a model subject, decided by EN-1, run with `analysis.retained_bytes=1`, stops before it stores its first state, with `LimitReached{limit: retained_bytes, value: 1, setting: analysis.retained_bytes}`. The same item with no setting settles as it does at the published default. | Test |
| FR-255-AC-41 | A synthesis goal whose typed expression has five nodes, checked under a caller's `s3.nodes` 4, is refused at the typing stage naming the node limit, bound 4 and count 5; under `s3.nodes` 5 it checks. | Test |
| FR-255-AC-42 | An EN-1 liveness item over a model or protocol subject charges `analysis.retained_bytes` for each product state before storing it: run with `analysis.retained_bytes=1`, it stops with `LimitReached{limit: retained_bytes, value: 1, setting: analysis.retained_bytes}`; a model liveness item whose product has four states stops likewise at 1024, and with no setting settles as it does at the published default. | Test |
| FR-255-AC-43 | An EN-1 hyper item over a lockstep clause, run with `analysis.retained_bytes=1`, stops before it stores its first product state with `LimitReached{limit: retained_bytes, value: 1, setting: analysis.retained_bytes}` and stores none; two runs give equal outcomes, and with no setting the item settles as it does at the published default. | Test |
| FR-255-AC-44 | An EN-1 state-graph item over a model subject with an enabled step, run with `analysis.retained_bytes=1`, stops before it stores the first successor its expansion returns, with `LimitReached{limit: retained_bytes, value: 1, setting: analysis.retained_bytes}`, and its graph holds only the initial states; with no setting it settles as it does at the published default. | Test |
| FR-255-AC-45 | At the published defaults, each of these crash-size inputs ends typed, never in a crash, an unbounded run or an untyped failure, and the limit one short of it refuses naming the setting, the bound and the count: a package of 1,000 declared types admits under `model.declaration_records`, and with `model.declaration_records` one record short of its records the model intake refuses naming `model.declaration_records` and the record that passes the bound; a 1,000-link `redefines` chain links under `model.family_steps`, and with `model.family_steps` 999 the dispatch walk stops `Incomplete` naming `model.family_steps`; a snapshot sequence of 100,000 elements is refused `stage_limit_exceeded` naming `observation.input_bytes`, with that raised naming `observation.values` with bound 100000 and count 100001, and with both raised refused `cardinality_out_of_bound` by the declared collection maximum. Nesting 1,000 deep (FR-106-AC-16, FR-256-AC-1) and flat chains of 10,000 are bounded by their own criteria. | Test |
| FR-255-AC-46 | A package of 1,011 declaration records run with `model.declaration_records` 1,010 refuses a denied charge with `actual` 1011 and `next_charge` 1011, not 2021; a 1,000-link chain normalized with `model.derivation_facts` 1,504,501 refuses with `actual` 1504502; a cumulative counter reports its prior usage plus the denied amount (usage 8 and amount 3 give 11). | Test |
| FR-255-AC-47 | A protocol system whose replay retained bytes are bounded to 1 (`bound_replay_retained`), checked directly by `check_protocol_initial`, stops at its first closure path with `LimitReached{limit: retained_bytes, value: 1, setting: analysis.retained_bytes}` and stores none; a protocol system nobody bounded takes `model_check.max_transitions` 100000000 and `analysis.retained_bytes` 4294967296 for its replay, and the value-check `evaluate` and `replay` of one assignment take `max_cases` 1048576; a value evaluation that passes its case budget returns `CaseLimit`, which the backend-agreement recheck refuses as `resource_exhausted` naming `value_check.max_cases`. The `analysis.retained_bytes` allowance of one refinement item is one allowance for its check and for the replay of its counterexample (`RefinementReplayRequest::retained` supplies the item's allowance to `replay_refinement_trace`, not a fresh one): bounded one byte under what the two retain together, the check holds and the replay's closure stops at that bound. The assumption-witness replay charges its roots and each closure path it queues, by the formula of the step check's closure paths, and counts every successor an expansion yields against `max_transitions`; with a non-empty internal initial closure, an allowance of the root's bytes stops it at the first successor with `LimitReached{limit: retained_bytes, value: <that allowance>}`. | Test |
| FR-255-AC-48 | `make limit-literals` runs `arch-lint limit-literals --fsl .` and exits nonzero, listing the file, kind and counts, when a production file holds more findings of a kind than its row of `tools/arch-lint/limit-literals.allow` allows, or fewer; it exits zero over the workspace at the allowlist. The failure prints each failing key's sites as `path:line: kind` and says to bound the site with the budget or to name an exception with a reason and ticket for review; it does not invite adding a row. Every row's reason names a ticket, and a baseline row (`baseline N at QSL-3573`) raised above N fails unless its reason names a ticket other than QSL-3573. | Test |
| FR-255-AC-49 | `analyze`'s caller limits, and `monitor`'s beside routed items, accept the eleven `model_check.*` settings, `hybrid.max_solver_steps`, `hybrid.max_solver_time`, `certificate_check.max_certificate_edges`, `certificate_check.max_certificate_bytes`, `certificate_check.max_working_bytes` and the six `smt_encoding.*` settings, and list `expansion.max_candidates` among the accepted settings. Each accepted bound reaches the item that reads it: a `temporal-satisfaction` item over a model runs under a caller's `model_check.max_states` 1 and stops naming that limit and setting; a positive caller's `model_check.spill_memory_ceiling_bytes` reaches EN-1 and, when the ceiling prevents progress after spilling, stops as `limit_reached` with the exact byte bound; a hybrid item silent on `hybrid.limits` carries the caller's bounds, and a caller's `hybrid.*` bound of 0 or above 9007199254740991 refuses `invalid-request` naming the setting, with no bound changed to fit; a temporal item carries the caller's `smt_encoding.*` bounds as its encoding limits; a conformance check, the replay of its counterexample and that counterexample's subject use the caller's `model_check.max_live_instances`; a certificate checker runs under the caller's edge and byte bounds, and a probability item's document under its byte and working-byte bounds. An item that states the same bound itself is refused `invalid-request` naming the item and the setting before any item runs, over a source program and over a package selection alike; an item over a timed model that states `temporal.limits.max_states` states `zone_check.max_symbolic_states` and does not conflict with a caller's `model_check.max_states`. | Test (TC-721, TC-3245) |
| FR-255-AC-50 | The settings operation, direct emission limits, spine package limits and replay stage-limit overrides accept emit.use_location_work_units and emit.use_location_storage, each with default 16777216 and explicit zero preserved. Each override changes only its named producer allowance. A producer denial names that setting with its configured bound and attempted count; independent output-byte and I2 read limits retain their own settings and counters. Neither lower helpers nor each new root creates a replacement allowance. | Test |
| FR-255-AC-51 | The strict V2 reads used to admit the packages created by export, synthesis and package-run charge their heap-byte requests to `i2.read_storage_bytes`; with bound zero, a fixture that requests heap is refused naming the setting, bound 0 and attempted byte count, and with a bound equal to the measured request each path admits. Changing this setting leaves `i2.native_join_storage` unchanged. | Test (TC-721) |
| FR-255-AC-52 | A `native-replay/1` run given the caller override `analysis.retained_bytes=1` is refused `invalid-request` naming `analysis.retained_bytes`, and a `native-replay/1` request whose `stage_limits` holds that entry is refused `invalid-request` with the decode cause `invalid_runtime_input/unknown-member` naming it: a native replay opens no refinement system, so it has no retained allowance to bound (extends FR-255-AC-33). | Test |
| FR-255-AC-53 | A value synthesis run given an observation setting such as `observation.input_bytes` is refused `invalid-request` naming it, with the compile done and before package admission and before any identity row is built: the same run also given `i2.nodes=1`, which fails admission, is refused naming the observation setting, not the admission failure. | Test |
| FR-255-AC-54 | A source package whose synthesis claim bodies (each `satisfies` and `objective` expression) each fit under `s3.nodes` but together exceed it is refused `stage_limit_exceeded` naming `s3.nodes`, as a single body over the bound is (FR-255-AC-41). | Test |
| FR-255-AC-55 | A plan synthesis run given an observation setting such as `observation.input_bytes` applies it: with the setting below the size of its initial snapshot the run is refused naming `observation.input_bytes`, and with the setting above it the plan search runs. | Test |
| FR-255-AC-56 | The synthesis claim bodies of FR-255-AC-54 check under `s3.nodes` at the least bound that holds all of them, and are refused naming `s3.nodes` at one unit below it: the bound is the package's total, not each body's (NFR-011). | Test |
| FR-255-AC-57 | When an `analyze` run is given `--limit i2.work_units=B` (or any other `i2.*` setting), the system shall start every replay re-read of a package it emitted under the replay request's `stage_limits` holding the run's `i2.*` bounds, so that a model whose counterexample replay needs more than the published default and fewer than `B` replays and settles as the violation, and the re-read never runs under the published default in place of the caller's bound (QSL-4020). | Test |
| FR-255-AC-58 | If a replay re-read exhausts an `i2.*` budget, then the system shall settle the item `inconclusive` `replay_refused` naming the setting (such as `i2.work_units`), its configured bound and the attempted count, and shall not report the bare code `stage_limit_exceeded` alone (QSL-4020). | Test |
| FR-255-AC-59 | The settings operation lists `export_evidence.max_wall_time`, `export_evidence.max_memory`, `export_evidence.max_output` and `export_evidence.max_artifact` with defaults 120, 2147483648, 4194304 and 16777216; an `export_evidence` run given each of them applies it and a run of every other route, the ordinary export included, given one is refused `invalid-request` naming it, exit 20; a `native-replay/1` request, `analyze` and `monitor` refuse them as unavailable settings. | Test (TC-2872) |
| FR-255-AC-60 | The settings operation lists `generate.output_bytes=16777216` and `generate.work_units=16777216`; a native-generate run applies each limit, reports its setting and exact bound when reached, and the `generate.work_units` counter charges one unit per dispatched item-target call. Each setting is available to `generate` and refused as unavailable by unrelated operation limits. | Test |
| FR-255-AC-61 | The caller's EN-6 `zone_check` limits and the zone search request use the same declared `ZoneCheckLimits`, whose four fields default to FR-239-AC-7's bounds from the setting table. | Test |
| FR-255-AC-62 | A monitor caller sets `progress.covered_positions` to 2 and runs FR-993-AC-3's third fingerprinted sample. Batch monitoring returns its original progress-limit result naming `progress.covered_positions` with bound 2. A stepping session that already holds two fingerprints refuses the progress assertion that would cover a third and retains that ledger unchanged, including after a clause has settled. The command's resolved monitor limits carry the caller's 2 into the shared carried-clause limit view; absent the setting they carry its published default. | Test |
| FR-255-AC-63 | An analyze request, a supplied-trace replay and a model simulation request carry the five resolved model-subject limits (normalization, observation, per-expansion candidates, evaluation meter and emission) as one declared `SubjectRunLimits`. A caller that sets a distinct value in each of the five sees all five unchanged in the limits the supplied-trace replay runs under. | Test |
| FR-255-AC-64 | An analyze caller that sets `zone_check.max_symbolic_states`, `zone_check.max_symbolic_transitions`, `zone_check.max_automaton_states` and `zone_check.max_zone_bytes` to four distinct non-default values has all four reach the zone search limits unchanged. | Test |
| FR-255-AC-65 | Setting a `model_check.*` value changes none of the four `zone_check` limits the zone search receives. | Test |
| FR-255-AC-66 | For each native operation above, the system enforces the route's measured work and storage boundaries through its `NativeJoinBudget` alone, with no corresponding charge or size admission in the shared item `Budget`. | Test |
| FR-255-AC-67 | When a package recording's original result is read back one unit below its measured storage need, the system reports the denial with `i2.native_join_storage`, its configured bound and a positive consumed storage count from that read-back's `NativeJoinBudget`. | Test |
| FR-255-AC-68 | For both work and output-byte denials, the typed output failure retains the original limit, consumed count and requested amount. The diagnostic's wire `details` contain exactly `kind`, `bound`, `actual` and `setting`, with the bound and the sum of consumed and requested amounts as decimal strings. With `accounting.work_units=0`, the first one-unit charge to retain the run-end result of TC-720's verification plan leaves step `safe` `incomplete`, exit 22. Its `stage_limit_exceeded` diagnostic has cause `work-budget-exceeded` and details `{"kind":"work-budget-exceeded","bound":"0","actual":"1","setting":"accounting.work_units"}`. | Test (TC-720) |
| FR-255-AC-69 | Given an admitted model with a population whose first member type must be checked for overlap, finite replay claim binding under `accounting.work_units=1` charges the population visit and refuses the first member inspection, naming `accounting.work_units`, bound 1 and attempted count 2. | Test |
| FR-255-AC-70 | With one universe of at least three keys and `accounting.work_units=3`, finite replay model admission charges the universe and the first two keys. It refuses the third key before copying it, naming `accounting.work_units`, bound 3 and attempted count 4. | Test |
| FR-255-AC-71 | An `analyze` request with a caller's `model_check.spill_memory_ceiling_bytes` applies it to every FR-126 exact state-key search. With a one-byte ceiling, the protocol `global-conformance` deadlock-freedom search in TC-721 step 15 and the temporal search in TC-3245 each stop as `incomplete` naming `spill_memory_bytes`, the setting and value 1. A value-validity item alongside a search runs unchanged without the option. With no search item, the request refuses before dispatch at stage `request`, exit 20, with `invalid-request` naming the setting. | Test (TC-721, TC-3245) |
| FR-255-AC-72 | For checked navigation and completion on a document without imports, a control request with the default limits succeeds. A separate request with `accounting.work_units=0` stops at the first positive output work charge, and one with `emit.output_bytes=0` stops at the first positive native materialization charge. Each current answer carries the original typed output denial, bound and consumed count 0, the positive requested amount, and the exact request point. The catalog names the corresponding setting and attempted count. A stale receipt exposes no denial or applicable payload. | Test (TC-720) |
| FR-255-AC-73 | For the S1, S3, model normalization, monitor and backend preparation handoffs, a short stage allowance with ample execution names the stage's setting and its existing typed stop. With the stage admitted and a short v2 execution allowance, denial names the accounting setting at the checked execution event. The preparation debit is absent from the execution prefix. | Test |

## Status

The existing setting table, the one-mapping-per-limits-type rule, the
builders, the settings operation, a request's `stage_limits` and their
defaults are implemented (TC-720, TC-721). FR-255-AC-15 to FR-255-AC-19 specify native-join
setting bindings, defaults and refusals; their implementation is not yet complete.
Of the retained entries, the states of EN-1's safety and reduced searches
(FR-255-AC-40), the product states of its liveness searches (FR-255-AC-42),
the product states of its hyper searches (FR-255-AC-43), the successors of
its state-graph expansion (FR-255-AC-44), the closure paths of a protocol
refinement (FR-255-AC-29) and EN-6 symbolic vertices charge
`analysis.retained_bytes`. The model states a liveness search keeps where its
automaton has no move, and the product states of a refinement search, do not
yet charge it. No analyze item builds a protocol-abstract refinement yet, so
FR-255-AC-29 is reached through `check_refinement` with a protocol binding.
FR-255-AC-30 is implemented in `replay_refinement_trace`, whose native `RefinementReplayRequest` retains the original
`model_check` limits: the protocol closures of one replay share the
`max_transitions` allowance, and the analyze refinement item passes its own.
No replay request route carries `stage_limits` into that call yet: the
caller retains its `ModelCheckLimits` in the native replay request.
The replay closure paths, the public
`check_protocol_initial` and `check_protocol_step` when called directly, and
the closure of the protocol assumption-witness replay
(`replay_protocol_assumption_witness`) are bounded (FR-255-AC-47): a system
nobody bounded runs its replay under the published `model_check.max_transitions`
and `analysis.retained_bytes`, the closure paths of a direct call are charged
to `analysis.retained_bytes` before they are stored, and the witness replay
charges its roots and each closure path it queues to both, by the same
byte formula as the step check's closure paths. `replay_refinement_trace` and
the timed replay install the transition allowance once on their fresh checker
systems. A supplied item retained-byte allowance keeps its existing shared
counters; opening a checker system does not reset that allowance.
`NormalizationLimitKind::is_cumulative` derives from `Setting::count_kind`, so
one table decides which model counters are cumulative and which high-water
(FR-255-AC-46); the step ceilings `ancestor_steps` and `family_steps` are
cumulative by that table.
The item-level retained-allowance test (`an_item_retained_allowance_bounds_the_check_and_the_counterexample_replay`)
proves that the replay's closure is charged to the allowance the caller hands it and stops at its bound. It
does not show that the check and the replay spend one allowance: the check of its fixture is not asserted to
retain bytes. No analyze item builds a protocol-abstract refinement yet, so the item route is exercised at the
API (`check_refinement` plus `replay_refinement_trace` with the original retained allowance), not through `analyze`.
The `limit-literals` scan compares counts per file and kind. A swap within a
file, one site bounded while another is added under the same kind, keeps the
count and passes; the gate does not fingerprint sites. That is a documented
limitation, and review of the allowlist rows and of the diff covers it.
Named exceptions to the literal-limit rule: the value-check `evaluate` and
`replay` of one assignment run under the published `max_cases` default
1,048,576 (not `u64::MAX`); the position walk of a checked type environment in
the value-check target's extent classification passes `u64::MAX` because the
package's own `s3.nodes` bounds the types it reads and a refusal leaves the
extent unclassified; FR-100's default accounting leaves the ten counters
other than `work_units` at `u64::MAX`; and every `SCALAR_LIMITS_UNLIMITED`
meter in `fsl-eval` is test code. `make limit-literals` fails on any
other production use of a type's maximum, an `UNLIMITED` constant or an
`unbounded()` constructor beyond the rows of `tools/arch-lint/limit-literals.allow`;
the rows other than those named here are a baseline that is read and removed
row by row, never added to (FR-255-AC-48). The model expansion's per-expansion candidate counter (`CandidateCount` in `fsl-eval`'s
model walk) is not a second allowance: it counts the candidates of one expansion against the
`expansion.max_candidates` the caller's limits give, starts at zero for each expansion, and ends in
the expansion stop the case generation settles (FR-752), where the shared `Budget` is cumulative per
item and ends in a `LimitExceeded`. The EN-1 hyper subject precheck (HC-8) charges its subject states
to `analysis.retained_bytes` like the product states.
FR-255-AC-31 is tested for `observation.input_bytes` (a snapshot), for
`emit.output_bytes` (a clause replay over a model, source route; a package
run emits nothing and has no emission to bound) and for `s3.nodes` (a hyper
clause).

Backing of the criteria:

The `inspect.max_view_entries` row and its typed-view behavior are specified
here for QSL-600; their implementation is not yet complete.

- FR-255-AC-1 is stage-driven for the step ceilings and the byte limits: the step
  ceilings (`model.ancestor_steps`, `admission.ancestor_steps`,
  `model.family_steps`) carry their setting and the count reached in the
  model refusal cause itself, and `intake.input_bytes` in the intake
  refusal (FR-260-AC-4).
- FR-255-AC-3 compares the limits types against the table in this file.
- FR-255-AC-4 is stage-driven through the settings operation and a request's
  `stage_limits` for `s1.tokens`, `s3.nodes`, `s3.work_units` and
  `identity.input_bytes`, and through the stage's own limit raise for
  `library.*`, `admission.population_members`, `admission.work_units` and
  `model.dispatch_candidates`; every other row is checked at the entry
  points (the setting is accepted and sets its field) and not re-run
  through its stage.

## Dependencies

- The owners of the engine table's members: FR-120, FR-126, FR-166, FR-184,
  FR-191, FR-194, FR-203, FR-209, FR-225, FR-239, FR-245, FR-247, FR-250,
  FR-254, FR-297 and FR-315.
- [ADR-030](../decisions/ADR-030-arbitrary-nesting-depth-no-fixed-caps.md)
  D-3 decides the setting names, the three entry points and the rendering.
- ADR-029 CB-1: the user CLI is the driver's (`quire`), and it exposes the
  caller limits through the settings operation.
- [FR-096](FR-096-stage-limits-refusal-records-and-readers-carry-a-locus.md)
  defines `LimitExceeded`, its kinds and each producer's locus.
- [FR-098](FR-098-execute-a-replay-request.md) and
  [FR-263](FR-263-replay-at-any-depth-under-the-request-limits.md) carry the
  request's `stage_limits`.
- [ADR-014](../decisions/ADR-014-temporal-trace-and-boundedness-architecture.md)
  §2: an absent bound is inherited from its published default.
- FSpec FR-461 owns the naming rule and the rendering this requirement
  applies.
- [FR-100](FR-100-run-a-named-function-through-the-spine.md) gives a call's
  accounting defaults and its request's `accounting` member, and
  [FR-286](FR-286-serialize-every-outcome-as-one-json-outcome-document.md)
  serializes a reached budget's setting.

## References

- FSpec FR-146: no checking depth limit, and a host stack limit is never an
  outcome.
- FSpec FR-460, the ecosystem depth rule; FR-461, the limit, value and
  setting a reached limit names; and FR-323 `stage_limits`, the request's
  setting entries (Linear STD-143, which supersedes STD-125).
- Linear QSL-381.

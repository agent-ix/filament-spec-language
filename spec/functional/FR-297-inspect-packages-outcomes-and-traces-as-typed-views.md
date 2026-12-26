---
id: FR-297
title: "Inspect packages, nodes, outcomes, counterexamples, traces and state graphs as typed views"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/ADR-029
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-275
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-095
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-276
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-277
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-286
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-290
    type: references
  - target: "ix://agent-ix/filament-specification/FR-300"
    type: depends_on
  - target: "ix://agent-ix/filament-specification/FR-301"
    type: references
  - target: "ix://agent-ix/filament-specification/FR-322"
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-531
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-665
    type: references
---
# FR-297: Inspect packages, nodes, outcomes, counterexamples, traces and state graphs as typed views

## Description

`inspect` returns typed views (ADR-029 IN-1). It lives in FSL layer P, crate
`fsl-inspect`, above the qualified core. Each view locates source through the
occurrence-keyed source map (FR-095), never by reparsing text (ADR-011
FB-01).

| View | Shows |
| --- | --- |
| Package | `package_id`, dependency closure, model selections, exported declarations, requirement records, the v2 capability report |
| Node | A checked node by `NodeKey` or occurrence key: kind, type, source regions, requirements |
| Outcome | Item, disposition, terminal result, typed cause, catalog code, `Locus` |
| Counterexample | Decoded assignments under the parameter names and the function's `QualifiedName`, with the `trusted` label where it applies (FR-290) |
| Trace | A finite trace or a lasso: positions, loop start, the state at each position, the deciding position |
| State graph | The states and transitions a simulation (FR-120) or model-check run retained |

## Inputs

A typed request containing a package, outcome, counterexample, trace or
retained graph and its view selector; the package's associated source map;
limits and `&Cancel`
([FR-275](FR-275-take-a-typed-request-limits-and-cancel-on-every-lifecycle-operation.md)).
Package and node inputs carry checked package authority. An outcome, trace,
counterexample or graph input carries the producing operation's typed value;
serialized JSON and rendered text do not establish that authority. A
`view-request/1` document therefore binds only a package or node subject; a
well-formed document naming an outcome, counterexample, trace or state-graph
view refuses `inspection_refused` with cause `incompatible-selection`, naming
the view. A result kind is queried through its typed `QuerySubject` variant
([FR-1068](FR-1068-evaluate-a-view-request-through-fsl-inspect-query-view.md)).

The inspect limits value SHALL include `InspectLimits.max_view_entries`, with
the default FR-255 publishes for `inspect.max_view_entries`. Each selected
collection entry materialized into the typed view consumes one entry from one
cumulative budget for the selected view: a
dependency, model selection, export, requirement or capability-report record
in a package view; an occurrence or source-map region in a node view; an
assignment in a counterexample view; a position in a trace view; or a state
or transition in a state-graph view. Fields that identify the view or one
selected object, and scalar outcome fields, consume no collection entries.
Inspection checks the bound before materializing the next entry. If that
charge would exceed the configured bound, its attempted entry count is the
configured bound plus one, and inspection returns
`StageFailure::Limit` identifying `max_view_entries`, its configured bound,
the attempted entry count and `inspect.max_view_entries`, with no view or
partial content. An empty view succeeds when the bound is zero. This budget
bounds typed view construction; FR-298's separate `render.output_bytes`
continues to bound rendering of the completed view.

The selector identifies one of the six views above. A node selector contains
either a `NodeKey` scoped to the selected package or an `OccurrenceKey` in
that package's source map. It does not accept a printed declaration name as
a substitute for either identity.

## Outputs

`Result<Staged<View>, StageFailure<InspectCause>>`, following
[FR-275](FR-275-take-a-typed-request-limits-and-cancel-on-every-lifecycle-operation.md).
`View` has distinct typed variants for the six rows above. Its fields retain
the owning types for package and node identity, values, terminal records,
source regions and loci; display strings do not replace them.

Inspection refusals distinguish an incompatible input/view selection, an
unknown node, an unknown occurrence, unavailable retained content and
unresolvable source correspondence. They retain the requested selector and,
when the request selects a package, its `package_id`. Cancellation, limits
and faults use the existing stage failure categories. A refusal or stopped
operation returns no successful `View`.

## Behavior

- The `inspect` operation shall build the selected view from the typed
  package, outcome or graph and its source map.
- Each view shall locate source regions through the occurrence-keyed source
  map, and shall not reparse source text.
- If a node selector names no node of the package, then `inspect` shall
  refuse naming the selector and the package's `package_id`.
- The counterexample view shall show each assignment under its parameter's
  declared name and the function's `QualifiedName`, and the `trusted` label
  when the record carries it.

### Typed projection and selection

- The `inspect` operation SHALL project only the supplied typed value; it
  SHALL NOT execute, analyze, monitor, replay or re-check a package to fill
  missing view content.
- When a selector is incompatible with the supplied input, `inspect` SHALL
  refuse with an incompatible-selection cause. A typed request may instead
  exclude this combination at construction; it SHALL NOT silently select a
  different view.
- When a node selector contains a `NodeKey`, `inspect` SHALL resolve it
  through the selected package's checked node identity and emission mapping.
  A wire node id SHALL NOT be converted into a `NodeKey`.
- When an occurrence selector names a mapped node with an absent role or
  ordinal, `inspect` SHALL refuse with an unknown-occurrence cause distinct
  from an unknown-node cause.

### Source correspondence

- When a node is selected by occurrence, its view SHALL retain exactly that
  occurrence's regions in their stored order, including repeated regions.
- When a node is selected by `NodeKey`, its view SHALL retain every mapped
  occurrence separately, keyed by its role and ordinal, with each occurrence's
  regions in their stored order. It SHALL NOT pick one representative source
  occurrence for a shared node.
- When an input carries a `Locus`, the view SHALL retain that locus unchanged.
  A region locus denotes that region; an occurrence locus resolves through
  the associated package source map using
  [FR-095](FR-095-occurrence-keyed-source-map-and-locus.md).
  An artifact locus retains its artifact position and denotes no source
  region. An absent locus remains absent.
- If a required occurrence cannot be resolved through the associated map,
  then `inspect` SHALL return the typed source-correspondence refusal and
  SHALL NOT invent a region or consult another package's map.
- The `inspect` operation SHALL require no source bytes to construct these
  regions. Source snippets and line/column rendering belong to
  [FR-298](FR-298-render-outcomes-and-views-from-typed-values.md).

### Result fidelity and bounded work

- The package view SHALL preserve the complete dependency closure, model
  selections, exported declarations, requirement records and capability
  report of the supplied package, including empty collections.
- The outcome view SHALL preserve the selected item's disposition, terminal
  result, typed cause, catalog code and optional locus. Inspection SHALL NOT
  strengthen a result's certification or turn a refused, incomplete or
  unsupported result into a successful result.
- The trace view SHALL preserve the input's position order and multiplicity,
  states, optional loop start and optional deciding position. A finite trace
  SHALL retain absence of a loop start, and inspection SHALL NOT append a
  closing state to a lasso.
- The state-graph view SHALL contain exactly the states and transitions
  retained by its producer, including their identities and endpoints. A
  partial retained graph remains partial; its producer's completion status
  SHALL remain visible. If no graph was retained, then `inspect` SHALL
  refuse with unavailable-retained-content; a retained empty graph remains
  a successful empty view.
- The `inspect` operation SHALL apply the caller's limits and cancellation
  through [FR-277](FR-277-bound-every-lifecycle-operation-by-caller-limits.md)
  and [FR-276](FR-276-cancel-a-lifecycle-operation.md). It SHALL NOT return
  an unmarked truncated view when inspection stops.

The state-graph contract depends on the E11 retained-graph producer. Its
absence does not authorize a replacement graph, a new execution, or a claim
that the state-graph acceptance is implemented. Rendering remains the separate
contract in [FR-298](FR-298-render-outcomes-and-views-from-typed-values.md).

## No CLI form for the views

The CLI serves none of the six views. No `fsl` verb or option writes a `View`,
selects one of the six, or takes a node selector. A library caller reaches
`inspect` (FSpec FR-300, ADR-029 LC-1) and FSpec FR-304's query through one
library entry, `fsl_inspect::query_view`, which takes a typed subject and
returns the rendered view
([FR-1068](FR-1068-evaluate-a-view-request-through-fsl-inspect-query-view.md)).
`query_view` is the only public library entry for typed views: the library
has no public per-kind entry (a package, node, outcome, counterexample,
trace or state-graph function of its own), and the typed subject of
`query_view` is the typed request of this requirement.
The CLI verb `inspect` takes
`--handoff <directory>` and reports the handoff verification of
[FR-665](FR-665-write-and-verify-a-checked-package-handoff-through-the-command.md),
whose document carries no view. The driver's requirement for that verb
(filament-driver FR-029) refuses a view or node option.

The reasons are:

- FSL reads FSpec's lifecycle text as narrowed, for the CLI, by FSpec
  FR-301's request surface. FR-301 says "CLI verbs mirror the lifecycle API",
  and FR-301-AC-1 that every lifecycle command round-trips its typed API
  request and result. FSpec FR-300 gives the `inspect` operation a subject and
  a view selector as input and the view as output, and says each serialized
  outcome or view carries a `format` identity. Read alone, these passages
  could ask for a CLI view. FR-301's "Request surface", however, states one
  `inspect` form, `inspect --handoff <directory>`, which is a verification,
  and FR-301 Dependencies names FR-665 as implementing it against that text.
  On this reading the view selector, the view and its `format` identity belong
  to the library operation, and the CLI's `inspect` round-trip is that of the
  verification request and its outcome document.
- A handoff directory does not supply a package or node view's input. Those
  views take the in-process `CheckedPackage` and the source map of its
  `Emission`. A reader of a handoff directory holds Contract IR's
  `CheckedPackageV2` and neither of those
  ([FR-531](FR-531-evaluate-from-a-checked-package-read-from-its-bytes-alone.md)),
  so a strict read does not give these views their authority. Recompiling the
  listed sources would not give it either: handoff verification succeeds
  whether or not the package is the bytes those sources compile to (FR-665).
- A node selector has no command-line form. The node identity a user can read
  in the package file is a wire node id, which is not converted into a
  `NodeKey`, and a printed declaration name substitutes for neither selector
  (Inputs, Behavior).
- The other four views take the producing operation's typed value, which
  serialized JSON and rendered text do not establish (Inputs).
- No requirement defines the members of a serialized package or node view, so
  there is no document for a command to write.

The package itself is already readable: the handoff directory holds it as
`checked-package.json`, the FSpec FR-322 wire artifact. Adding a CLI view
requires a requirement that first defines its input, its selector and its
document.

### Trace counterexamples

The typed counterexample query also accepts a selected item of a schema-read
outcome document with a model or observed trace counterexample. A library
caller passes `QuerySubject::TraceCounterexample { outcome, item }` and
`RenderForm::Json` to `fsl_inspect::query_view`, with `item` the zero-based
item position in the outcome. It selects
prefix and loop entries in their stored order, charging each step once and
naming each omitted step by section and zero-based position.

The JSON data carries `trace`, `prefix` and `loop`. Observed positions retain
their `document`. Model steps retain their `transition` with ordered typed
arguments and their `post_state: {key}`. A model step also carries
`state_value`, the semantic map of the canonical model simulation state at
that key, preserving the typed values stored within it. When the key does not
encode that supported state form, `state_value` is null. Inspection does not reconstruct observations from
external documents or establish replay validity. The outcome and its state
loci have the same wire members before and after inspection.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-297-AC-1 | The package view of FR-027-AC-10's library request shows its `package_id`, the `test/geometry` dependency with its `package_id`, its exported declarations and its requirement records, each equal to the package's own. Model selections and the capability report equal the package's own; a package with no dependencies or requirements retains those empty collections. | Test |
| FR-297-AC-2 | The node view selected by `seven`'s occurrence key shows kind function, its result type and the source region of its declaration, and that region's bytes equal the declaration's text in the source; a selector naming no node refuses, naming the selector and the `package_id`. | Test |
| FR-297-AC-3 | The counterexample view of FR-281-AC-2's record shows each assignment under its parameter name and the function's `QualifiedName`; the outcome view of FR-290-AC-1's plugin record preserves its `proved` disposition and `trusted` label. The plugin record supplies no counterexample assignments and is not a counterexample-view input. | Test |
| FR-297-AC-4 | The trace view of FR-283-AC-2's lasso shows the four positions' states, the loop start at position 2 and the deciding position; the state-graph view of an FR-120 simulation run shows exactly the states and transitions the run retained. The outcome view of FR-286-AC-2's refusal shows its cause, catalog code and `Locus`. | Test |
| FR-297-AC-5 | For one checked node with two distinct occurrences, one holding two regions, `NodeKey` selection retains both occurrences and all regions; occurrence selection retains only that occurrence's regions in stored order. An absent role/ordinal refuses as unknown occurrence; a node outside the selected package refuses as unknown node. Neither returns a view. | Test |
| FR-297-AC-6 | An outcome with a region locus preserves it; one with an occurrence locus resolves exactly the associated map's regions while retaining the original locus; an unmapped occurrence refuses. An artifact locus preserves its artifact position with no source region; an absent locus remains absent. These inspections succeed without source bytes whenever correspondence is resolvable. | Test |
| FR-297-AC-7 | A finite trace preserves its positions, repeated states and absence of a loop start. A lasso retains its original position count and loop start. A retained partial graph preserves its exact states, transitions and partial status; retained empty and unretained graphs respectively produce an empty view and unavailable-retained-content refusal. | Test |
| FR-297-AC-8 | Views of refused, incomplete, unsupported and trusted terminal records preserve each record's disposition, terminal value, cause, code and optional locus as present, including the trust basis. No view promotes any of those records to a certified proof. | Test |
| FR-297-AC-9 | Each incompatible input/view combination is either unconstructible through the typed subject of `query_view`, the one public typed request API, or returns an incompatible-selection refusal naming the selector. Raw bytes, rendered text and unchecked syntax cannot construct a package/node inspection request; compiling controls use the checked input types. | Test |
| FR-297-AC-10 | Repeated equal requests with equal limits and an uncancelled handle yield equal views. A precancelled request returns cancelled with no view. For each view with at least two collection entries, setting `InspectLimits.max_view_entries` to one less than the total number selected returns `StageFailure::Limit` naming `max_view_entries`, the configured bound, the attempted count (bound plus one) and `inspect.max_view_entries`, and no view; a bound equal to the total number selected returns the complete view. A zero bound accepts an empty view. Successful inspection reports no work in the stages that produced its input. | Test (TC-1168) |
| FR-297-AC-11 | Query a reproduced multi-step planted brake counterexample. Its JSON view preserves section order, every transition, typed argument and state key, and each state value names the typed brake and overspeed Boolean fields of that step. A bound one below the step total names the omitted step. An observed trace retains each recorded document without inventing state fields. | Test |

## Dependencies

- ADR-029 IN-1: the views.
- ADR-011 FB-01: no reparsing.
- [FR-095](FR-095-occurrence-keyed-source-map-and-locus.md): the source map.
- [FR-275](FR-275-take-a-typed-request-limits-and-cancel-on-every-lifecycle-operation.md): the call shape.
- [FR-276](FR-276-cancel-a-lifecycle-operation.md) and [FR-277](FR-277-bound-every-lifecycle-operation-by-caller-limits.md): cancellation and bounded inspection work.
- [FR-255](FR-255-name-the-setting-that-raises-a-reached-limit.md): the setting name and default for the typed-view entry limit.
- [FR-286](FR-286-serialize-every-outcome-as-one-json-outcome-document.md): outcome fields retain their existing meaning.
- [FR-120](FR-120-simulate-a-checked-package-s-state-family.md): simulation runs.
- [FR-290](FR-290-settle-plugin-results-as-typed-terminal-records.md): the `trusted` label.
- FSpec FR-300: the `inspect` operation.

## References

- QSL-390 (ARCH-50), QSL-393 (V1-A06): inspection.
- QSL-600 (IN1): typed views; LC4 supplies typed outcomes and E11 supplies retained state graphs.
- FSpec FR-300 (STD-141): the FSpec half.

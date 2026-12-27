---
id: FR-267
title: "Write and read run results as native-run-result/2"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-010
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-031
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-266
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-100
    type: traces_to
  - target: ix://agent-ix/filament-specification/FR-014
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-351
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-331
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-352
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-286
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-109
    type: depends_on
  - target: ix://agent-ix/filament-contract-codegen/FR-004
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-330
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-364
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-031
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-501
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-502
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-285
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-641
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-645
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-663
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-868
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-095
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: depends_on
---
# FR-267: Write and read run results as native-run-result/2

## Description

The clause-run result document of the spine check route and the `run`
command's command-error envelope SHALL be `native-run-result/2` (FSpec
FR-352), as ADR-031 SW-10 and SW-11 and ADR-013 OQ-1 decide. The library
serializes `fsl_replay::spine::run_clause`'s `ClauseRunReport` (FR-109) as
the `/2` clause-run document; this requirement owns that producer. A
clause-run document carries the members FSpec FR-352 defines, including the
settlement basis label and the separating witness record of FR-266.

For CG consumption, this document reports the FSL clause run or command error. It does not
authenticate the generated source, source map or coverage producer used by a
CG campaign. CG owns that authentication through a separate producer/artifact
binding receipt, as specified under **CG source-identity boundary** below.

This lands in the change that lands FR-100's clause runner (FR-312's reader plus `run_clause`), which also
deletes native `run` and `native-run-result/1`; from that
change `WireFormat` names `native-run-result/2` and no `native-run-result/1`
(ADR-031 R-1).

## Inputs

- For writing: an FR-109 `ClauseRunReport` (with FR-266's `basis` and
  `witness`), or a command error from FR-100's refusal and internal-failure
  paths.
- For reading: a document's bytes.

## Outputs

- One `native-run-result/2` document, encoded through ADR-013 §2's RFC 8785
  encoder.
- For reading: a typed clause-run result or a typed command-error result, or
  a located wire refusal. Both result variants belong to the same FSL strict
  reader; CG consumes its typed output rather than parsing JSON itself.

## Behavior

- FR-100's typed Value-call result SHALL retain a completed Reference's
  shared identity triple and every enclosing StateModel refusal's typed
  attribution before serialization. This amendment leaves `/2` a clause
  report or command-error wire; it SHALL NOT encode a Reference completion
  as a Boolean claim's truth, add a Population binding to `/2`, or derive
  admission from successful result decoding. Function outcomes use
  FR-650's run value form and the existing FR-286 outcome route.
- In an FR-651 `items` run, each item refused before evaluation SHALL carry
  this command-error envelope as its `result`, and each clause-run item its
  `/2` clause-run document; the `native-run-items/1` document that lists
  them is FR-651's, and a refusal of the whole request remains one
  command-error envelope.
- The library serializer of an FR-109 `ClauseRunReport` SHALL write every
  clause-run result document with `format` `native-run-result/2`.
- From the change that lands FR-100's clause runner (FR-312's reader plus `run_clause`), the `run` command SHALL return every command-error envelope
  with that format; before it, FR-100's refusals use FR-026's
  `native-run-result/1` envelope. A
  function run's result document is FR-100's `spine-run-result/1`; the
  outcome document is FR-286's `filament-outcome/1`.
- A clause-run document SHALL carry the report's disposition and usage in
  the members FSpec FR-352 defines for them, `basis` on every
  document, and `witness` exactly when `basis` is
  `decisive-counterexample` or `decisive-witness`.
- A clause-run document over a `model` trace SHALL carry `limits`, FSpec
  FR-352's closed object of the effective evaluation limits keyed by setting
  name, `{"expansion.max_candidates": "N"}` with the default 1,000,000
  written when the request set none (FR-641); a document over any other
  trace SHALL carry no `limits`. The reader SHALL refuse the document
  otherwise, as FSpec FR-352 states.
- For FR-115's evaluated `Frame` violation, the writer SHALL encode
  `disposition.refusal.frame_witness` as the complete FR-115 `FrameWitness`
  under the closed form below. The enclosing `refusal` retains
  `frame_violation`/`unauthorized-change`, while `disposition.category` is
  `violation`, `truth` is `false`, `basis` is `closed-scope`, and neither
  `disposition.outcome` nor the top-level FR-351 `witness` is present. The
  reader SHALL restore that complete typed frame witness, refuse a missing
  or extra member in it, and refuse a `frame_witness` on any other
  disposition. Its nested `code` and `cause` SHALL equal those of the
  enclosing `refusal`.
- A clause-run document of an extracted Markdown clause body (FR-031) SHALL
  carry the report's extraction record as the top-level `extraction` member,
  with exactly the members and JSON types FSpec FR-352 lists: `original`
  (`authority`, `identity`, `path` and the source-bytes member FR-352 lists), `body` (`authority`,
  `identity`, `document` and the source-bytes member FR-352 lists), `binding` (`clause`, `package`),
  `outcome` (Quire's `availability`, `clauses` when Quire reports a clause
  population, `clause_text` and `diagnostics`, in Quire's encoding,
  unchanged, including an optional diagnostic `targetSpan` when Quire provides
  it), `map` (`region` as `{start, end}` byte offsets and a non-empty
  `segments` array of `{body_start, body_end, original_start, original_end}`
  in ascending `body_start` order) and, for a refusal whose locus names a
  body span, a non-empty `original_regions` array of `{start, end}` regions
  whose endpoints are `{byte, line, column}`, in original-document order. A
  clause-run document of a unit given as bytes carries no `extraction`. The
  reader SHALL restore the record without loss and refuse, naming
  `extraction` and the member, an unknown, missing, duplicate or `null`
  member at any level, a value of another JSON type, and an empty
  `segments` or `original_regions` array.
- A command-error envelope SHALL be one closed JSON object with exactly
  these members:
  - `format`: `native-run-result/2`;
  - `stage`: the stage that refused or failed (for example `request`,
    `intake`, `profile`, `call` or a spine stage);
  - `code`: the catalog code;
  - `cause`: the catalog cause, present exactly when the code's refusal has
    one;
  - `message`: a human-readable message naming the input;
  - `details`: an object holding the code's structured context, as FR-100's
    refusal table or the refusal's owning requirement states; a refusal with
    no stated context and no context of its own writes `{}`. The one `null`
    is a refusal of code `unsupported_projection`, cause `unbounded-extent`,
    at stage `check`, that has no imported-source context to name;
  - `basis`: `unavailable`.
  It SHALL carry no `witness`.
- When reading `native-run-result/2`, the FSL strict reader SHALL return
  the typed clause-run or command-error variant according to the document's
  closed member shape. The command-error variant uses exactly the envelope
  defined above, including FR-100's code-specific `cause` and `details`
  rules, `basis: unavailable` and no `witness`. A mixed, unknown or invalid
  shape refuses with a located wire diagnostic. Shape selection applies
  only after the exact `format` check; it does not infer the wire version.
- The writer SHALL write each component of the record in FSpec's spelling
  for it: the deciding quantifier, the deciding comparison, the two
  operands and the decision path of a comparison record (FR-265), each
  operand in the kernel value wire form, the deciding element in the kernel value
  wire form, the index, the value path, and the trace position where
  present.
- The writer SHALL write an absent component as an absent member, never as
  a default value.
- The reader SHALL refuse a document, naming the failing member:
  - whose `witness` is missing a required component, carries a member the
    record does not define, or gives an absent component a default value
    (FSpec FR-351-AC-5);
  - whose `witness` carries only some of `deciding_comparison`, `operands`
    and `decision_path`, carries both `quantifier` and `deciding_comparison`,
    or holds `operands` other than two values (FSpec FR-351-AC-10);
  - whose `basis` is absent or not an FSpec FR-243 label;
  - that carries `witness` with a basis that is not decisive, or a decisive
    basis with no `witness` (FSpec FR-352-AC-3);
  - whose `format` is `native-run-result/1` or any other identifier this
    reader does not support, under FSpec FR-014's unsupported-version rule
    (FSpec FR-352-AC-2). The version comes from `format` alone, never from
    the document's other content.
- Writing a report and reading the document back SHALL give a `basis` and
  `witness` equal to the report's, under FSpec FR-351 componentwise
  identity.

- The writer SHALL write every report of FR-330's `Temporal` selection,
  and the reader SHALL read it, under **Temporal disposition wire** below;
  no temporal disposition is refused by the writer.

### Frame witness wire

`frame_witness` is a closed object with exactly `code`, `cause`,
`invocation`, `pre`, `post`, `population` and `change`. `code` is
`frame_violation`; `cause` is `unauthorized-change`; `population` is the
changed population's declaration identity. Each of `invocation`, `pre`
and `post` is an FR-106 `DocumentRef`, encoded as a closed object with
the four FR-001 labels `authority`, `identity`, `revision_namespace` and
`revision`. A declaration key in `change`
is a closed `{package, node}` object. For a `link` change the top-level
`population` is the population of `source`. The reader reconstructs the FR-115
value from these members; no document bytes, path or caller-supplied
permission is inferred from the witness.

`change` is exactly one closed tagged object:

| `kind` | Required members beside `kind` | Frame permission |
| --- | --- | --- |
| `field_write` | `object` (key), `field` (declared name), `modifies` (ordered array of declaration keys) | FR-115's checked `modifies` |
| `created` | `object` (key), `type_name` (most-specific declaration key), `creates` (ordered array of declaration keys) | FR-115's checked `creates` |
| `deleted` | `object` (key), `type_name` (most-specific declaration key), `deletes` (ordered array of declaration keys) | FR-115's checked `deletes` |
| `retyped` | `object` (key), `pre_type` and `post_type` (most-specific declaration keys) | No frame permission authorizes retype |
| `link` | `relationship` (declaration key), `difference` (`added` or `removed`), `source` and `target` (each a closed object with exactly `population`, the population's declaration identity, and `key`, the object key), `modifies` (ordered array of declaration keys) | FR-115's checked `modifies` |

The reader SHALL reject an unknown `kind` or `difference`, an absent required member, an
extra member, `null` in place of a member, or a declaration key that is
not the declared `{package, node}` form.

### Refusal locus wire

`disposition.refusal.locus`, when the refusal record assigns a locus, is
exactly one closed object tagged by `kind`, and `kind` is one of the six
rows below. The set is closed because it is the whole set of positions a
refusal can name: a source unit (FR-095, FR-096), an identified artifact
(FR-095), a JSON input document (FR-663) or another input the caller named
by path (FR-095 `Locus::Input`). The writer SHALL write each
refusal's locus under the row of its typed locus, and the strict reader
SHALL restore the same typed locus. The same tagged forms are the `locus`
of every `filament-outcome/1` diagnostic (FR-286, FR-663), so a locus reads
the same way in either document.

| `kind` | Members beside `kind` | What it names |
| --- | --- | --- |
| `region` | `source`, a closed `{authority, identity}` object; `start` and `end`, unsigned byte offsets | the half-open byte region of a source unit (FR-095 `Locus::Region`) |
| `located` | `file`, the authored source path; `span`, a closed `{start, end}` object; `sourceIdentity` present exactly for the imported-source form below | a rendered native source region (FR-096), or an imported declaration's authored source coordinates without byte offsets |
| `occurrence` | `occurrence`, the display form of a kernel occurrence key | the regions the occurrence resolves to through the package source map (FR-095 `Locus::Occurrence`) |
| `artifact` | `identity`, a closed `{authority, identity}` object holding the artifact's FR-001 labels (FR-095's artifact identity; no digest of the artifact is written); `pointer`, an RFC 6901 pointer into it | a position in an identified artifact, which names no source region (FR-095 `Locus::Artifact`) |
| `document` | `document`, a closed `{authority, identity}` object or `null`; `path`, a string or `null`; `pointer`, an RFC 6901 pointer; `object`, a closed `{population, key}` object or `null`; `member`, a string or `null` | the failing member of a JSON input document, or for some missing members the object holding it (FR-663) |
| `input` | `operand`, the operand string exactly as the caller wrote it; `member`, the path of the member file relative to a directory operand with `/` separators, or `null`; `pointer`, an RFC 6901 pointer into the member file (or the file operand), or `null` | a position in a caller-named input that is not an FR-001 artifact, which names no source region (FR-095 `Locus::Input`) |

A `document` locus SHALL always carry all five members. `document` is
`null` only when the document carries no FR-001 labels or they could not be read, `path` is
`null` only when the caller gave the document without a path, `object` is
`null` when the failing member belongs to no snapshot object, and `member`
is `null` when the refusal names no member. Its `pointer` is the pointer
into the document the refusal names, never a pointer into another document.

The `located` row has exactly two closed forms. An ordinary native span has
exactly `kind`, `file` and `span`; both endpoints have exactly `byte`, `line`
and `column`, unchanged from the native span. An imported-source location has
exactly `kind`, `file`, `sourceIdentity` and `span`; both endpoints have exactly
`line` and `column`, with no `byte` member. Its `sourceIdentity` is the exact
URI string retained from the declaration's FCD `origin.source.sourceIdentity`
([FR-056](FR-056-admit-domain-package-model-declarations.md)),
and `file` is the retained `origin.source.path`. `start` retains its
`startLine` and `startColumn`. When both `endLine` and `endColumn` are
present, `end` retains those authored coordinates. If either is absent,
`end` repeats `start`, selecting the known start point without manufacturing
an incomplete end coordinate; any partial end members remain unchanged in
the retained original FCD origin. This projects no byte range. Lines and
columns are positive JSON integers in both forms. An imported location's identity is
its exact `sourceIdentity`, not its path or the compiling program's labels.

When projecting an imported declaration origin that supplies these coordinates
but no byte offsets, the writer SHALL use the imported-source form,
including when the imported declaration's native producer is known and its
native source-label pair has been retained separately. The writer SHALL preserve the URI without
normalizing it, deriving native labels from its scheme, or replacing it with
the program's source identity. Native source labels come only from actual
retained native provenance; a URI spelling, including `ix://`, does not
establish that provenance. This form carries no native `{authority, identity}`
pair. Any accompanying command-error source context for the imported origin
SHALL omit a native source-label pair, whether known or unavailable; it SHALL
NOT attach the program's or imported producer's pair to the imported path
and coordinates. Ordinary native byte spans retain their native provenance under
the unchanged native form. An unavailable byte offset
SHALL be absent, never zero or `null` as a substitute.

The strict readers of both result documents SHALL restore either `located`
form without losing its identity or the absence of bytes. They SHALL refuse
an imported location without `sourceIdentity`, a byte-bearing native span with
`sourceIdentity`, a span with `byte` on only one endpoint, a `null` member,
or any member outside the selected closed form. Complete authored end
coordinates may differ from the start; that is not a shape refusal.
These are existing located wire refusals,
not new diagnostic codes or causes. A missing origin remains unavailable
under FR-663; it does not acquire a point at byte zero.

For a spine compile refusal, including compilation reached through native
`run`, whose location is projected from an imported origin, the command-error
envelope's required `details` object SHALL contain exactly `path`, `span`
and `sourceIdentity`. `path` is the same authored path as the diagnostic
locus's `file`; `span` and `sourceIdentity` are the same imported values as
in that locus. These members are flat in `details`, with no `locus` wrapper
and no `source` pair. The envelope retains its original stage, code, cause,
message and `basis: unavailable`. Its reader SHALL preserve all three details
members and refuse their omission or an added native source pair under the
same closed imported-origin shape. The producer's values are checked against
the retained parameter origin; structural readback alone does not authenticate
that origin.

An `input` locus SHALL always carry all three members. `member` is `null`
exactly when the position is the operand itself, and `pointer` is `null`
exactly when the position is the whole member file or operand (FR-095).
The `inspect --handoff` refusals FR-665 lists SHALL carry an `input` locus.

These refusals of a JSON input document SHALL carry a `document` locus:

- every snapshot and invocation admission refusal FR-663 locates (FR-106
  checks 1 to 11, every cause of each check, not only `missing-member` and
  `unknown-member`), with the members FR-663 states;
- every refusal of a snapshot's or invocation's `model` header (FR-868),
  with the document's labels and path, `pointer` the header member
  (`/model/version`, `/model/digest`, the pointer to another unknown
  header member, or `/model` for a missing one), `object` `null`, and
  `member` that member's name. FR-868 reports the header member as the
  refusal's `field` `model.<member>`; the locus carries the same member as
  `member` `<member>`, and the refusal keeps its `field`;
- every refusal of a member of a request document (FR-663), including a
  replay request member that names no member of the package it replays,
  with `document` `null` when the request carries no FR-001 labels, `path`
  the request's path, `pointer` the failing request member, `object` `null`
  and `member` its name.

Such a refusal SHALL NOT be written as an `artifact` locus or with no
locus: an input document is named by its FR-001 labels and path, not by an
artifact identity, and the `object` and `member` it names would be lost.

A refusal with no position in any document, such as an unreadable request
or input document file, keeps FR-663's `null` locus; a refusal of a
caller-named input that is not a JSON input document, such as a missing
member file of a handoff directory, carries an `input` locus.

The reader SHALL refuse a `locus`, naming `disposition.refusal.locus` and
the failing member, whose `kind` is absent, not a string or outside the six
rows; that lacks a member its row lists; that carries a member its row does
not list; that holds `null` in a member its row does not make nullable; that
holds a value of another JSON type; or whose `pointer` is not an RFC 6901
pointer. No row is chosen by member shape alone, and no unknown kind is
read as another kind.

A locus is report content. It enters no checked-package identity (FSpec
FR-322) and no `package_id`: two runs of the same package whose refusals
differ only in locus write the same `package_id`.

### Run identity wire

A clause-run document binds its outcome to the compiled package and to the
claim the run drove, in two top-level members:

- `package_id` is the compiled package's identity as the structural
  `{"name", "lock"}` object: the checked package's `name` and complete lock,
  in the checked-package/v2 reader's own `ContractSourceV1` type. It is not a
  digest. A producer SHALL write it on every report of a run that compiled
  its unit, and SHALL omit it when compile did not complete.
- `claim` is the FSpec FR-331 `{node, occurrence}` locus of the state clause
  or temporal clause the run's selection names: `node` is the clause's node
  identity, in the spelling a request item's `claim` takes (each operand node
  written in full, not as the package's FSpec FR-322 index segment), and
  `occurrence` is `{"role": "claim", "ordinal": n}`. A producer SHALL write it when the
  run compiled its unit and a `Clause`, `ClauseWithPath`, `Temporal`,
  `SampledTemporal` or trace-subject selection names a clause the package
  declares. It SHALL omit it for a `Function`, `CanonicalFunction` or `Frame`
  selection and for a name the package does not declare.

A command run over a selected checked package (FR-1039) writes both members
from the admitted package and its clause-name row, equal to the source
route's. A library run over an admitted package (`run_package_sampled`
and `run_package_snapshots`) writes
`package_id` from that package, and writes `claim` when the clause the caller
supplies is the one its clause-name row for the selected name names; for a
supplied clause of another node it writes no `claim`. A library run over a
`CheckedPackage` the caller holds, which has no emitted identity, writes
neither. A value-invariant item document of a request that
compiled writes `package_id` and no `claim`; an item document of a population
the request does not hold writes neither.

The strict reader SHALL restore both members as typed values. It SHALL refuse,
naming `package_id` or `claim`: `null`; a missing or unknown member at any
depth; a malformed node identity; an `occurrence.role` other than `claim`; a
`claim` in a document with no `package_id`; and either member beside a
`compile` disposition stage. A document with neither member reads back with
both absent: a consumer that binds a result to a claim SHALL require both.

Neither member authenticates the run (see "CG source-identity boundary").

### Temporal disposition wire

A stage `evaluate` disposition of a `Temporal` selection (FR-330) whose
result is an FR-327 outcome, a refused `holds` condition or a trace
refusal carries `temporal`, a closed object whose `kind` is exactly one of
the rows below, and no top-level FR-351 `witness`. An internal failure of a
`Temporal` selection (`EvaluateFault`, a `TemporalRefusal::Fault`, and a
refused condition holding `Refusal::CheckedInvariant`) is written with
`internal_fault` as for every other selection, with no `temporal`. A stage
`compile`, `select` or `admit` disposition of a `Temporal` selection is
written as for every other selection, with no `temporal`.

Every row's `outcome`, when present, is FR-100's `outcome` vocabulary, as
FSpec FR-352 requires of an evaluate result; no row writes a `refusal`
member at stage `evaluate`. The `basis` of each row is FR-266's Temporal
row.

The table has seventeen kinds, each registered in FSpec FR-352 with the same
members, categories, bases and outcomes, the categories `pending` and
`indeterminate` included, so a document this writer produces reads under an
FSpec FR-352 strict reader. The `inactive` row represents FSpec
FR-093-AC-5/6's closed, complete scope with no activation.

| `kind` | Evaluator result (FR-330) | Members beside `kind` | `category`, `truth`, `basis` | `outcome` |
| --- | --- | --- | --- | --- |
| `inactive` | A closed, complete scope (a lasso or a closed finite trace) of a guarded clause whose every delivery has a false guard (FSpec FR-093-AC-5/6) | none | `success`, absent, `closed-scope` | absent |
| `holds` | `Completed(true)` | none | `success`, `true`, `closed-scope` | absent |
| `violated` | `Completed(false)` | `position`, `counterexample` | `violation`, `false`, `closed-scope` | absent |
| `undefined` | `Undefined` with a kernel or family cause | `position`, `counterexample` | `violation`, `false`, `closed-scope` | `{"kind": "undefined", "reason": R}`, `R` the undefined value's FR-100 reason |
| `insufficient-data` | `InsufficientData` (FR-327) | `position`, `count`, `min_count` | `undefined`, absent, `unavailable` | `{"kind": "undefined", "reason": "insufficient-data"}` |
| `pending` | `Pending`, including FR-501's guarded scope with no activation that is open or not complete (FR-044 `unknown`) | none | `pending`, absent, `unsettled` | absent |
| `pending-window` | FR-501's `Pending` of a finite-window activation | `position`, `deadline` | `pending`, absent, `unsettled` | absent |
| `pending-next-event` | FR-504's `Pending` whose deadline is the next event | `position` | `pending`, absent, `unsettled` | absent |
| `indeterminate` | FR-501's `Indeterminate` | `position`, `reason` | `indeterminate`, absent, `unavailable` | absent |
| `missing-fairness-premise` | `MissingFairnessPremise` | `constraint` | `unsupported`, absent, `unavailable` | `{"kind": "refused", "code": "unsupported_projection", "cause": "missing-fairness-premise"}` |
| `incomplete` | `Incomplete` bounded execution | none | `incomplete`, absent, `unavailable` | `{"kind": "stopped", "stop": Stop}`, FR-286's common stop record |
| `activation-incomplete` | FR-501's `ActivationIncomplete` (an `on each` guard it could not establish) | `position`, `guard` | `incomplete`, absent, `unavailable` | absent |
| `window-limit-reached` | `WindowLimitReached` | `limit`, `value`, `setting` | `incomplete`, absent, `unavailable` | `{"kind": "incomplete", "limit": "max_window_values"}` |
| `progress-limit-reached` | FR-502's covered-position limit | `limit`, `value`, `setting` | `incomplete`, absent, `unavailable` | absent |
| `progress-contradicted` | FR-502's progress contradiction | `dimension`, `clock`, `retained`, `asserted` | `refusal`, absent, `unavailable` | FR-100's `refused` form with the record's `code` (`invalid_runtime_input`), `cause` (`invalid-value`) and `fields` |
| `condition-refused` | a `holds` condition refused (FR-327 "Refused condition"), other than `CheckedInvariant` | `position` | the record code's category, absent, `unavailable` | FR-100's `refused` form with the record's `code`, `cause`, `fields` and `locus` |
| `trace-refused` | a `TemporalRefusal` other than `Fault` and other than an FR-645 trace refusal (an empty finite trace or an empty lasso loop is written as FR-645's refusal record, with no `temporal` row) | `variant`, and the variant's members below | the refusal code's category, absent, `unavailable` | `{"kind": "refused", "code": ..., "cause": ...}`, the refusal's catalog code |

- A bounded-execution stop in a temporal or non-temporal clause run carries
  FR-286's common `Stop` record, naming its cause, setting, bound and needed
  amount. A `max_candidates` expansion stop uses the same record. Typed
  admission incompleteness remains represented by its typed reason and does
  not carry a `Stop` record.
- `activation-incomplete` and `progress-limit-reached` write no `outcome`:
  neither is a bounded-execution stop. An unresolved guard spent no budget, and the
  covered-position capacity is the progress ledger's (FR-502), named by the
  row's own `limit` (`node count`) and `setting`
  (`progress.covered_positions`), which the reader requires exactly.
- `position` is the zero-based trace position as an unsigned integer;
  `count`, `min_count` and `deadline` are unsigned integers; the `value` of
  a stage-local limit row (`window-limit-reached`, `progress-limit-reached`)
  is its configured bound as a decimal string with no leading zero;
  `limit` and `setting` are the limit's and its setting's names.
- `category` of the `pending`, `pending-window` and `pending-next-event`
  rows is `pending`, and of the `indeterminate` row `indeterminate`: the
  label of FR-285's interim mapping that `TemporalVerdict::label_and_exit`
  returns (exit 0 and 11). The writer SHALL write that label; the reader
  SHALL accept `pending` and `indeterminate` only in those rows, so a
  machine-output reader keeps an `Indeterminate` run's label and reason
  (FR-285-AC-7).
- `reason` is FR-501's indeterminate reason, a closed object whose `kind`
  is one of: `missing-valuation` with `position`, `atom` (the atom name under
  FR-283's caller-text/canonical rendering rule) and, for an instance-bound atom of an evidence call (FR-524),
  `instance` and `also_held_by` (an array of instance names) together;
  `conflicting-valuation` with `position` and `atom`; `incomplete-input`,
  `missing-history` and `straddles-bound` with no other member.
- `guard` is the checked location of the unresolved guard, in the form of
  FR-100's outcome `location` (`origin` and `path`).
- `dimension` is `watermark`, `completeness` or `closure`; `clock` is the
  binding's clock name; `retained` and `asserted` are each a closed object
  whose `kind` is one of `watermark` (with `watermark`), `complete` (with
  `through`), `incomplete` (no other member), `decision-scope` and
  `surrounding-execution` (each with `closure`, `closed` or `open`), and
  `position` (with `identity` and `stamp`). The outcome `fields` SHALL equal
  the record FR-502 derives from those members.
- `constraint` is FSpec FR-364's fairness member form `{kind, operation,
  granularity}`.
- `counterexample` is the report's `TemporalCounterexample` (FR-330
  Outputs). For snapshot and record-sample traces it is written as
  FSpec FR-364's observed arm (`trace: "observed"`,
  `initial_state: null`, `over_binding: null`), as FR-331 reads it. The
  writer writes it as the report holds it and derives none of its members.
  Its `trace_position` is FSpec's backend-provider `Count` form, an unsigned
  JSON integer from 0 to 9007199254740991 (2^53 - 1, the largest integer
  RFC 8785 serializes exactly), equal to `position`; it is never a decimal
  string. Each step of `prefix` and `loop` is `{"document": D}`, `D` the
  snapshot's FR-106 `DocumentRef` in the closed `{authority, identity}`
  form of the frame witness. `kind` is `"formula"` for `violated`, and for
  `undefined` FSpec FR-364's undefined-evaluation envelope
  `{"type": "undefined-evaluation", "where": {"position", "document",
  "locus"}, "cause"}`, whose `cause` is the undefined value's FR-100 reason
  and whose `locus` is a closed object with exactly one member naming the
  first expression read as undefined: `{"formula_node": N}`, `N` the
  checked clause's formula node index of a `holds` atom;
  `{"guard": "on-each"}` for the `when` condition of the clause's `on each`
  activation; or `{"capture": C}`, `C` the name of a capture whose
  initializer is undefined (FR-337). FR-331 replays an atom locus only
  (FR-331-AC-9): a guard or capture counterexample settles `inconclusive`
  there. An observed run whose `Undefined` verdict has no recorded first
  undefined reading at its position, or any `Completed(false)` violation
  whose counterexample is absent, is reported as an internal failure rather
  than written without one. A model run's `Undefined` carries its model-arm
  counterexample (FR-330-AC-21), under the same rule.
  `interval` for `violated` is the `{"lower", "upper"}` decimal strings
  (`upper` `"*"` when open) of the first operator, in operator order, that
  carries a step interval; a time-bounded operator's interval is in clock
  ticks, not trace positions, so it is skipped, and a clause with no step
  interval writes `null`. `interval` is `null` for `undefined`.
- For a `TraceInput::Model` result, `counterexample` SHALL use FSpec
  FR-364's model arm and the existing native `interval` member. The pinned
  backend-provider schema's `TemporalCounterexample`, `ModelStep`, `State`
  and `TransitionIdentity` definitions specify the model members, with
  references as the model reference encoding below writes them: non-null
  `initial_state` in `Count` form; non-null `over_binding` holding the actual
  typed reference for this authored clause; and closed steps
  `{transition, post_state}`, with `post_state` the closed `{key}` containing
  unpadded base64url canonical state-key octets. An ordinary transition has
  exactly `type: "transition"`, `operation`, `receiver` and `arguments` in
  their existing typed forms; a terminal stutter has exactly
  `{"type":"terminal-stutter"}`. FR-330 supplies these members from the
  verified taken behaviour, including the actual key of an initially
  terminal state; the writer SHALL NOT derive them from invented observations
  or unvalidated request keys. `trace_position` retains the report's
  `position`, never a model serializer's default. A carried undefined model
  envelope names `state_key` in place of `document` or `sample` and retains
  the actual truncated prefix, locus and cause. A `violated` row and an
  `undefined` row SHALL always carry `counterexample`, and the strict reader
  SHALL refuse either row without it, naming the member. This authored-clause binding rule
  does not change the null binding of FSpec's generic deadlock arm, which is
  not a temporal clause-run result.
- **Temporal model reference encoding.** At model `over_binding`,
  transition `receiver`, and references in transition `arguments`
  (including recursively nested typed values), the writer and strict reader
  SHALL use FSpec FR-181's closed object
  `{"type":"reference","universe":U,"object_type":E,"identity":H}`.
  `U` is the structural checked-package `NodeId` `{package, path, ordinal}`
  of the universe root. `E` is the effective declaration identity: its
  required `original` is the declaration key `{package, node}` and its
  required `owner_effective_type` is null or another such effective
  identity, under the existing effective-identity grammar. `H` is the
  lowercase hexadecimal of the UTF-8 bytes of the object identity. For
  example, a produced `Counter` binding with object identity `a` in the
  admitted `test/counters` fixture
  (`fsl-eval/tests/it/model_simulation.rs`) has
  `"object_type":{"owner_effective_type":null,"original":{"package":"test/counters","node":"ix://test/counters/Counter"}}`
  and `"identity":"61"`; `universe` remains the actual produced node id. An
  `identity` that is empty, of odd length, not lowercase hexadecimal or not
  the bytes of UTF-8 text refuses. The one source-transition writer and
  strict reader (FR-120-AC-40), which temporal, task and certificate wires
  share, use this spelling, and a read transition holds the object identity
  text. FR-650's native call/run value
  `{reference:{universe,type,object_identity}}` is a different grammar and
  does not authorize this temporal encoding.
- The native reader SHALL discriminate counterexample arms by `trace` and
  restore the equal typed payload. It SHALL refuse, naming the offending
  member, a model arm with null or non-`Count` `initial_state`, null or
  malformed typed-reference `over_binding`, a `document` or `sample` step,
  a malformed transition or state key, or an undefined envelope carrying
  `document` or `sample`; an observed arm with a model step, non-null
  `initial_state` or `over_binding`, or an envelope carrying `state_key`;
  and any mixed step or extra member. Existing observed-step validation
  remains unchanged. Structural reading checks the closed typed shape;
  request-bound initial-state membership, binding/type compatibility,
  enabledness, successor selection, fairness and loop closure are checked
  by FR-128 replay against the same admitted subject and package.
- `variant` names the `TemporalRefusal` variant, and the members beside it
  carry its payload, so the document reads back to an equal refusal. The
  empty finite trace and the empty lasso loop have no variant here: FR-645
  reports them as its trace refusal record (`reason` `empty-finite-trace` or
  `empty-lasso-loop`) with no `temporal` row, and a `trace-refused` row
  naming either is refused by the reader, naming `variant`:

  | `variant` | Members | `TemporalRefusal` |
  | --- | --- | --- |
  | `tuple-arity` | `expected`, `found` (unsigned) | `TupleArity` |
  | `align-skip-not-lockstep` | none | `AlignSkipNotLockstep` |
  | `not-projection-aligned` | none | `NotProjectionAligned` |
  | `trace-too-long` | none | `TraceTooLong` |
  | `lasso-under-bounded-profile` | `profile` (profile identity) | `LassoUnderBoundedProfile` |
  | `profile-not-evaluated` | `profile` (profile identity) | `ProfileNotEvaluated` |
  | `position-not-decimal`, `position-leading-zero`, `position-overflow` | none | `Position(NotDecimal \| LeadingZero \| Overflow)` |
  | `position-outside-trace` | `position` | `Position(OutsideTrace)` |
  | `window-outside-trace` | `position` | `Window(OutsideTrace)` |
  | `window-kind-mismatch`, `timestamps-decrease` | none | `Window(WindowKindMismatch \| TimestampsDecrease)` |
  | `same-stamp-order-unavailable` | `position` | `SameStampOrderUnavailable` |

- The reader SHALL refuse, naming the member: a `temporal` at a stage other
  than `evaluate`; a `temporal` on the disposition of a selection that is
  not `Temporal`; a `temporal` together with a top-level `witness`, a
  `frame_witness`, an `internal_fault` or a `refusal`; an unknown `kind` or `variant`; a
  member the row does not list, or one it lists absent or `null` except
  the expressly permitted model `Undefined` counterexample omission; a
  `category`, `truth`, `basis` or `outcome` other than the row's; and a
  `counterexample` that FSpec FR-364's replayer refuses before replay, whose
  `trace_position` is not a `Count` (a JSON integer from 0 to
  9007199254740991: a string, a negative integer, a number with a fraction
  and an integer above that bound are refused), or whose
  `trace_position` differs from `position`.
- The undefined reason `insufficient-data` SHALL be read only in the
  `insufficient-data` row, and the incomplete limit `max_window_values` only
  in the `window-limit-reached` row. The reader SHALL refuse, naming the
  member, either of them in an `undefined` or `incomplete` row and in the
  `outcome` of a selection that is not `Temporal`.
- Writing a temporal report and reading it back SHALL restore an equal
  typed value: the `TemporalVerdict` of a verdict row, the
  `TemporalRefusal` of a `trace-refused` row and the FR-502 contradiction
  of a `progress-contradicted` row. Three rows restore less. Because FR-100's outcome carries less,
  `incomplete` restores no verdict (the outcome holds the common stop record,
  not kernel accounting counters), and an `undefined` with a family cause restores its reason
  with an empty `fields`. A temporal violation's `decisive` (FR-330 Outputs) is a
  report member outside the written closed `temporal` member, so the third row
  restores it as absent. The reader SHALL
  refuse an `undefined` row whose reason is no kernel or family undefined
  reason, naming `disposition.outcome.reason`.

### Progress ledger and trace refusal fields

A clause-run result over a `progressed` or `timestamped` trace SHALL carry a
top-level `ledger` member holding the ledger the report returns, in FR-641's
`filament.progress-ledger/1` form (FSpec FR-352 "Progress ledger"): the updated
ledger on acceptance, the supplied ledger unchanged on a refusal or a limit stop,
and no member when the request supplied none and the run was refused. Every other
result omits it. The strict reader SHALL restore it without loss and SHALL refuse
a `ledger` on any other result, naming `ledger`.

A trace refusal (FR-645) SHALL write its `fields` (`reason`, `profile`,
`expected`, `supplied`, `position`, `request_pointer`, each where assigned) and
its `message` in the refusal record, and the reader SHALL restore them.

### Wire member cross-check

This table checks the full clause-run and command-error member inventory
against its owning contract. A conditional member is omitted when its
condition is false; the reader refuses `null` or a default in its place.

The untagged `Outcome locus` class retains `file` and `span`. For an imported
origin it also requires `sourceIdentity`, using exactly the imported URI
and line/column endpoint rules of **Refusal locus wire**; an ordinary native
byte span omits that member. The class adds no `kind` discriminator. Thus
the cross-check cannot describe an imported byte-less location while dropping
its URI; the tagged diagnostic locus and this outcome class preserve the
same imported identity information in their respective existing carriers.

| Class | Member | Owner FR | Encoding | Decoding |
| --- | --- | --- | --- | --- |
| Clause run | `format` | FSpec FR-352 | Exact `native-run-result/2` | Check before variant selection |
| Clause run | `package_id` | FR-109, FR-267 | `{name, lock}` of the compiled package when compile completed | Restore typed identity or absence |
| Clause run | `claim` | FSpec FR-331, FR-267 | `{node, occurrence}` of the driven state or temporal clause | Restore occurrence key or absence |
| Clause run | `disposition` | FR-109 | Closed report disposition below | Restore typed disposition |
| Clause run | `usage` | FR-109, FSpec FR-352 | Closed accounting object below | Restore all counters |
| Clause run | `basis` | FSpec FR-352, FR-266 | FR-243 label on every report | Validate label and verdict relation |
| Clause run | `witness` | FSpec FR-352, FR-266 | FR-351 record only for decisive basis | Restore record or absence |
| Disposition | `stage` | FR-109 | Compile, select, admit or evaluate label | Restore stage |
| Disposition | `category` | FR-109 | Report category label | Restore category |
| Disposition | `truth` | FR-109 | Boolean when the report assigns it | Restore Boolean or absence |
| Disposition | `refusal` | FR-109 | FR-096 record or FR-115 frame finding below, when assigned | Restore complete record |
| Disposition | `outcome` | FR-100, FR-109 | FR-100 outcome when evaluation assigns one | Restore complete outcome |
| Disposition | `internal_fault` | FR-100, FR-109 | Fault object only for internal failure | Restore stable fault identifiers |
| Refusal | `code` | FR-096, FR-115 | Catalog code | Validate catalog code |
| Refusal | `cause` | FR-096, FR-115 | Catalog cause when assigned | Restore cause or absence |
| Refusal | `fields` | FR-096, FR-115 | Catalog field-name to rendered-string map when assigned | Restore all fields or absence |
| Refusal | `locus` | FR-096, FR-109, FR-663 | One tagged form of **Refusal locus wire** when assigned | Restore the typed locus or absence; refuse a kind outside the six |
| Refusal | `frame_witness` | FR-115, FR-267 | Complete frame witness only for evaluated Frame violation | Restore typed witness; reject other placements |
| Outcome | `kind` | FR-100 | Exact completed, refused, undefined or incomplete tag | Select FR-100 variant |
| Outcome | `value` | FR-100 | Completed value's tagged form | Restore exact value |
| Outcome | `code` | FR-100 | Refused catalog code | Restore code |
| Outcome | `cause` | FR-100 | Refused catalog cause | Restore cause |
| Outcome | `fields` | FR-100 | Refused catalog fields when assigned | Restore all fields or absence |
| Outcome | `locus` | FR-100 | Refused source region when assigned | Restore locus or absence |
| Outcome | `location` | FR-100 | Refused semantic location when assigned | Restore location or absence |
| Outcome | `reason` | FR-100 | Undefined reason when assigned | Restore reason |
| Outcome | `stop` | FR-286 | Common bounded-execution stop record | Restore the cause, setting, bound, needed amount and applicable location/position |
| Completed value | `kind` | FR-100 | Boolean or integer tag | Select value kind |
| Completed value | `value` | FR-100 | Boolean for Boolean kind | Restore Boolean |
| Completed value | `decimal` | FR-100 | Exact decimal string for integer kind | Restore integer |
| Outcome locus | `file` | FR-100 | Authored source path | Restore source |
| Outcome locus | `span` | FR-100; Refusal locus wire above | Native endpoints retain byte, line and column; imported endpoints retain line and column without bytes | Restore exact span, including unavailable bytes |
| Outcome locus | `sourceIdentity` | Refusal locus wire above | Required exactly for an imported origin; exact FCD source URI, absent on a native byte span | Restore exact URI or absence under the conditional located form |
| Imported command-error details | `path` | Refusal locus wire above | Retained imported authored path, equal to diagnostic locus `file` | Restore the path; never substitute the program path |
| Imported command-error details | `span` | Refusal locus wire above | Imported line/column endpoints without byte members | Restore the same imported location |
| Imported command-error details | `sourceIdentity` | Refusal locus wire above | Exact FCD source URI; the class contains no native `source` pair | Restore exact URI |
| Outcome location | `origin` | FR-100 | Semantic origin variant | Restore origin |
| Outcome location | `path` | FR-100 | Child-index array | Restore path |
| Internal fault | `stage` | FR-100 | Stable fault stage | Restore stage |
| Internal fault | `invariant` | FR-100 | Stable invariant identifier | Restore invariant |
| Usage | `admission` | FR-109, FSpec FR-352 | Closed admission counters | Restore counters |
| Usage | `evaluation_admissions` | FR-109, FSpec FR-352 | Unsigned count | Restore count |
| Admission | `document_bytes` | FSpec FR-352 | Unsigned count | Restore count |
| Admission | `objects` | FSpec FR-352 | Unsigned count | Restore count |
| Admission | `values` | FSpec FR-352 | Unsigned count | Restore count |
| Frame witness | `code` | FR-115 | `frame_violation` | Match enclosing refusal |
| Frame witness | `cause` | FR-115 | `unauthorized-change` | Match enclosing refusal |
| Frame witness | `invocation` | FR-115 | FR-106 document reference | Restore invocation selection |
| Frame witness | `pre` | FR-115 | FR-106 document reference | Restore pre selection |
| Frame witness | `post` | FR-115 | FR-106 document reference | Restore post selection |
| Frame witness | `population` | FR-115 | Declaration identity; a link change's is its `source` population | Restore population |
| Frame witness | `change` | FR-115 | One tagged change from table above | Restore exact change and permission |
| Document reference | `authority` | FR-106 | FR-001 label | Restore label |
| Document reference | `identity` | FR-106 | FR-001 label | Restore label |
| Document reference | `revision_namespace` | FR-106 | FR-001 label | Restore label |
| Document reference | `revision` | FR-106 | FR-001 label | Restore label |
| Change | `kind` | FR-115 | One of five tags above | Select typed variant |
| Change | `object` | FR-115 | Object key | Restore key |
| Change | `field` | FR-115 | Declared field name on field write | Restore field |
| Change | `type_name` | FR-115 | Declaration key on create or delete | Restore type |
| Change | `pre_type` | FR-115 | Declaration key on retype | Restore pre type |
| Change | `post_type` | FR-115 | Declaration key on retype | Restore post type |
| Change | `relationship` | FR-115 | Declaration key on link | Restore relationship |
| Change | `difference` | FR-115 | `added` or `removed` on link | Restore difference |
| Change | `source` | FR-115 | Object reference `{population, key}` on link | Restore source end |
| Change | `target` | FR-115 | Object reference `{population, key}` on link | Restore target end |
| Change | `modifies` | FR-115 | Ordered declaration-key array on field write or link | Restore checked grant |
| Change | `creates` | FR-115 | Ordered declaration-key array on creation | Restore checked grant |
| Change | `deletes` | FR-115 | Ordered declaration-key array on deletion | Restore checked grant |
| Declaration key | `package` | FR-056, FR-115 | Package identity | Restore key package |
| Declaration key | `node` | FR-056, FR-115 | IR node identity | Restore key node |
| Clause run | `extraction` | FR-031, FR-267, FSpec FR-352 | Extraction record of an extracted clause body, absent otherwise | Restore record or absence |
| Disposition | `temporal` | FR-330, FR-267 | Closed temporal disposition, evaluate stage of a Temporal selection only | Restore typed temporal verdict or trace refusal |
| Temporal | `kind` | FR-267 | One of the tags of the temporal table | Select verdict variant |
| Temporal | `deadline` | FR-501 | Unsigned watermark tick | Restore deadline |
| Temporal | `reason` | FR-501 | Closed indeterminate reason object | Restore reason |
| Temporal | `guard` | FR-501 | FR-100 outcome `location` form | Restore guard location |
| Temporal | `dimension`, `clock`, `retained`, `asserted` | FR-502 | Contradicted dimension, clock name, two closed progress values | Restore typed contradiction and check `outcome.fields` |
| Temporal | `position` | FR-327 | Unsigned trace position | Restore position |
| Temporal | `counterexample` | FSpec FR-364, FR-330, FR-128, FR-331 | Observed- or model-arm `TemporalCounterexample` the report holds, selected by trace input | Restore the closed typed arm; replay authenticates subject semantics |
| Temporal | `count`, `min_count` | FR-327 | Unsigned counts | Restore counts |
| Temporal | `constraint` | FSpec FR-364 | Fairness member `{kind, operation, granularity}` | Restore constraint |
| Temporal | `limit`, `value`, `setting` | FR-194 | Limit name, value as a decimal string, setting name | Restore limit |
| Temporal | `variant`, `expected`, `found`, `profile` | FR-330, FR-267 | `TemporalRefusal` variant tag and its payload | Restore exact refusal variant |
| Separating witness | `quantifier` | FSpec FR-352 | FR-351 occurrence key when assigned | Restore component |
| Separating witness | `deciding_element` | FSpec FR-352 | Canonical typed value | Restore component |
| Separating witness | `index` | FSpec FR-352 | Unsigned position when assigned | Restore component |
| Separating witness | `value_path` | FSpec FR-352 | FR-207 runtime value path | Restore component |
| Separating witness | `trace_position` | FSpec FR-352 | Unsigned position when assigned | Restore component |
| Separating witness | `deciding_comparison` | FSpec FR-352 | FR-351 occurrence key on a comparison record | Restore component |
| Separating witness | `operands` | FSpec FR-352 | Two canonical typed values on a comparison record | Restore component |
| Separating witness | `decision_path` | FSpec FR-352 | Non-empty occurrence-key list on a comparison record | Restore component |
| Command error | `format` | FR-267 | Exact `native-run-result/2` | Check before variant selection |
| Command error | `stage` | FR-100, FR-267 | Command stage | Restore stage |
| Command error | `code` | FR-100, FR-267 | Catalog code | Restore code |
| Command error | `cause` | FR-100, FR-267 | Catalog cause when assigned | Restore cause or absence |
| Command error | `message` | FR-100, FR-267 | Human-readable diagnostic | Restore message |
| Command error | `details` | FR-100, FR-267 | Code-specific closed object | Restore details |
| Command error | `basis` | FR-267 | `unavailable` | Require unavailable |

### CG source-identity boundary

- The FSL producer SHALL emit only the members defined by
  [FSpec FR-352](ix://agent-ix/filament-specification/FR-352) and this requirement;
  generated-source identity, source-map identity and coverage producer or tool
  version are not additional `/2` members.
- A consumer SHALL NOT treat successful `/2` decoding, its disposition, basis,
  witness or [FR-109](FR-109-run-a-state-clause-through-the-spine.md)'s
  `package_id` as authentication of CG generated source, source maps or
  coverage-producer execution.
- When CG consumes `/2` for a campaign, CG SHALL pair the result with a
  separate CG-owned producer/artifact binding receipt that authenticates the
  association between that exact result, the producer execution, and the
  exact generated source and source map used by the campaign. CG owns the
  receipt's representation, trusted producer authority and verification under
  [CG FR-004](ix://agent-ix/filament-contract-codegen/FR-004) and
  [CG interface-001](ix://agent-ix/filament-contract-codegen/interface-001).
  Caller declarations, matching paths and self-declared producer metadata
  alone do not authenticate this association.
- If the receipt is absent or unauthenticated, any required association is
  absent, or its result, producer execution, source or map does not match the
  supplied campaign inputs, then CG SHALL refuse the binding with a
  structured non-success analysis outcome identifying the missing,
  unauthenticated or mismatched association and retaining available input
  identities. Such an outcome cannot qualify the campaign, emit a measured
  coverage classification from those inputs or discharge its coverage
  obligation.
- When the receipt's associations authenticate and match, CG SHALL retain the
  decoded FSL disposition, basis and witness without upgrading the outcome;
  the receipt establishes the association only. Coverage and campaign
  success remain subject to CG's own obligations.
- When the strict reader returns a command-error variant, CG SHALL retain
  its stage, code, optional cause, message, details and unavailable basis as
  a non-success execution outcome. Even a matching authenticated receipt
  cannot make a command error qualify a campaign, produce a measured
  coverage classification or discharge its coverage obligation.
- When CG refuses the binding of a valid `/2` document, CG SHALL preserve
  that document's decoded outcome separately from the binding diagnostic.
  Missing external identity is not a malformed `/2` document or an FSL
  execution refusal. The strict wire reader continues to reject an invalid
  document or unsupported format before consumer binding; it adds no
  compatibility reader or inferred wire members.

## Outcome axes

Every clause-run result document SHALL carry FR-622's `axes` object, whose
`activation`, `execution`, `truth` and `settlement` members are the FR-516
result's four fields of the assessed instance in FSpec FR-521's spelling. The
document's category is unchanged by them. The category labels and temporal
disposition kinds the document carries are the ones FSpec FR-352 registers.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-267-AC-1 | FR-266-AC-1's `AllBelow` over `high` report writes a document with `format` `native-run-result/2`, `basis` `decisive-counterexample` and a `witness` holding the `forall`'s occurrence key, the reference to `mid`, `index` 1, the population-root value path and no `trace_position` member; the bytes equal their own RFC 8785 re-encoding, and reading them back gives an equal basis and record. The `AllBelow` over `low` report writes `closed-scope` with no `witness` member, and the bounded-stop report writes `unavailable` with no `witness` member. | Test |
| FR-267-AC-2 | Each of these edits of FR-267-AC-1's `high` document refuses, naming the member: `index` removed; an extra member in `witness`; `trace_position` given as `0`; `basis` removed; `basis` `closed-scope` with the `witness` kept; `basis` `decisive-counterexample` with `witness` removed; `format` set to `native-run-result/1`; `format` set to `native-run-result/3`. | Test |
| FR-267-AC-3 | From the change that lands FR-100's clause runner (FR-312's reader plus `run_clause`), `run` over a native-run/1 request whose source declares `edition "9-draft"` returns an outcome carrying no result document and a command-error envelope whose `format` is `native-run-result/2`, with exactly the members `format`, `stage` (`profile`), `code` (`unknown_edition`), `cause` (`unsupported-selection`), `message`, `details` and `basis` (`unavailable`), no `witness` member, exiting 20. | Test |
| FR-267-AC-4 | A valid `/2` document with no CG receipt is accepted by the wire reader but CG refuses its campaign binding, retaining the decoded outcome and an absent-receipt diagnostic; no campaign qualification, measured coverage classification or coverage discharge results. | Test |
| FR-267-AC-5 | With an authenticated CG receipt associating the supplied result, producer execution, generated source and source map, CG accepts the binding and retains the result's original disposition, basis and witness. A bound violation, refusal, unsupported or incomplete result remains that outcome and cannot become success through receipt validation. | Test |
| FR-267-AC-6 | Starting with AC-5's matching inputs, independently replacing the result, producer execution, generated source or source map causes CG to refuse the binding and identify the mismatched association, even when the replacement has the same path or FSL `package_id`. The original decoded outcome and available input identities remain available, with no campaign qualification, measured coverage classification or coverage discharge. | Test |
| FR-267-AC-7 | Independently omitting each required receipt association, or supplying only caller-declared identities and producer metadata without authentication, causes the same non-success binding outcome as AC-4 with the missing or unauthenticated association identified. | Test |
| FR-267-AC-8 | The FSL producer emits no added generated-source, source-map or coverage-producer members; the strict reader rejects an injected member outside the declared `/2` shape, and an otherwise matching external receipt cannot make `/1`, an unsupported identifier or an invalid `/2` document readable. | Test |
| FR-267-AC-9 | The same FSL strict reader returns the clause-run variant for AC-1's document and the command-error variant for AC-3's envelope. CG consumes both typed variants without its own JSON parser and retains AC-3's envelope as non-success with no campaign qualification, measured coverage classification or coverage discharge, including when the binding receipt authenticates and matches. | Test |
| FR-267-AC-10 | Independently removing a required command-error member, adding a clause-run-only member, replacing the unavailable basis with a decisive basis, adding a witness, or violating FR-100's code-specific cause/details rules makes the strict reader refuse with a located diagnostic. Changing an otherwise valid command-error envelope to `/1` or another unsupported format refuses before variant selection. | Test |
| FR-267-AC-11 | FR-115's forbidden-parent-change Frame report writes `disposition.refusal.frame_witness` with its invocation, pre, post, population and `field_write` change naming `child`, `parent` and the checked `modifies` grant; reading the `/2` document restores an equal FR-115 `FrameWitness`. A creation, deletion and retype each round-trip their tagged change. The document has `violation`, `truth: false`, `basis: closed-scope`, no `disposition.outcome` and no top-level `witness`. Independently dropping a frame-witness member or change member, adding an unknown member, mismatching its code or cause with the enclosing refusal, or adding `frame_witness` to a non-Frame disposition refuses with a located wire diagnostic. | Test |
| FR-267-AC-12 | FR-115's link Frame report (TC-1037's invocation I under a frame that modifies no relationship) writes `frame_witness` with a `link` change naming `relationship`, `difference`, `source`, `target` and the checked `modifies`; reading the `/2` document restores an equal FR-115 `FrameWitness`, for `added` and for `removed`. Independently dropping each `link` member or a `source` or `target` member, adding an unknown member, setting `difference` to another value or `null`, and giving an end a bare key refuse with a located wire diagnostic. | Test (TC-1037) |
| FR-267-AC-13 | FR-330-AC-2's `Reaches` over the `Lasso` with an empty prefix and loop 0, 1 writes stage `evaluate`, `violation`, `truth: false`, `basis: closed-scope`, no top-level `witness`, and `temporal` `{"kind": "violated", "position": 0, "counterexample": C}`, where `C` has `trace: "observed"`, `kind: "formula"`, `initial_state: null`, `prefix: []`, `loop` the two snapshots' `{document}` identities, `over_binding: null`, `fairness: []`, `interval: null` and `trace_position: 0`, the JSON integer; the bytes equal their RFC 8785 re-encoding. FR-331 replaying `C` under an FR-070 envelope naming `Reaches` settles `reproduced-with-evaluated-witness` (FR-331-AC-1). FR-330-AC-1's `Bounded` violation writes `interval` `{"lower": "0", "upper": "1"}`. | Test (TC-1160) |
| FR-267-AC-14 | Each of these FR-330 reports writes its temporal table row and reads back to an equal disposition: FR-330-AC-2's `pending` (`pending`, `basis` `unsettled`, no `truth`, no `outcome`) and `holds`; FR-330-AC-4's `incomplete` (`outcome` limit from its configured evaluation bound); FR-330-AC-5's `undefined` (`position` 2, `outcome` `{"kind": "undefined", "reason": "division-by-zero"}`, `basis` `closed-scope`, the envelope `cause` `division-by-zero`, `prefix` the three snapshots); FR-330-AC-6's `missing-fairness-premise` (`outcome` refused `unsupported_projection`/`missing-fairness-premise`, `constraint` `{"kind": "weak", "operation": ..., "granularity": "whole"}`); TC-1160's nested `InUnitAny(c.value)` fixture over `Finite` 0, 2 writes `condition-refused` at position 1, preserves the refusal record including the argument locus in `InUnit(x)`, and reads back equally; removing `position` refuses. The `GuardUndefined` clause (`on each (q: Counters::Counter) when (temporal_mod_undefined(q.value))`, FR-330-AC-5's function with its body checked under `Kernel`) over `Finite` 2, 0, 1, whose `undefined` at `position` 0 has the envelope `locus` `{"guard": "on-each"}`, `cause` `division-by-zero` and a one-snapshot `prefix`. None writes a `refusal` member. FR-330-AC-3's empty-loop report and the empty `Finite` report write no temporal row: each is FR-645's trace refusal, written as the stage `evaluate` refusal record FR-645-AC-1 and FR-645-AC-2 state (`reason` `empty-lasso-loop` or `empty-finite-trace`, `outcome` refused `invalid_runtime_input`/`invalid-value`) with no `temporal` member, and reads back to an equal refusal; FR-645 is the one authority for how an empty trace is reported. Independently adding `temporal {"kind": "holds"}` to FR-109-AC-3's dangling-parent stage `admit` document, setting `kind` to `held`, adding `temporal` `{"kind": "trace-refused", "variant": "empty-loop"}` to the empty-loop refusal document, dropping `counterexample` from AC-13's document, setting its `trace_position` to `1`, setting it to the string `"0"`, to `-1`, to `0.5` or to `9007199254740992`, adding a top-level `witness` to AC-13's document, and setting the `pending` document's `basis` to `unavailable` each refuse with a located wire diagnostic naming the member. | Test (TC-1160) |
| FR-267-AC-15 | As wire vectors, reports built to hold each verdict: `TemporalVerdict::Undefined{at: 0, cause: InsufficientData{count: 1, min_count: 5}}` (no run: FR-330 refuses a window aggregate over a model subject at compile, `AggregateModelSubject`) writes `insufficient-data` at `position` 0 with `count` 1, `min_count` 5, category `undefined`, `basis` `unavailable`, no `truth` and `outcome` `{"kind": "undefined", "reason": "insufficient-data"}`; `TemporalVerdict::WindowLimitReached{limit: max_window_values, value: 2, setting: monitor.max_window_values}` (no run: a clause run has no window-limit input, and the default `max_window_values` is 2^20) writes `window-limit-reached`, category `incomplete`, with `limit` `max_window_values`, `value` `"2"` and `setting` `monitor.max_window_values` and `outcome` `{"kind": "incomplete", "limit": "max_window_values"}`; FR-330-AC-5's report rebuilt to hold the family cause `absent-key` (no run: the `Counter` unit's one population holds every `over` object, so no `lookup` of it is absent) writes `undefined` at `position` 2 with `outcome` reason `absent-key` and envelope `cause` `absent-key`. Through FR-330, FR-328-AC-1's `always holds(c.value <= 1)` over the infinite-trace `Finite` prefix 0, 1, 2 writes `violated` at `position` 0 with a counterexample whose `prefix` holds the three snapshots, `loop` is empty and `interval` is `null`. Each reads back to an equal verdict; independently dropping `count`, `min_count`, `limit`, `value` or `setting` refuses naming it, and setting the `absent-key` document's reason and envelope cause to `absent-value` refuses naming `disposition.outcome.reason`. | Test (TC-1160) |
| FR-267-AC-16 | Independently: adding `temporal` `{"kind": "holds"}` to FR-330-AC-4's bounded-stop report (stage `evaluate`); adding a `refusal` member to AC-13's `violated` document; setting the `outcome` reason of AC-14's `undefined` document to `insufficient-data`; adding an unknown member to AC-14's bounded-stop record; setting the `outcome` of FR-330-AC-4's report to `{"kind": "undefined", "reason": "insufficient-data"}` with category `violation` (the category FR-109-AC-7's `precondition-false` report takes, with that reason); and replacing its stop setting with `monitor.max_window_values`, each refuse with a located wire diagnostic naming the member (FSpec FR-352-AC-11, FR-352-AC-12). | Test (TC-1160) |
| FR-267-AC-17 | A clause-run report over an extracted Markdown clause body is written with a top-level `extraction` member holding exactly FSpec FR-352's `original`, `body`, `binding`, `outcome` and `map` members, plus `original_regions` for a refusal whose locus names a body span, and reads back to an equal record; a report over a unit given as bytes writes no `extraction`; an `extraction` with an unknown top-level member `source`, with `map` missing, with `binding` `null`, with a numeric `body.identity`, and with `map.segments` `[]` each refuse naming `extraction` and the member (FSpec FR-352-AC-13). | Test (TC-109) |
| FR-267-AC-18 | Each finite-window report writes its row and reads back to an equal verdict: FR-501-AC-4's `Window` run (`eventually[0,5] holds(c.value > 0)` over stamps 0, 2, 5 with `c.value` 0, 2, 0, watermark 5, complete through 5, position 1's valuation absent) settles `TemporalVerdict::Indeterminate` at position 0 with reason `MissingValuation` (position 1, atom `holds(c.value > 0)`) and writes category `indeterminate`, `basis` `unavailable`, no `truth`, no `outcome` and `temporal` `{"kind": "indeterminate", "position": 0, "reason": {"kind": "missing-valuation", "position": 1, "atom": "holds(c.value > 0)"}}`, while the report's exit stays 11 (FR-285-AC-7); the same run at watermark 3 settles `PendingWindow` (position 0, deadline 5) and writes `pending-window` with category `pending` and `basis` `unsettled`; `ActivationIncomplete` writes `activation-incomplete` with its guard location; `ProgressLimitReached` writes `progress-limit-reached` with `limit` `node count` and `setting` `progress.covered_positions`; FR-502-AC-1's watermark contradiction writes `progress-contradicted` with `dimension` `watermark`, `retained` `{"kind": "watermark", "watermark": 100}` and `asserted` `{"kind": "watermark", "watermark": 60}`. Independently setting the `indeterminate` document's category to `undefined`, dropping its `reason`, adding an unknown `reason` member, setting the `pending-window` document's `basis` to `unavailable`, setting the `progress-limit-reached` document's `setting` to another name, and changing a `progress-contradicted` outcome field each refuse with a located wire diagnostic naming the member. | Test (TC-1160) |
| FR-267-AC-19 | Writing FR-330-AC-12's `forall` violation report and reading it back restores an equal `temporal` verdict and `counterexample` and restores `decisive` as absent; the written `temporal` member holds no `decisive` and the reader refuses a `decisive` member inside it, naming the member. | Test (TC-742) |
| FR-267-AC-20 | Each of the six rows `pending-window`, `pending-next-event`, `indeterminate`, `activation-incomplete`, `progress-limit-reached` and `progress-contradicted`, and the `pending` row, is written with exactly the members, `category`, `basis` and `outcome` of its FSpec FR-352 row (FSpec FR-352-AC-16): `pending-window` at position 0 with deadline 5, `pending-next-event` at position 3 and `pending` with category `pending` and basis `unsettled`, `indeterminate` with category `indeterminate`, `activation-incomplete` and `progress-limit-reached` with category `incomplete` and no `outcome`, and the watermark `progress-contradicted` with category `refusal`. The reader refuses a `temporal` whose `kind` is outside the seventeen (`pending-forever`), naming `disposition.temporal.kind` (FSpec FR-352-AC-17). | Test (TC-1980) |
| FR-267-AC-21 | A `timestamped` run's result carries `ledger` in `filament.progress-ledger/1` form and reads back equal; a `finite` run's result with a `ledger` member added is refused naming `ledger`; FR-645-AC-1's refusal writes `reason`, `request_pointer` and `message` and reads them back. | Test (TC-1663) |
| FR-267-AC-22 | A clause-run result document carries `axes` equal to the FR-516 result's four fields, and two runs differing only in scope closure differ only in `axes.settlement`. | Test (TC-1582) |
| FR-267-AC-23 | The `native-run-result/2` document of FR-265-AC-11's `MatchesParent` run writes `witness` with `deciding_comparison`, `operands` `[600, 0]` in the kernel value wire form, `decision_path`, `deciding_element` `false` and `value_path`, and no `quantifier`, `index` or `trace_position`; the reader restores the equal record; the same document with `operands` removed, with one operand, or with a `quantifier` added each refuses naming that member. | Test (TC-2981) |
| FR-267-AC-24 | A `window-limit-reached` row is written with `value` the decimal string `"2"` for a `max_window_values` of 2, and a `progress-limit-reached` row with `value` `"4"` for a covered-position limit of 4; each reads back equal, and the reader refuses either row with `value` a JSON number or with a leading zero (`"02"`), naming `disposition.temporal.value`. | Test (TC-1160) |
| FR-267-AC-25 | Through `command::run`, FR-663-AC-3's run whose snapshot object `child` lacks `parent`, the same run with an unknown member `extra` on `child`, and FR-868-AC-1's runs whose snapshot `model` carries `version` and carries `digest` each write a `native-run-result/2` document at stage `admit` whose `disposition.refusal.locus` has `kind` `document`, the snapshot's labels, its path, the pointer FR-663 or this requirement states (`/populations/0/objects/1/fields/parent` for the absent member; `/model/version` and `/model/digest` for the header runs, with `object` `null` and `member` `version` or `digest`), the header runs keeping `field` `model.version` or `model.digest` beside the locus `member`; `read_native_run_result` accepts each document and restores a refusal with the same `code`, `cause`, `fields` and an equal `document` locus. A healthy run over the same snapshot reads back with no refusal. | Test (TC-3081) |
| FR-267-AC-26 | The reader refuses AC-25's missing-member document, naming `disposition.refusal.locus`, with `kind` set to `snapshot`, with `kind` removed, with `member` removed, with an added member `line`, with `pointer` set to `child` (not an RFC 6901 pointer), and with `pointer` set to `null`; and refuses a `region` locus carrying `pointer`, an `artifact` locus without `identity`, and an `artifact` locus carrying `digest` beside `identity` and `pointer`; an `artifact` locus `{"kind": "artifact", "identity": {"authority": "agent-ix", "identity": "test:parent"}, "pointer": "/declarations/0"}` reads back equal. The same document with `object` and `member` set to `null` reads. | Test (TC-3081) |
| FR-267-AC-27 | Through `command::run`, the AC-25 run whose snapshot replaces the payload object of a field of `child` with one whose `kind` is the JSON number `1` refuses `invalid_runtime_input`/`wrong-value-kind` (FR-106 payload check 1) with a `document` locus: the snapshot's labels and path, `pointer` to that `kind` member, `object` `{config_history, child}` and `member` `kind`; it reads back equal. A replay request whose member names no member of its package refuses with a `document` locus whose `pointer` is that request member and whose `member` is its name, never an `artifact` locus; an absent request file keeps a `null` locus. | Test (TC-3081) |
| FR-267-AC-28 | A closed, complete scope (a lasso or a closed finite trace) of a guarded clause with every guard false writes `temporal` as `{"kind":"inactive"}`, no disposition `truth` or `outcome`, and axes activation `inactive`, execution `completed` and truth `null`; the reader restores the inactive verdict. Adding disposition truth `true` refuses. | Test |
| FR-267-AC-29 | A locus `{"kind": "input", "member": "selection.json", "operand": "handoff", "pointer": null}` in AC-25's refused document reads back equal, and so does `{"kind": "input", "member": null, "operand": "handoff", "pointer": null}`; the reader refuses, naming `disposition.refusal.locus`, an `input` locus without `member`, one without `pointer`, one whose `operand` is `null`, one carrying `identity` beside its three members, and one whose `pointer` is `selection` (not an RFC 6901 pointer); a locus whose `kind` is `file` is refused as outside the six rows. | Test (TC-3081) |
| FR-267-AC-30 | FR-330-AC-19's model violations write canonical `native-run-result/2` documents and read back equal typed model-arm counterexamples, preserving initial index, typed binding, fairness, transition identities, state keys, loop boundary, interval and report `trace_position`; a later failing activation keeps its nonzero position. The initially terminal case round-trips its actual terminal key. A model `Undefined` document's witness (FR-330-AC-21) round-trips the model state-key envelope and actual truncated prefix. AC-13's snapshot and FR-330-AC-18's sample documents retain their observed-arm forms. | Test (TC-1160) |
| FR-267-AC-31 | The strict reader refuses AC-30's model document with `initial_state` null, a decimal string, negative or above the `Count` maximum; with null or malformed typed-reference binding; with a document or sample step in either prefix or loop; with a mixed step, unknown member, missing transition member or malformed base64url state key; or with `trace_position` unequal to the report position. It refuses a carried undefined model envelope with `document` or `sample` instead of `state_key`, and AC-13's observed document with a model step, non-null initial state or non-null binding. Removing `counterexample` from a `violated` or an `undefined` row refuses. A well-shaped foreign key or binding is subjected to FR-128's semantic replay checks, independently of this structural read. | Test (TC-1160) |
| FR-267-AC-32 | AC-30's actually produced model binding and transition references strictly read and round-trip with `universe` a `NodeId`, `object_type` an `EffectiveId` and `identity` the lowercase hexadecimal of the object identity's UTF-8 bytes (`61` for the Counter fixture's object `a`), including references nested in typed arguments; the read reference holds the text `a`. Independently deleting or adding a reference member, giving `universe` the wrong kind, replacing `object_type` with a backend `NodeId`, corrupting its effective identity, or making `identity` non-text, empty, of odd length, uppercase or not UTF-8 bytes refuses naming the offending member in each reference position. Substituting FR-650's run-value wrapper refuses. These shape assertions do not replace semantic replay authentication. | Test (TC-1160) |
| FR-267-AC-33 | Replacing AC-25's refusal locus with TC-3081's imported origin reads back with the exact `sourceIdentity`, path and coordinates and absent bytes. Its ordinary native-span control reads back with both byte offsets and no `sourceIdentity`. The same loci in `filament-outcome/1` diagnostics read back equally. Case-distinct admitted identities remain distinct; neither reading case-folds the name or derives native source labels from the URI. | Test |
| FR-267-AC-34 | In each document kind, TC-3081's missing imported identity, identity on a byte-bearing span, one-sided byte, null identity, null byte and added native source-pair mutations each refuse at the locus or its defective member. A byte-zero endpoint does not repair an imported location with unavailable bytes. Complete authored range endpoints read back exactly even when unequal. | Test |
| FR-267-AC-35 | The command writer's stage-`call` errors read back with the same `stage`, `code`, `cause` and closed `details`: an FR-650 argument defect retains its catalog cause and `position`/`path` (plus the unit-bound triple when present); FR-283's `SourceNotSupplied` retains `invalid_runtime_input`/`missing-member` and `{"field":"sources"}`; FR-960's unknown requirement claim retains `missing_declaration` and `{"claim":{"node":N,"occurrence":O}}`; FR-100's unqualified supplied helper retains `unsupported_construct` and either its parameter `position` or `{}`; and FR-049's object-environment refusal retains its typed code/cause and `object`/`field`. A replay recompile that refuses `unknown_edition` writes cause `unsupported-selection` (FSpec FR-500 "One edition"), stage `profile` and FR-027's profile diagnostic (`phase`, `code`, `path`), and reads back. The reader refuses each form when its cause, closed members or required value types are changed. | Test |
| FR-267-AC-36 | These command-error documents read back through the strict `/2` reader as a command error and carry an object `details`, never `null`: the `tl-lower` refusals `unknown_profile`/`unsupported-selection` and `missing_declaration`/`missing-name` (FR-931-AC-3) and the `refinement-transfer` refusal `missing_declaration`/`missing-name` at stage `select` (FR-1031-AC-2), each of which the route's own reader also reads as a command error; and the documents of the causes `ClocksGivenTwice`, `OutputGivenTwice`, `ExtractionRequiresRun`, `ExtractionPackageConflict`, `EmptyCompileProgram`, `AnalyzeFault`, `MonitorFault`, `MonitorCancelled`, `ItemsFault`, `TlFault`, `ExtensionCatalog`, `UnknownExtensionCapability`, `OutputExists`, `IntegerDivisionLaw`, `TlCorrespondence` and `TlClause`. | Test (TC-2602, TC-2921) |
| FR-267-AC-37 | The `unknown_edition` command error of a `run` request whose source declares another edition writes cause `unsupported-selection` (FSpec FR-500 "One edition", FR-272), stage `profile`, and in `details` FR-027's diagnostic at the edition literal as exactly `phase` (`profile`), `code` (`unknown_edition`), `message`, `source` (`authority`, `identity`), `path`, `span` (`start` and `end`, each `byte`, `line`, `column`) and `upstream` (`null`), and the strict `/2` reader reads it back. The reader also reads AC-35's three-member replay form, and refuses either form with its cause removed or changed, or a `details` member added, removed or of another type. | Test |
| FR-267-AC-38 | A source run of a `Clause` selection and of a `Temporal` selection each write `package_id` equal to the `name` and lock of the strictly read emitted package, and `claim` naming the selected clause's node, which that package declares, with role `claim` and the clause's ordinal; the strict reader restores both equal. A trace-subject run of a declared clause writes `package_id` naming the request's package, with the compiled unit's lock, and `claim` for that clause. | Test |
| FR-267-AC-39 | A `Function` selection and a `Clause` selection naming an undeclared clause write `package_id` and no `claim`; a unit that refuses at compile writes neither. | Test |
| FR-267-AC-40 | The strict reader refuses, naming the member: `package_id` or `claim` of `null`; a `package_id` lacking `lock` or carrying an unknown member; a `claim` lacking `occurrence`, carrying an unknown member, with a malformed node identity or with an occurrence role other than `claim`; a `claim` without `package_id`; and either member beside a `compile` stage. | Test |
| FR-267-AC-41 | A value-invariant item document of a compiled request writes `package_id` and no `claim`, and reads back; the population-not-held item document writes neither. | Test |
| FR-267-AC-42 | A clause run and a cross-evaluation clause report over a selected checked package (FR-1039) write `package_id` and `claim` equal to the source route's for the same request. `run_package_sampled` and `run_package_snapshots` over an admitted package bind their report to that package's `name` and lock, with `claim` for the clause they drive and no `claim` for a name the package does not declare. | Test |
| FR-267-AC-43 | A temporal clause run and a state clause run stopped by a configured bound each write `disposition.outcome` as `{"kind":"stopped","stop":StopRecord}` and read back the equal FR-286 record, preserving its cause, setting, bound, needed amount and unit, typed location, call stack and route position. A clause-run stop's location retains its structural occurrence `{"node_id": N, "role": R, "ordinal": U}` from the stopped evaluator location, with `U` using FSpec FR-331-AC-87's runtime-index spelling: a nonnegative JSON safe integer, or a canonical U64String above the safe range. A model-trace expansion stopped at `expansion.max_candidates` 1 writes the same form with cause `search-limit`, bound `"1"`, and needed `{"kind":"exact","amount":"2","unit":"count"}`: the expansion owner counts the refused second attempt. The strict reader refuses each missing required StopRecord member, a malformed or noncanonical U64String, a noncanonical occurrence ordinal, a cause/setting/unit mismatch, the old compact `{"kind":"incomplete","limit":...}` form, or a stopped outcome carrying extra sibling `limit`, `value`, `setting`, `bound` or `actual` fields outside `stop`. It also refuses a common stop on a `window-limit-reached` or `progress-limit-reached` temporal row; those stage-local rows keep their own limit result, and typed admission incompleteness keeps its assigned reason (FSpec FR-352-AC-30). | Test |

## Dependencies

- [ADR-031](../decisions/ADR-031-state-forall-separating-witness.md) SW-10,
  SW-11 and rulings R-1 to R-3; ADR-013 §2 (the encoder) and OQ-1 (`/2`
  only).
- [FR-266](FR-266-report-a-clause-run-s-witness-and-settlement-basis.md)
  (the report members), [FR-100](FR-100-run-a-named-function-through-the-spine.md)
  (the command-error paths), [FR-109](FR-109-run-a-state-clause-through-the-spine.md)
  (the spine check route and its `ClauseRunReport`).
- FSpec FR-014 (closed wire and unsupported-version rule), FSpec FR-351 (the
  record and strict reader), FSpec FR-352 (`native-run-result/2`). The spelling of
  the basis member and of the record's components is FSpec's (see
  References).

## References

- The QSL-665 amendment is a source-only proposed contract. No Reference
  result codec, native-runtime strict-reader support or TC-792 execution is
  qualified by the prose. Existing accounting and Requested/Deadline
  provenance retain their owners; QSL-656's reviewed source amendment is
  reconciled independently of this result clarification.
- Owning ticket: Linear QSL-389. Implementation: Linear QSL-45.
- CG source-identity ownership: Linear QSL-688, choosing a CG-owned separate
  producer/artifact binding receipt; CG consumer specification: Linear IR-514.
  The receipt and CG consumer criteria above are specified obligations, not
  claims that CG receipt verification is implemented.
- FSpec half (Linear STD-144): FSpec FR-352 AC-6 and AC-7 (basis label and
  witness members), FR-207 AC-9 to AC-11 (value-path spelling) and
  FSpec FR-351-AC-7 (deciding quantifier); FSpec FR-352-AC-2 refuses `/1`.

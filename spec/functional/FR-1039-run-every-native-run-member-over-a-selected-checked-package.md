---
id: FR-1039
title: "Run every native-run member over a selected checked package without source"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-100
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-945
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-850
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-940
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-767
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-322
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-825
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-961
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-531
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-533
    type: references
  - target: ix://agent-ix/filament-specification/FR-323
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-267
    type: depends_on
---
# FR-1039: Run every native-run member over a selected checked package without source

## Description

A `native-run/1` request MAY select an existing `filament.checked-package/v2`
artifact through its `package` member in place of a `program`. FSL SHALL
then admit the package with the strict checked-package reader, take every
selection a source run reads from its header and bindings from the
package's own `lock` and name rows, run the request's member over the
admitted package through FR-940's read view, and never compile source or
fall back to it. The outcome SHALL equal the outcome of the same request over
the source the package was compiled from, with the same sources supplied for
any text or locus rendering that requires them. Optional caller source
provisions below do not participate in compilation or package execution.

### Decision: the package's records replace the source and its bindings

A source run reads its edition from the program header, its profiles,
dependencies and integer-division law from its declarations and request
members, and its names from the checked source. A checked package records
all of these: its `lock` holds the edition, the ordered profiles, the
dependency selections and the law definitions (the integer-division law
included); its `model_selections` hold the domain packages it was compiled
against; `declaration.qualified_name`, `claim_names` and
`temporal_clause_names` hold every name a request selects. So the package
route reads each from the package, as FR-850 does for analysis, and a
request member that would restate one of them (a `program`, `libraries`,
`refinement_internals`, `integer_division`) is refused rather than reconciled.

## Inputs

- `package`: exactly one of `{"file": P}` or `{"file": P, "equality": E}`,
  `P` the path of a checked-package v2 file (FR-945) and `E` the path of
  that package's equality witness file (an FR-531 equality file, the
  `equality.json` an FR-517 handoff writes), or `{"directory": D}`, the
  path of an FR-517 handoff directory holding `checked-package.json`,
  `identities.json`, when present `equality.json`, and the required
  `dependencies.json` with its package/witness closure (FR-517; FR-850
  "Dependency artifact admission"), each path
  resolved against the request file's directory, each file read counted
  toward `dependent_bytes`. `equality` is optional, a string, and admitted
  on the file form only. Beside `file`
  or `directory` the selection MAY carry `source_package`, the closed object
  `{"identity": I, "version": V}` with `I` and `V` non-empty strings: the
  source package reference the caller states for the package ("The source
  package reference of a package export" below). An `export` over a package
  requires it; every other member ignores it after its shape is read.
- `models`: entries in the run request's admitted formats,
  `semantic-ir/2.0.0` documents and `native-model-unit/1` units compiled to
  their documents (FR-710), each matched by identity to one of the package's
  recorded model selections.
- `sources`: optional top-level caller source provisions, admitted only
  beside `package`, as "Caller source provisions" specifies below.
- Exactly one run member: `call`, `clause`, `items`, `synthesis`, `model_based_test`,
  `verification_plan` (with its `document`, FSpec FR-824), `export` or
  `tl_lowering`. `tl_lowering` is FR-931's member: an object with exactly the
  members `clause` (required), `correspondence` (optional) and
  `cross_evaluate` (optional), decoded under FR-026's closed-envelope rules
  and refused as FR-931 "The member" states.

## Outputs

The member's own outcome document, equal to the source route's, with the
request echo carrying `package` where a source request carries `program`.

## Behavior

- The request reader SHALL refuse, before it opens any selected file, a
  request carrying neither `program` nor `package` (`invalid-request` naming
  `program`), both (naming `program`), or `package` beside `libraries`,
  `refinement_internals` or `integer_division` (naming that member), each at
  stage `request`, exit 20. Where such a request also lacks a member FR-1047
  lists, FR-1047 states which refusal the entry gives.
- FSL SHALL take the edition, profiles, dependency selections and laws from
  the admitted package's `lock`, so a call evaluates `div` and `rem` under
  the law the package recorded (FR-767), and SHALL resolve every name a
  member selects only through the package's name rows: a function through
  `declaration.qualified_name` (FR-945), a clause through
  `temporal_clause_names` or `claim_names` (FR-850), a synthesis declaration
  through `claim_names` (FR-1037), a plan through the supplied plan
  document (FSpec FR-824).
- When a handoff request selects a `frame`, FSL SHALL resolve the model alias
  through the root bindings in `identities.json` (FR-531), then use the
  selected model's effective operations and the package's checked frame for
  an object type, state machine or process. For a process, the reader SHALL
  join each imported clause's receiver and declaring operation owner to the
  admitted normalized process declaration under the original native preparation
  allowance and cancellation handle.
  FSL SHALL preserve FR-115's invocation admission and witnesses and
  FR-702's ordered operation contract results. Before resolving the effective
  operation, FSL SHALL admit an upper bound on the resolution's work and
  temporary storage under the original native preparation allowance. FSL SHALL
  check the original cancellation handle immediately before the admitted
  resolver runs to completion.
- A `tl_lowering` member over a package SHALL lower the temporal clause that
  `tl_lowering.clause` names, resolved through `temporal_clause_names`
  (FR-850), under the correspondence it names or the clause's default, and
  SHALL return the record the source route returns for the same unit and
  member (FR-931 "Atom text": both routes print byte-equal atom text). FSL
  SHALL build the lowering from FR-931 "The lowering input": the declared
  name from that `temporal_clause_names` row, the temporal profile from the
  `temporal_profile` law of the row's `temporal_clause` node, the formula
  graph from that node's `formula` argument read as FR-515's
  `formula_graph()`, and the atom texts from the reader projections of its
  leaves (FR-940). FSL SHALL refuse a `tl_lowering.cross_evaluate` over a `{file}`
  selection as a member that builds states over the package's model world
  (below, with `details.member` `tl_lowering.cross_evaluate`) and run it over
  a `{directory}` selection. It SHALL NOT refuse the member as
  unimplemented, and SHALL NOT run another member in its place.
- A `{directory}` selection SHALL admit and retain FR-850's complete dependency
  artifact closure, with each dependency's own witnesses, through execution and
  replay; it SHALL NOT recompile library source.
- A `{directory}` selection SHALL attach the handoff's identity and equality
  rows as FR-850 "Admission" states. A member whose run builds states over
  the package's model world (a `clause` run, a plan synthesis, a
  `verification_plan` with a step over a state model) needs those rows, and so does a `tl_lowering` with `cross_evaluate`
  (FR-931 "The lowering input"); with
  a `{file}` selection it SHALL refuse `invalid-request` at stage `request`
  with `details` `{"member": "<member>", "requires": "directory"}`, exit 20.
  A `call`, a value `synthesis` and an `export` run from either form.
- A `{file, equality}` selection SHALL read the equality rows from the
  `equality` file through `ReadEqualityRows::read(bytes, package)` against
  the admitted package, the same admission, with the same checks that the
  rows belong to that package, that a `{directory}` selection applies to its
  `equality.json` (FR-850 "Admission", FR-531), and SHALL attach them to the
  package. A `{file}` selection with no `equality` carries no equality rows.
  The rows come only from the producer's witness file and are never derived
  from the package bytes: FR-850, FR-531 and FR-533 are unchanged.
- A `{file}` selection with no `equality`, over a package that holds an
  equality application (its `checked_term_data.equality_decisions` is
  non-empty, FSpec FR-322), SHALL refuse the whole request at stage
  `request` with FR-850's code for the missing witness, `invalid_package`,
  cause `missing-file`, naming `/request/package/equality`, exit 20, and
  write no member outcome (the bytes-only `Equality(Missing)` refusal,
  FR-533). A package with no equality application runs from `{file}` alone.
- When a state-model synthesis needs identity rows to rebuild an enumeration
  or variant and the file selection supplies no such rows, the run SHALL
  refuse at stage `request` with `invalid_package`/`missing-file`, exit 20,
  at `/request/package`. The message names `identities.json` and directs the
  caller to select the checked handoff with `package.directory`.
- A `clause` member over a package SHALL run a `clause`, a state-clause
  selection with a snapshot path (`ClauseWithPath`), a
  `function` claim and a temporal clause over a trace of record samples exactly as
  the source route runs them: the same admission of the request's observation
  documents against the package's model selections, the same evaluation of
  the clause or function body, and the same report, its verdict, `basis`,
  `witness`, `state_clause_counterexample` and `consequent_source_events`
  included. A state clause is selected by its `claim_names` row, the model
  world is the package's model world (FR-940), and a `{file}` selection
  refuses as above. An empty or loop-less trace refuses as the source route
  refuses it (`empty_trace`) with no source region, which a package does not carry; the package route SHALL NOT refuse it as unimplemented. A state clause that reads an operation the package holds no projection of (`reaches`) refuses `unknown_required_feature`/`unsupported-feature` naming the operation.
- An `items` member over a package SHALL admit the package once for the whole
  request and run each selection (`call`, `clause`, `function`)
  as the same selection runs on its own over that package, in
  selection order; its outcome SHALL equal the source route's items outcome.

### Caller source provisions

When a package request carries `sources`, FSL SHALL decode it as an ordered
array of the existing source-file selection records. Each entry is a closed
object with all five members required:

```json
{"file":"unit.native","authority":"example","identity":"unit-1","document":"doc-1","formal_revision":1}
```

`file`, `authority`, `identity` and `document` are strings;
`formal_revision` is a JSON unsigned 64-bit integer admitted by the existing
positive `SourceRevision` constructor. The existing `SourceDocumentId`
constructor validates `document`. This reuses the command's `SourceFile`
record, including its formal metadata; it introduces no inline-text record.
Formal metadata is a caller assignment, not authentication. Native source
admission remains [FR-001](FR-001-read-exact-source.md)'s `Source::read_typed`.

When `sources` is absent or `[]`, FSL SHALL supply no rendering source from
this member. When the array repeats an exact native `(authority, identity)`
pair, FSL SHALL refuse the second entry, even if its file or formal metadata
differs or its bytes would be equal. No label, path, text or metadata is
normalized. This member is admitted for every package run member; it supplies
neither compiler input, libraries, import resolution nor package bindings.

Before opening any selected file, FSL SHALL reject a malformed carrier and
the source-route conflict with the following request-stage diagnostics, exit
20, with no member outcome:

The table's codes name the outer `code` of the `native-run-result/2`
command envelope. Retained host spellings there are `invalid-identifier`
and `io-error`. Native diagnostic catalog spellings `invalid_identifier`
and `io_error` remain unchanged wherever a native diagnostic is carried;
they are not substitutes for the outer command code. The formal constructor
refusal SHALL retain its original diagnostic at `/details`: a rejected
`document` has `/details/code` `invalid_identifier`, while a rejected
`formal_revision`, including zero, has `/details/code`
`invalid_source_revision`. Both keep outer `invalid-identifier`, stage
`request` and exit 20; neither constructor code is normalized to the other.
File-I/O `details` retains its path and OS code without adding a diagnostic
record.

| Defect | Code | Member named |
| --- | --- | --- |
| `sources` is `null`, an object or another non-array value | `invalid-request` | `/request/sources` |
| repeated top-level `sources` member | `invalid-request` | `/request/sources` |
| an entry is not an object, including a positional record array | `invalid-request` | `/request/sources/<i>` |
| an entry lacks, repeats or adds a field, or a field has the wrong JSON type | `invalid-request` | `/request/sources/<i>/<field>` |
| an entry repeats an earlier native pair | `invalid-request` | `/request/sources/<i>` for the second entry |
| `document` or `formal_revision` fails its existing constructor, including revision zero | `invalid-identifier` | `/request/sources/<i>/document` or `/request/sources/<i>/formal_revision`, retaining the constructor diagnostic |
| `program` and `sources` both occur, including `sources: []` | `invalid-request` | `/request/sources` |

After package and model admission, FSL SHALL read and admit the explicitly
selected files once in array order, before executing the run member, using
[FR-026](FR-026-run-standalone-native-workflow.md)'s path resolution,
`dependent_bytes` budget and shared 16,384-selected-file ceiling. The array's
JSON remains subject to `request_bytes`. These are the existing intake
limits; reaching one preserves `resource_exhausted`, category incomplete,
exit 22. An unavailable source file preserves the existing outer `io-error` at
stage `file`, exit 20. An admitted-file source failure, including a blank
native label, invalid UTF-8, BOM or NUL, preserves FR-001's native source/S0
diagnostic and original offered-source details, exit 20. Neither failure is
reclassified as `SourceNotSupplied`.

When execution renders a source region, FSL SHALL match it only by the exact
native `authority` and `identity` of the caller's admitted `Source`. The file
path, formal document/revision and source bytes confer no authentication of
that match. A locus renders its `file` from that source's authored path and
its span from the original source bytes. A finite-window decision-support
atom renders the exact whole atom slice, including authored spaces, under
[FR-283](FR-283-monitor-a-supplied-trace-offline.md) and
[FR-501](FR-501-evaluate-a-temporal-clause-under-the-timestamped-event-finite-window-profile.md),
for timestamped and progressed inputs, with or without a progress ledger.
If no admitted source matches, or the matching source does not hold the
region on UTF-8 boundaries, FSL SHALL preserve FR-283's `SourceNotSupplied`
contract: `invalid_runtime_input`/`missing-member` naming `sources`, stage
`call`, exit 20, with the region's source identity, the clause when applicable,
and no clause record. This also applies to source-native condition and call
refusal loci; it is not an internal fault or a package-reader refusal.

FSL SHALL obtain rendering text only from these caller provisions. It SHALL
NOT discover source files in a handoff, open an unselected source path,
compile these sources, derive source authentication from a hash, or change
the package's semantic authority. Direct byte-only adapters receive admitted
`Source` values from their caller and perform no file intake. The canonical
TL atom text of [FR-931](FR-931-select-the-tl-correspondence-through-the-tl-lowering-request-member.md)
is unchanged: its lowering uses package reader projections, not `sources`.

### A package that cannot run

Each refusal is at stage `request`, exit 20, with no member outcome, and
none falls back to source:

| Defect | Code / cause | Locus or `details` |
| --- | --- | --- |
| the selected file or directory is missing or unreadable | `invalid-request` | names `package` and the path |
| the `equality` file is missing or unreadable | `invalid-request` | names `package.equality` and the path |
| `equality` beside `directory`, or not a string | `invalid-request` | names `package.equality`; refused before any selected file is opened |
| `ReadEqualityRows::read` refuses the `equality` file (`Malformed`, `Format` or `Unjoined`) | `invalid_package`, cause `refused-file`, retaining the `EqualityFileRefusal` variant and its first row (FR-850) | names `package.equality` and the path |
| no `equality` on the file form over a package that holds an equality application | `invalid_package`, cause `missing-file` (FR-850) | `/request/package/equality` |
| `contract_version` is not `filament.checked-package/v2` | `unknown_wire`/`unsupported-wire`, `actual` the version read, `expected` `filament.checked-package/v2` | `/request/package/contract_version` |
| the strict reader refuses the bytes | `invalid_package` with the reader's cause | the reader's pointer, under `/request/package` |
| the `lock` edition is not `1-draft` | `unknown_edition` (stage `profile`) | names the package and the edition |
| a recorded model selection has no matching `models` entry | `missing_import`/`missing-selection` | `/request/models`, naming the identity |
| a `models` entry matches no recorded model selection | `invalid-request` | `/request/models/<i>`, naming its identity |
| the member's target is absent from the package's name rows | the member's own refusal (FR-945, FR-850, FR-1037, FSpec FR-824) | the member's pointer |

### Members a package cannot decide

The package route's target is the source route's outcome for every member.
Where the admitted package does not carry what a member reads, the run
refuses typed instead of writing a different outcome: stage `request`,
`unknown_required_feature`/`unsupported-feature`, exit 21, with a message
that ends in the reason below. The package is admitted first, so a package
that does not read refuses as "A package that cannot run" states.

| Member | Locus | Reason | What the package does not carry |
| --- | --- | --- | --- |
| a state clause that reads the `reaches` model operation | `/request/clause/selection` | `filament.op.model.reaches` | a projection of that operation |
| `clause` with a `frame` selection over a lone package file | `/request/clause/selection` | `frame-model-alias` | the handoff's binding of the alias `M` of `M::T::op` |
| a `verification_plan` step, including a `model_based_test` step, whose local value-domain declaration is not retained | `/request/verification_plan/document/nodes/<i>/domain/node` | `domain-declaration-not-retained` | a declaration identity for the selected local domain name; transparent aliases create no such identity |
| `items` with a `value_invariants` selection | `/request/items/selections` | `value-invariants-type-invariant-rows` | the type-invariant rows the selection reads |

A transparent source alias such as `type Counts = Int[0,3]` SHALL remain
resolvable on the source route from its genuine checked-source facts. The
package route SHALL NOT infer that alias from an equal underlying type, a
claim parameter, a plan's spelling, caller source text or another package.
When a plan's domain names an admitted source package and a local declaration
name, but the complete admitted declaring document contains no such domain
declaration, the package route SHALL give the located refusal above after
package admission and before any step dispatch or negotiation. Its reason
states absence of a retained declaration, not proof that the name was an
alias. An arbitrary absent local name receives the same refusal and is never
accepted as an alias or generation domain. An unknown domain package, a
malformed reference or a forged model-node key keeps FR-753's existing
invalid-reference refusal. Neither refusal authorizes execution. No alias
fact, new wire member or source fallback is introduced.

This exclusion applies to the domain carried by a selected plan document;
the direct `model_based_test` request gains no new `domain` member. A direct
tester selection with no alias-domain reference continues under FR-752.
Replacing the unavailable domain with a retained model or value declaration
SHALL run the same claim through the existing tester/coordinator with the
original claim identity and evidence ownership. The alias exclusion is not
source/package outcome parity and SHALL NOT be counted as such.

The `model_based_test` package route SHALL use FR-752's sole tester,
generation, oracle, replay and shrinker with the admitted package's model
input; it SHALL NOT refuse the workflow as an unimplemented package core.
The `verification_plan` route SHALL strictly read the selected separate
`filament.verification-plan/v1` document against the checked package name
and use FR-753's existing coordinator. FR-517 writes those documents as
handoff sidecars without changing the checked-package bytes. Both routes
SHALL retain the selected claim occurrence, original request index and
original invocation's native budget, cancellation and evidence ownership.
The whole resolved plan is preflighted before any step dispatch or input
consumer effect, as FR-753 specifies. Member-specific unsupported results
and the explicit exclusions above remain typed at their owning boundary;
neither route recompiles source or substitutes another evaluator.

### The requirement items of a package call

A `call` carrying `requirements` (FR-960) over a package SHALL settle the
called function's requirement items by FR-961's steps 4 to 6, with FR-395's
items read from the package and not from a compile:

- The items of the call SHALL be the package's FSpec FR-825
  `value-validity` rows whose record's `owner` is the function node the call
  resolves through `declaration.qualified_name` (FR-945), in package order,
  each with its row's position in `requirement_items` as its request index
  (FR-531 "Requirement records in the bytes", `BarePackage::call_requirements`).
  A function that owns no row has no items, and its `requirements` member is
  `[]`, as on the source route.
- Each item's claim, kind, extent, result bound, path condition and the rest
  of its FR-331 request item SHALL be read from its row and record node
  (FR-940 "Requirement records"), and the item SHALL be negotiated, settled
  and replayed through the same path as on the source route, its process
  provider requests carrying the admitted bytes of the selected package as
  `package`. An `items` entry whose claim names no item of the call refuses
  `UnknownRequirementClaim` before any item is negotiated, as on the source
  route.
- The `requirements` and `registry` members of the `spine-run-result/1`
  document, the `RunResult.requirements` field and the `execute` outcome's
  `items` SHALL equal, byte for byte, the source route's for the same request
  over the source the package was compiled from. A package whose
  `requirement_items` the strict reader refuses (a row removed, a record node
  without its row) refuses at stage `request` as "A package that cannot run"
  states for a reader refusal, and never settles a shorter item list.

### Decision: the package carries the records, the route does not rebuild them

The source route takes a call's items from the checker's requirement
records: the owner it recorded, the package order of every record, each
record's capability and extent, and each claim site's bound, guards and
roots. None of these is a name row or a `state_clause` node: a
`value-validity` record belongs to a scalar application inside a function
body, and an operation contract's `state_clause` node has no function owner.
Rebuilding them from the graph would re-run the checker's ownership,
guard and extent classification on the package route, and answering with
the records that happen to be derivable would be a partial map. So the
package carries them (FSpec FR-825) and the package route reads them, as it
reads every other fact of FR-531's table.

### The source package reference of a package export

FSpec FR-817's export outcome, and FSpec FR-299's package key, carry
`package.source_package`, the identity and version of the source package
the export was made from. A source export takes it from the source: the
identity the program source declares and the program selection's
`formal_revision` (FR-1015). A checked package does not record the program
selection's `document` or `formal_revision` (FR-027), so the package route
cannot derive the version, and it SHALL NOT invent one, reread or compile
source to find one, or take one from any other member of the package.

- An `export` request over a package SHALL carry
  `package.source_package`. The package route SHALL write the outcome's
  `package.source_package` equal to that pair as given, byte for byte, and
  read nothing else for it. FSpec FR-299, FSpec FR-817 and the FR-027 wire
  are unchanged: the reference has the same shape on both routes, and only
  its origin differs.
- The request reader SHALL check `source_package` whenever it is present,
  before it opens any selected file, and refuse at stage `request`, exit
  20, disposition `invalid-request`, with code `invalid_runtime_input`, the
  cause given and `details` `{"path": P}`:

| Defect | Cause | `P` |
| --- | --- | --- |
| an `export` request over a package with no `source_package` member | `missing-member` | `/request/package/source_package` |
| `source_package` not an object, `null` included | `wrong-value-kind` | `/request/package/source_package` |
| `identity` or `version` absent | `missing-member` | `/request/package/source_package/identity` or `/version` |
| `identity` or `version` not a string | `wrong-value-kind` | that member's pointer |
| `identity` or `version` the empty string | `invalid-value` | that member's pointer |
| any other member | `unknown-member` | that member's pointer |

- A request over a package whose run member is not `export` runs as
  before whether or not it carries `source_package`; a well-formed one is
  echoed in the request echo and read by nothing else.

### Decision: the caller states the source reference of a package

The export outcome needs a source version that the package does not hold.
Adding the program selection's labels to the checked package would change
the FR-027 wire, which FR-027 keeps free of them so that two compiles that
differ only in those labels write identical bytes. Deriving a version from
a digest or from the package identity would put a value in the outcome that
no one stated. The caller who selects a package knows which source it came
from, so the request carries that pair, and the outcome repeats exactly what
was stated.

### Decision: a wrong document type keeps the I2 reader's code

The package route reads the selected bytes through the same I2 reader as
every other checked-package consumer, so a document of another type refuses
with the code FR-096 "The I2 reader locates its refusals in the artifact"
gives that defect: `unknown_wire`/`unsupported-wire` with `actual` and
`expected`. Contract IR's reader names the defect `unknown_contract_version`
(FSpec FR-271, FR-760); FSL's diagnostic catalogue carries it as
`unknown_wire`, and the package route does not add a second FSL code or an
`invalid_package` cause for the same defect. The locus is the reader's
pointer `/contract_version` under `/request/package`, as for every other
reader refusal in the table.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1039-AC-1 | A unit declaring `function half using v(): Integer pure { -7 div 2 }`, compiled with `integer_division` `floor` and selected as `package` `{file}` with the `call` `half`, completes with `-4`, the source route's value under the recorded law, with the source file removed before the run; the same request with `integer_division` refuses `invalid-request` naming `integer_division` before any selected file is opened; a request with neither `program` nor `package` refuses `invalid-request` naming `program`. | Test (TC-3019) |
| FR-1039-AC-2 | The FR-517 handoff of FR-754-AC-3's `Pick` unit (whose objective `Pick * Pick = 49` is an equality application) selected as `package` `{directory}`, and its `checked-package.json` and `equality.json` selected as `{"file": "handoff/checked-package.json", "equality": "handoff/equality.json"}`, each run the `synthesis` member `{"declaration": "Pick"}` to the source route's `candidate` 7, exit 0; the same package selected as `{"file": "handoff/checked-package.json"}` alone refuses at stage `request` `invalid_package`/`missing-file` naming `/request/package/equality`, exit 20, and writes no synthesis outcome; `{file, equality}` naming the `equality.json` of the handoff of another unit with an equality application (non-empty rows, none of which `Pick`'s package joins) refuses `invalid_package`/`refused-file` with the `Unjoined` variant; `{"directory": "handoff", "equality": "handoff/equality.json"}` refuses `invalid-request` naming `package.equality` before any file is opened; a `clause` member over a `{file}` selection refuses `invalid-request` with `details` `{"member": "clause", "requires": "directory"}`, exit 20. | Test (TC-3019) |
| FR-1039-AC-3 | Each defect of "A package that cannot run" refuses at stage `request`, exit 20, with the code and locus its row states: a missing file; a document whose `contract_version` is `filament.checked-package/v1` (`unknown_wire`/`unsupported-wire` with `actual` `filament.checked-package/v1` at `/request/package/contract_version`, never `invalid_package`); a package with an unknown top-level member (`invalid_package` at the reader's pointer); a spine-model package run with no `models` entry for its recorded selection (`missing_import`/`missing-selection` at `/request/models`); and the value package run with one `models` entry, the spine document (`invalid-request` at `/request/models/0`). | Test (TC-3019) |
| FR-1039-AC-4 | FR-1015-AC-4's counter compiled to a package file and exported over `package` `{"file": P, "equality": E, "source_package": {"identity": "example/counter-unit", "version": "7"}}`, `E` the `equality.json` of the counter's FR-517 handoff (its `Inc` postcondition `self.value = pre(self.value) + 1` is an equality application),, with the source file removed, writes `package.source_package` `{"identity": "example/counter-unit", "version": "7"}` and otherwise the source export's `records` and `target_text`; the same request without `source_package` refuses `invalid-request` with `invalid_runtime_input`/`missing-member` at `/request/package/source_package`, exit 20, before the package file is opened (a request naming a missing file gives this refusal, not the missing-file one); `"source_package": null` and `"source_package": "x"` each refuse `wrong-value-kind` at `/request/package/source_package`, `{"identity": "a"}` `missing-member` at `/request/package/source_package/version`, `{"identity": 7, "version": "1"}` `wrong-value-kind` at `/request/package/source_package/identity`, `{"identity": "", "version": "1"}` `invalid-value` there, and an extra member `digest` `unknown-member` at `/request/package/source_package/digest`, each exit 20; FR-1039-AC-1's `call` request over the package runs to `-4` with and without a well-formed `source_package`. | Test (TC-3019) |
| FR-1039-AC-5 | FR-961-AC-2's `Even` request with `call.requirements` `{}` and no providers, and FR-062's RR-12 unit called as `f` with `n = 4` and `requirements` `{}`, each compiled to a package file with an FR-517 handoff and run over `package` `{"file": P}` (RR-12, which holds no equality application) or `{"file": P, "equality": E}` (`Even`, whose `n * 2 - n = n` is one; `E` its handoff's `equality.json`) with the source file removed, write `requirements` and `registry` members equal byte for byte to the source route's (the same request indices, claims, extents, path conditions, records and categories), and the `execute` outcome's `items` equal the source route's; RR-12's `g` called over the package writes `requirements` `[]`; an `items` entry naming a claim of `f` in a call of `g` refuses `UnknownRequirementClaim` before any item is negotiated, as on the source route; the package with the row of `f`'s `+` record removed refuses at stage `request`, exit 20, `invalid_package`/`invalid-value` at `/request/package/semantic_graph/nodes/{n}/body` (FSpec FR-825 rule 14), and settles no item; no request over the package refuses `call.requirements` as not implemented; `Even` selected as `{"file": P}` alone refuses `invalid_package`/`missing-file` at `/request/package/equality`, exit 20. | Test (TC-3019) |
| FR-1039-AC-6 | FR-931-AC-1's `Low` unit compiled to a package file with an FR-517 handoff and selected as `package` `{"file": P, "equality": E}`, `E` its handoff's `equality.json`, with the source file removed, runs `tl_lowering` `{"clause": "Low"}` and `{"clause": "Low", "correspondence": "mltl.online-prefix/v1"}` and returns the records the source route returns for the same members, byte-equal, exit 0: each carries `clause` `Low`, `disposition` `supported`, its `correspondence` (`mltl.closed-trace/v1`, then `mltl.online-prefix/v1`), `formula` `G[0,3] p0`, `atoms` `{"p0": "holds(c.versionNumber <= 2)"}` and the source route's `classification`, built from the `Low` row of `temporal_clause_names`, the `temporal_profile` law of its `temporal_clause` node and that node's `formula` argument (FR-931 "The lowering input"); `{"clause": "Low", "correspondence": "mltl.origin-complete-history/v1"}` returns the source route's `unsupported` record, exit 21; `{"clause": "Nothing"}` refuses `missing_declaration`/`missing-name` naming `tl_lowering.clause`, exit 20; `{"clause": "Low", "formula": 1}` refuses `invalid-request` at stage `request` naming `tl_lowering.formula`, exit 20; and `tl_lowering` beside `call` refuses `invalid-request` naming `tl_lowering`, exit 20; `{"clause": "Low", "cross_evaluate": {"initial": S, "max_steps": 2}}` (FR-931-AC-6's snapshot) refuses `invalid-request` at stage `request` with `details` `{"member": "tl_lowering.cross_evaluate", "requires": "directory"}`, exit 20, and over the handoff `{"directory": D}` returns the source route's record with its `cross_evaluation`, byte-equal. No response is the not-implemented refusal, and none is a `call` or `clause` outcome. | Test (TC-3019) |
| FR-1039-AC-7 | FR-1039-AC-6's `Low` package with a defect in a piece of the lowering input refuses the whole request at stage `request`, exit 20, with no `tl_lowering` record: with its `temporal_clause_names` member removed, `invalid_package`/`invalid-value` at `/request/package/temporal_clause_names`; with the `temporal_profile` law of the `Low` node naming `filament.temporal.unknown/v1`, `unknown_profile`/`unsupported-selection` at `/request/package/semantic_graph/nodes/{n}/body/operation/laws/0/definition`. FR-931-AC-16's unit compiled to a package with the source removed returns, for `{"clause": "Low"}`, the source route's record byte-equal, its atom `count<ix://I/Small>` printed from the `type_argument` member's `alias` (FSpec FR-322 "Named type arguments"). | Test (TC-3019) |
| FR-1039-AC-8 | A package request admits absent `sources`, `[]`, and an ordered array of exactly the five-field records above. Every malformed carrier and constructor-invalid value in the caller source table refuses with its stated request-stage code, member path and exit 20 before any selected file opens, including when `package` names an unavailable file. Independently replacing `document` with `""` and `formal_revision` with `0` gives outer `invalid-identifier`, stage `request`, exit 20, with `/details/code` respectively `invalid_identifier` and `invalid_source_revision`, and `/details/path` naming the corresponding field. A repeated native pair refuses at its second index despite different paths or formal metadata; distinct native pairs are admitted in array order. | Test |
| FR-1039-AC-9 | With valid package and model inputs, each explicit source file is read and admitted once in array order before member execution. An unavailable source file gives outer command code `io-error` at stage `file`, exit 20; invalid UTF-8, BOM, NUL and each blank native label preserve FR-001's source/S0 code, cause and offered-source details. These failures produce no member outcome and are distinct from missing-region-source refusals. FR-026's shared intake ceilings apply without an additional source limit. | Test |
| FR-1039-AC-10 | Source and package runs of TC-1295 rows 41 and 42 use the same admitted source bytes and native references: timestamped and progressed inputs, with and without a ledger, render non-empty decision support with the exact whole atom `holds( p )`. Removing or changing its reference, shortening the admitted source below the region, or placing a region endpoint inside a UTF-8 scalar gives `SourceNotSupplied`, `invalid_runtime_input`/`missing-member` naming `sources`, stage `call`, exit 20, source identity and clause, no clause record. Handoff source bytes cannot satisfy the request. | Test |
| FR-1039-AC-11 | A package call refusal and a refused source-native condition with a region locus render the same code, cause, fields and native source span as their source runs, with `file` equal to the caller-supplied authored path even when it differs from the compiler's path. An omitted or wrong native reference, a short source or a non-UTF-8-boundary endpoint gives the caller-source refusal in AC-10 at stage `call`, exit 20, with no rendered member outcome. Different valid formal metadata does not change native region matching or atom text. | Test |
| FR-1039-AC-12 | A package TL lowering with absent `sources`, `[]` and valid caller sources produces the same canonical atom text from the package projections as FR-931 specifies. Caller sources neither change package evaluation nor supply libraries, imports or bindings; no adapter discovers handoff source bytes, compiles caller sources or authenticates caller labels against their bytes. | Test |
| FR-1039-AC-13 | For `native-run/1` with `package` selected by `file`, a valid non-empty `libraries` selection refuses before any package, model or selected-library file is opened with outer code `invalid-request`, stage `request`, exit 20, and a message naming `libraries`; no member outcome is written. A present, valid `refinement_internals` member with the same package selection refuses the same way before any selected package or model file is opened, naming `refinement_internals`; malformed carrier decoding keeps its existing request rule. For each member independently, when the request also carries neither `call` nor FR-031's clause-run form, this package-member refusal takes precedence over FR-100-AC-25's no-call message. `libraries` absent or `[]` does not trigger this package-member refusal. | Test (TC-3019) |
| FR-1039-AC-14 | the `Low` and `Origin` invariants over `Node` (a model unit with a rank field) compiled to a package with an FR-517 handoff and selected as `package` `{"directory": D}`, with the program source removed, run through the `clause` member as a `clause` selection and as a `clause` selection with an `anchor`, over a snapshot for the node keys `a`, `b` and `c`: each writes the report the source route writes for the same request (verdict, `basis`, `witness`, `state_clause_counterexample`, `consequent_source_events`, usage and exit), true and false verdicts both; the same request over `{"file": P}` refuses `invalid-request` with `details` `{"member": "clause", "requires": "directory"}`; and an invariant on an object the program declares inline, with its own population and no model unit, that reads two of the object's fields writes over the package directory the report the source route writes, for a snapshot that satisfies it (exit 0) and for one that violates it (exit 10). | Test (TC-3019) |
| FR-1039-AC-15 | A Boolean function of a unit compiled to a package, selected as `package` `{"directory": D}` with the program source removed, runs through the `clause` member as a `function` selection over a current snapshot with an object argument, and writes the report the source route writes for the same selection, for a true verdict, a false verdict and an undefined argument. | Test (TC-3019) |
| FR-1039-AC-16 | An `items` request over a package whose `selections` hold a `call`, a `clause` and a `function` selection writes the `items` document the source route writes for the same selections, selection by selection and in selection order, with the source removed; the package is read once for the request. | Test (TC-3019) |
| FR-1039-AC-17 | A `clause` run over a package of a `temporal` clause over a trace of record samples with no position, and of one over a lasso with no loop position, refuses as the source route refuses the same request (the FR-645 `empty_trace` and `empty_loop` trace refusals, exit 20; the target behaviour: a package holds no source, so its refusal carries the same code, cause, reason and pointer and names the clause but holds no source region), and does not refuse as "not implemented yet". | Test (TC-3019) |
| FR-1039-AC-18 | A `clause` run over the checked package for the `Forward` state clause evaluates `filament.op.model.reaches` from the package's model world after the program source is removed. It returns exit 0 and the same report as the source route, including `true` and the deciding object `c`. | Test (TC-3019) |
| FR-1039-AC-19 | A `frame` selection over a complete handoff with the program source removed uses the identities/8 alias binding. Object, state-machine and process owners return the same complete report and exit as the source route. This includes a passing frame, a frame violation with its witness, and ordered imported requires and ensures after a passing frame, including their undefined or incomplete results and source locations. The selected context remains distinct from an inherited operation's declaring owner. An unknown alias in an admitted table gives the source's missing-name result. A populated process frame retains its exact member type, population extent and receiver across both routes, including a wrong-context refusal. A lone package file refuses after admission with `frame-model-alias` and the operation named, and a malformed handoff refuses at admission. | Test |
| FR-1039-AC-20 | A `model_based_test` and a `verification_plan` run over a package write the outcome the source route writes through FR-752's sole tester and FR-753's sole coordinator. Matching tested records, a reproducible refuting trace and its shrink evidence, a multi-step plan, missing required inputs and exhausted bounds retain their claim, evidence, categories and original indices on both routes. A plan document naming another package refuses before dispatch. Neither member returns an unimplemented package-core barrier; unavailable facts keep their explicit exclusions and member-specific typed outcomes, including AC-22's unavailable domain declaration. | Test |
| FR-1039-AC-21 | An `items` request over a package whose selections hold a `value_invariants` selection writes the items document the source route writes. Where the package cannot decide it, the request refuses as "Members a package cannot decide" states, with reason `value-invariants-type-invariant-rows`; the same request over the program source runs and writes its items document. | Test (TC-3019) |
| FR-1039-AC-22 | A checked source importing `lib`'s Boolean callable `Nonneg`, declaring transparent alias `Counts = Int[0,3]` and a `model_based_test` plan step over `Counts`, resolves that alias and runs the original imported claim on the source route. Its emitted handoff and plan, with both program and library source removed, admit the package and then refuse at stage `request`, `unknown_required_feature`/`unsupported-feature`, exit 21, at `/request/verification_plan/document/nodes/0/domain/node`, with reason `domain-declaration-not-retained`, the actual domain package and name, no member outcome, no negotiated or dispatched step and no generated case. Changing only the selected plan's domain to the retained `M::Counter` declaration runs the same imported claim and gives the source route's record and evidence; this positive is distinct from the alias exclusion. An arbitrary absent local domain name in the admitted source package receives the same truthful absence refusal and is never accepted as an alias; an unknown package and a forged model-node key still refuse invalid-reference, exit 20, before dispatch. A malformed checked package selected by the alias plan keeps its strict-reader refusal, exit 20, before this exclusion. A direct tester request gains no domain field and keeps the existing closed request schema. | Test |
| FR-1039-AC-23 | Run `Reach`, a one-step synthesis for `Machine`, over a checked unit that declares enum `Mode`. The `{file, equality}` selection refuses `invalid_package`/`missing-file` at `/request/package`, stage `request`, exit 20. Its diagnostic names `identities.json` and `package.directory`, and it emits no synthesis outcome. Selecting the same compiled handoff directory yields a certified one-step plan, exit 0. | Test (TC-3019) |

## Dependencies

- FR-100 (the run request); FR-945 (the function call); FR-850 and FR-940
  (the handoff directory and read view); FR-767 (the recorded law); FSpec
  FR-322 (the lock and name rows).

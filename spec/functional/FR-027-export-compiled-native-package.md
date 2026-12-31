---
id: FR-027
title: "Compile a 1-draft program source into a checked package"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-002
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-026
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-278
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-285
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-287
    type: references
  - target: "ix://agent-ix/filament-specification/FR-301"
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-640
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-1047
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-121
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-286
    type: depends_on
---
## Description

When a caller hands FSL's library operation `command` (FR-287) a native-compile/1 request file, `command` shall compile the selected program source by the edition its header declares. A `1-draft` source compiles through the spine (S1 to S4, ADR-011 §7.3 M-6a) into `filament.checked-package/v2` bytes. Every other declared edition, `0-draft` included, is one no compiler reads, and `command` refuses it with `unknown_edition`. A source that does not open with a `language "ix:native" edition` header goes to the spine, whose S1 refuses it.

A `1-draft` request's `program` is one source selection or a non-empty array of source selections: the package unit list in request order (FR-480). Every unit of the list compiles into the one checked package.

Each selected source carries the two source labels of
[FR-001](FR-001-read-exact-source.md) under the request identity
[FR-026](FR-026-run-standalone-native-workflow.md) defines.

The driver's `quire compile` reaches `command` (FR-287); `command` returns a
typed outcome and writes nothing to the process streams. A `1-draft` native-compile/1
request is the command encoding of the `parse`, `select`, `check` and
`package` operations composed (FR-278). Every exit status this requirement
states is FR-285's exit code of the outcome's ADR-013 O-16 category.

The request-file owner is the non-core `fsl_command::command` module
([ADR-011](../decisions/ADR-011-stage-dag-and-dependency-architecture.md)
§6.1). Its existing `compile(&std::path::Path)` returns the package bytes.
For the driver, `compile(&CompileRequest)` returns
`Result<CompileOutcome, Box<RunError>>`, where `CompileOutcome` exposes
`package_bytes() -> &[u8]` and `document() -> &fsl_replay::OutcomeDocument`.
The command SHALL construct that document with
`OutcomeDocument::from_package` over the actual typed package result,
before discarding its staged value. The existing `compile` entry SHALL
use the same compilation and emitted bytes, without a second decoder or
compile pass. A failed compilation returns its original typed `RunError`
and no successful `CompileOutcome`.

## Inputs

A closed format/request JSON envelope. The request contains only models,
program and, for a `1-draft` program, `libraries`, the optional `clocks` member
that configures trace-subject clocks
([FR-640](FR-640-select-clock-configurations-in-compile-and-run-requests.md)), using the same source selections and complete authored clause bindings
as native-run/1, the optional `handoff` member (FR-665) and the optional `output` member that writes the package to a file ([FR-810](FR-810-write-the-checked-package-to-a-file-from-a-compile-request.md)) and the optional `call_site` member (a located imported-function selection that changes nothing in the outcome). It contains no runtime artifacts or execution selection other than `call_site`.
The command uses FR-026's default `request_bytes` and `dependent_bytes` intake
ceilings, relative-path resolution, source selection checks and existing
model/compiler stage defaults, unless the caller raises them: `compile` takes
the `--request-bytes` and `--dependent-bytes` intake ceilings and the stage
settings of FR-869, and a refusal at either intake ceiling names the setting,
its maximum and the option that raises it.

## Outputs

For a `1-draft` program, the successful outcome's package artifact is exactly the
`filament.checked-package/v2` bytes the FR-278 composition writes for that
source, with no command wrapper or extra newline; exit code 0. A `1-draft`
program's `program` carries no `clauses` key at all -- any presence,
including an empty array, refuses with `invalid-request` (FR-027-AC-7),
consistent with FR-100's `1-draft` request. A compile request whose
`program` carries an `extraction` member refuses `extraction-requires-run`
at stage `request`, exit 20, before it reads a dependent file, in every
build (FR-031). Each model a `1-draft` request
selects is a domain package
document in format `semantic-ir/2.0.0`, or a model unit in format
`native-model-unit/1` that the command compiles to its document (FR-710),
read and handed to spine `compile` as FR-056's package input; a model in
any other format refuses `invalid-request`, exit 20, naming `models` and the
format; the program's `model`
declarations select it by identity, and the package records each selected
package by its `model_root` node, which carries the identity (FSpec FR-322). A `1-draft` request may carry `libraries`: one
`{identity, source}` object per supplied library, where `source` is
the same source selection a model or the program uses (file and the FR-001
labels), and each library object may carry `refinement_internals`, a JSON
value. A `1-draft` request may also carry `refinement_internals` at its top
level for the program's own refinements. The command hands the libraries
to spine `compile` as its dependency input and the values as its refinement
internals input, unchanged (FR-099, ADR-015 D-1). A
request with no `libraries` supplies none, and one with no
`refinement_internals` supplies the empty list. Each library source counts toward
FR-026's `dependent_bytes` limit. A `1-draft` request
with a library of an empty identity, or with a library object that has any
member besides `identity`, `source`, `refinement_internals` and `integer_division` (a `version`, for one), refuses with `invalid-request`. A `1-draft` request may carry `integer_division`, the integer-division law name, at its top level for the program units and on each library object for that library ([FR-767](FR-767-supply-the-integer-division-law-from-a-command-option-or-request-member.md)). A `1-draft` request may carry `call_site`, an object of exactly `kind` `"imported-function"`, `library` (a library identity) and `function` (a function identifier), the `ImportedFunctionName` FR-121 selects by. When a `1-draft` request carrying `call_site` is admitted and its compile succeeds, the command shall locate that selection over the request's own checked package, as FR-121's `call_site` does over a checked unit, with no second compile pass and no stage limits other than the request's own; a located site changes nothing in the outcome. If the selection is refused, then the command shall refuse the compile, before it writes any `output` file or `handoff` directory and with no package bytes, with the one diagnostic `OutcomeDiagnostic::from_call_site_refusal` builds (its `code`, `cause`, `selection` and `hint`, FR-286 "Missing selections"), category `refusal`, exit 20 (FR-285), at stage I1, with the `message` naming the program source's `identity` label as the package. If `call_site` is not an object with exactly those three members, or its `library` is not a library identity, its `function` is not an identifier, the program source's `identity` is not a library identity, or the request's `program` is a model unit or an FR-480 array of more than one unit (an array of exactly one unit behaves as the single-object form, FR-665), then the command shall refuse `invalid-request` naming `call_site`. A `1-draft` compile validates the
program selection's `document` and `formal_revision` but does not record them:
the `filament.checked-package/v2` wire has no member for them, so two requests that
differ only in those fields write identical bytes. A spine refusal uses the same
command-error envelope, with the refusing spine stage (`source`, `forms`,
`intake`, `assembly`, `check` or `emit`) as its stage and that stage's cause code as its
code.
Intake and static failures carry no package bytes, and their outcome carries
the artifact-command refusal envelope: `format` is `native-run-result/2`, `status` is
`refused` or `incomplete`, alongside the stage and code. This artifact envelope
is outside FR-267's closed `run` command-error reader. On FR-301's six-code
contract, the outcome's exit code is 20 for refusal, malformed
requests and I/O failures; a selected model
naming a real, profile-gated capability this build does not admit — a later
native model profile or a rational scalar/value declared outside its admitting
profile — has exit code 21; incomplete (exhausted) failures have exit code 22.
Writing the package bytes to a stream, and a stream that fails or closes,
are the driver's (FR-287, Overlap).

## Behavior

The compiler command shall select native-compile/1 before decoding request fields.
The compiler command shall read each program unit's declared edition once, in request order, after its source selection check and before any model source is read. Only a non-empty program list whose units all declare `1-draft` reaches the compiler; the first other edition refuses with `unknown_edition` at that unit's edition literal, before header agreement is checked. An empty list refuses with `invalid-request`. If the header declares
an edition other than `1-draft`, `0-draft` included, then the compiler command shall
refuse with `unknown_edition` at stage `profile` at the edition literal, naming the file and the
edition, whatever members the request carries. If the source does not open
with a `language "ix:native" edition "<edition>"` header, then the compiler
command shall hand it to the spine, and S1's refusal of the header is the
command's refusal, at stage `source`.
Each request type shall own its selector from the shared native format catalog.
The compiler command shall use the same source frontend and static compiler path
as the run command, without reading or constructing runtime artifacts.
File intake shall own bounded reading.
The command's compilation module shall own model admission and parse/link/check/package orchestration.
The compiler command shall finish package construction before returning an outcome that carries its bytes.
If a static stage fails, then the compiler command shall return its existing
typed failure without a successful artifact.

Each library source file SHALL count toward `dependent_bytes` by its size,
with the model and program sources; every unit in an array `program` counts
as a program source. Each library source and each program unit also counts
toward FR-026's shared 16,384-selected-file ceiling under the file category
`programs`; a request selecting 16,384 libraries and one program (16,385 total
selected files) exceeds it (FR-027-AC-13).

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-027-AC-2 | Through `command` in process, a directory containing only the selected `1-draft` sources and their compile request compiles, exit code 0. A native-run/1 request given to `compile` refuses `invalid-request` at the request stage, exit code 20, as FR-1047 states; a native-compile/1 request carrying `snapshots`, `invocations`, `selection` or `package` refuses `invalid-request` at the request stage, exit code 20, with no package bytes, without reading a model or runtime file. | Test (TC-105) |
| FR-027-AC-3 | Through `command` in process, for a `1-draft` request, a missing source file returns its original I/O code and malformed syntax returns its original code in an outcome with no package bytes; a program source without `identity`, and one without `authority`, refuses `invalid-request`, exit code 20; request and dependent files past the fixed `request_bytes` or `dependent_bytes` ceiling refuse naming the setting and its maximum, with no package bytes or option hint; no call writes a byte to stdout or stderr. | Test (TC-105) |
| FR-027-AC-5 | A native-compile/1 request whose program source declares `edition "1-draft"` and holds a record, an Integer function and a function with parameters writes exactly the bytes the FR-278 composition returns for that source, and FSL's I2 reader reads those bytes back Verified with no node omitted. Two such requests that differ only in the program's `document` and `formal_revision` write identical bytes. | Test (TC-435) |
| FR-027-AC-7 | A program source declaring `edition "0-draft"`, the same source in a request carrying a library and `refinement_internals`, and a source declaring `edition "7-draft"` each refuse with `unknown_edition` at stage `profile`, exit code 20, no package bytes, and a message naming the file and the edition. A source with no header refuses `invalid_syntax` and one declaring `language "ix:other"` refuses `unknown_language`, each at stage `source`, exit code 20, no package bytes. A `1-draft` request selecting native rule models or clause bindings refuses with `invalid-request`, exit code 20, whatever state the model files are in. | Test (TC-435) |
| FR-027-AC-8 | A `1-draft` source refused at each of `source`, `assembly`, `check` and `emit` returns the refusing stage's cause code and reports that stage, with no package bytes. Any actual `forms` refusal retains the same stage-and-cause propagation. [FR-763](FR-763-name-the-construct-in-every-forms-stage-refusal.md)'s admitted constructs, including `synthesis` and function-body `null`, pass S2 and are not forms-refusal fixtures; its AC-5 exercises `UnrepresentedConstruct` directly because no source reaches it, so this criterion requires no source fixture for that cause. | Test |
| FR-027-AC-9 | A `1-draft` request selecting a `semantic-ir/2.0.0` domain package document whose program declares `model M` by that document's identity writes exactly the bytes the FR-278 composition returns over the same source and package input. Their `model_root` node holds that package's identity, and FSL's I2 reader, given that package as domain package evidence, reads them back Verified. `M::Nope` refuses at stage `assembly` (`missing_declaration`) at `M::Nope`; a missing document or an identity that names no supplied document refuses at stage `intake` at the `model` declaration. | Test |
| FR-027-AC-10 | A `1-draft` request whose program imports `test/geometry` and whose `libraries` supplies it by file and labels writes exactly the bytes the FR-278 composition returns over the same source and dependency input, exit code 0. A `1-draft` request with a library of an empty identity refuses with `invalid-request`, exit code 20, no package bytes; so does one with a library object that has any member besides `identity`, `source` and `refinement_internals`, a `version` for one. | Test (TC-446) |
| FR-027-AC-12 | A `1-draft` request carrying `refinement_internals` at its top level and on a library object hands those values to spine `compile` unchanged, and writes exactly the bytes the FR-278 composition returns over the same source, dependency input and refinement internals input, exit code 0; a request with the member absent supplies the empty list. | Test (TC-446) |
| FR-027-AC-11 | For FR-027-AC-5's, AC-9's and AC-10's requests, the bytes the command writes equal the `package` output of `parse`, `select`, `check` and `package` composed over the same source, domain packages and libraries; for FR-027-AC-8's sources, the refusing operation's stage and cause code equal the command's, and its FR-285 exit code equals the command's exit status. | Test (TC-785) |
| FR-027-AC-13 | A `1-draft` request whose program source and selected models total less than the fixed `dependent_bytes` ceiling, and whose one `libraries` source makes the aggregate one byte over it, stops at intake and settles `incomplete` with `resource_exhausted` (FR-026 Outputs) naming `dependent_bytes` and its maximum, with no package bytes, naming the option `--dependent-bytes` that raises it (FR-869). A request selecting 16,384 library sources in addition to its program exceeds the 16,384-file compile limit and stops at intake and settles `incomplete` with `resource_exhausted` naming `selected files`, `programs`, requested count 16,385 and maximum 16,384, before reading a selected source. | Test (TC-105, TC-446) |
| FR-027-AC-14 | Through `command`, a `1-draft` request whose `program` is an array of FR-480-AC-1's units `U1` and `U2` writes exactly the bytes the FR-278 composition returns over that unit list, exit 0, and the same request with the array reversed writes the same bytes. An array whose second unit declares `edition "0-draft"` refuses `unknown_edition` at that unit's edition literal, naming its file, with no package bytes and before FR-480's header agreement is checked; an empty array refuses `invalid-request`; and an array whose two units exceed `dependent_bytes` together, though each fits alone, settles `incomplete` with `resource_exhausted` (FR-026 Outputs), exit 22, naming `dependent_bytes`. | Test (TC-1210) |
| FR-027-AC-15 | A compile request over FR-121-AC-32's unit and its library `test/units`, whose `libraries` also supplies `test/other` (imported by no `import`) and whose `call_site` is `{"kind": "imported-function", "library": "test/other", "function": "big"}`, refuses with exactly one diagnostic whose members are `cause` `missing-selection`, `code` `missing_import`, `details` `null`, `hint` `Call a function of a library that the unit imports directly, or add the import.`, `locus` `null`, `selection` `unimported-library` and `message` `missing_import/missing-selection: package <I> imports no library test/other`, with `<I>` the `identity` label of the request's program source. No file is written at the request's `output` and no `handoff` directory is created. | Test (TC-3210) |
| FR-027-AC-16 | The refusal of AC-15 has category `refusal`, exit code 20 and stage I1, the stage FR-866-AC-3 and FR-099-AC-3 (`intake`) give the same pair. | Test (TC-3210) |
| FR-027-AC-17 | The AC-15 request with `call_site` library `test/absent` (no such library supplied), and with `test/units` for a unit that imports only `test/wrap` whose source imports `test/units`, each refuse with AC-15's diagnostic naming `test/absent` and `test/units` respectively. | Test (TC-3210) |
| FR-027-AC-18 | The AC-15 request with `call_site` `{"kind": "imported-function", "library": "test/units", "function": "nope"}` refuses with category `refusal`, exit 20 and stage I1, and one diagnostic whose members are `cause` `missing-name`, `code` `missing_declaration`, `details` `null`, `hint` `Declare the name or import the package that declares it.`, `locus` `null` and `message` `missing_declaration/missing-name: package test/units declares no function test/units::nope`, with no `selection` member. | Test (TC-3210) |
| FR-027-AC-19 | The AC-15 request with `call_site` `{"kind": "imported-function", "library": "test/units", "function": "pick"}`, over FR-121-AC-36's `test/units` declaring `pick` over a record, refuses with category `refusal`, exit 20 and stage I1, and one diagnostic whose members are `cause` `operator-ineligible`, `code` `ill_typed`, `details` `null`, `hint` `Use an operator that accepts this type.`, `locus` `null` and `message` `ill_typed/operator-ineligible: package test/units function test/units::pick has a package-dependent signature`, with no `selection` member. | Test (TC-3210) |
| FR-027-AC-20 | The AC-15 request with `call_site` `{"kind": "imported-function", "library": "test/units", "function": "big"}` over the unit that imports `test/units` directly writes the same package bytes and handoff as the otherwise-identical request without `call_site`. | Test (TC-3210) |
| FR-027-AC-21 | A request whose `call_site` is `null`, is not an object, lacks `kind`, `library` or `function`, has a `library` that is the empty string, has a non-string `library` or `function`, has an extra member, has `kind` `function`, or whose `program` is a model unit, or an FR-480 array of two units, refuses `invalid-request` naming `call_site`; the same request with `call_site` valid and `program` an FR-480 array of exactly one unit behaves exactly like the single-object form. | Test (TC-3210) |
| FR-027-AC-22 | A request with a valid `call_site` and a program source `identity` label that is not a library identity refuses `invalid-request`, exit code 20, naming `call_site`, with no package bytes, output file or handoff directory. | Test (TC-3210) |

## Dependencies

- [FR-026](FR-026-run-standalone-native-workflow.md): bounded local command intake.
- [ADR-011](../decisions/ADR-011-stage-dag-and-dependency-architecture.md) §7.3 M-6a: the spine route for `1-draft` sources.
- [FR-056](FR-056-admit-domain-package-model-declarations.md): domain package admission, which spine intake runs.
- [FR-099](FR-099-compile-against-supplied-libraries.md): the dependency input `libraries` supplies.
- [FR-278](FR-278-parse-select-check-and-package-as-library-operations.md): the library operations the command encodes.
- [FR-285](FR-285-map-every-outcome-category-to-one-exit-code.md): the exit function.
- [FR-121](FR-121-locate-a-function-call-site-through-the-replay-facade.md): the call-site entry and `ImportedFunctionName` the `call_site` member selects by.
- [FR-286](FR-286-serialize-every-outcome-as-one-json-outcome-document.md): the outcome document, "Missing selections" and the diagnostic the member's refusal writes.
- [FR-287](FR-287-reach-fsl-through-the-driver-cli.md): the driver CLI.
- [FR-1047](FR-1047-name-every-request-defect-and-return-a-request-example.md): the refusal of a format `compile` does not read and of missing request members.

---
id: FR-665
title: "Write and verify a checked-package handoff through the command"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-517
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-518
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-531
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-640
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-027
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-287
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-286
    type: references
  - target: ix://agent-ix/filament-specification/FR-301
    type: references
---
# FR-665: Write and verify a checked-package handoff through the command

## Description

FR-517's writer produces the checked-package handoff directory a downstream
consumer reads: the package, its sources and models, the selection sidecar,
the identity and equality files and, on request, the adverse mutation
corpus (FR-518). A user of the driver reaches it through two commands:

- **Write.** A `native-compile/1` request (FR-027) MAY carry an optional
  top-level `handoff` member. When it does, the compile also writes the
  handoff directory for the compiled unit, and its outcome document is the
  compile's.
- **Verify.** The library operation
  `fsl_command::checked_handoff::verify(directory, limits)` reads a handoff
  directory back: it reads `checked-package.json` with the strict reader,
  using the evidence the files beside it supply, and checks the admitted
  package against `selection.json` with `Selection::check` (FR-517). The
  driver's `inspect` verb calls it for `inspect --handoff <directory>`
  (FSpec FR-301). That is the command's one form of `inspect`: it serves
  none of the typed views
  ([FR-297](FR-297-inspect-packages-outcomes-and-traces-as-typed-views.md),
  "No CLI form for the views").

The driver calls the command owner directly and never the FSL root package
(FR-287). The writer, `Selection` and the `package_inputs` entry the
writer calls SHALL therefore be owned by `fsl-command`, present in its
default build, and the root package SHALL neither define nor re-export
them. Both commands are in the driver's default build, not behind a build
option.

## Inputs

The `handoff` member, a closed record:

- `directory`: the path of the new directory, resolved against the request
  file's directory;
- `package_name`: the package name FR-517's request takes;
- `execution_points`: optional object keyed by authored state-clause name,
  each value one FR-104 execution point in FR-105's closed form
  (`{"kind": "initialization", "name"}`, `{"kind": "handler", "name"}`,
  `{"kind": "pre", "operation"}` or `{"kind": "post", "operation"}`): the
  `StateClauseExecutionPoints` that `package_inputs` takes (FR-517); absent
  is `{}`, and the FR-517 sidecar records the same object;
- `corpus`: optional, `"none"` or `"standard"` (FR-518); absent is `"none"`;
- `native_join`: required, `{"visits": n, "storage_bytes": n}`, the identity
  file's native join budget (FR-531), which has no default.

The unit, libraries and domain package documents are the compile
request's `program`, `libraries` and `models`. The writer's clock
configurations are the compile request's `clocks` member
([FR-640](FR-640-select-clock-configurations-in-compile-and-run-requests.md)),
taken unchanged: each clock has one configuration, keyed by its clock name,
and the handoff carries no second clock selection of its own, so the
handoff and the package it holds can never configure one clock two ways.

## Outputs

For the write: the compile's outcome document (FR-286), and the directory
FR-517 lists. For the verify: one `filament-outcome/1` document with
operation `inspect`, category success when each copied unit and library file
has the digest the sidecar records, the package reads, matches the sidecar and
locates its occurrences in the sources the sidecar names; otherwise refusal
carrying the digest, the reader's typed refusal, the `SelectionRefusal` with
its `SelectionAxis`, or the source identity refusal below.

## Behavior

- The request reader SHALL decode `handoff` under FR-100's closed-envelope
  rules; a missing `native_join`, an unknown member or a `corpus` value
  other than `none` or `standard` refuses `invalid-request` at stage
  `request`, exit 20, naming the member, before any file is read.
- A value of `execution_points` that is not one of FR-105's four closed
  forms SHALL refuse `invalid-request` at stage `request`, exit 20, at
  `/handoff/execution_points/<name>`, and write no directory. The request
  stage reads no source, so it does not decide whether a key names an
  authored state clause: a key that names none keeps FR-104's S3 refusal,
  `missing_declaration`/`missing-name` at the unit's source-start region
  (FR-104-AC-15), and an accepted point inapplicable to its clause keeps
  FR-104's `invalid_model_binding` refusal. Neither writes a directory.
- If `directory` already exists, then the command SHALL refuse it naming the
  path, exit 20, leaving its contents untouched (FR-517).
- The command SHALL write the directory only after the package is built and
  read back; a compile refusal writes no directory.
- `verify` SHALL read only the directory's files.
- `verify` SHALL read `checked-package.json` with the strict reader bound to a
  definition catalog that holds no extension definition (FR-110-AC-16). These
  allowances are finite: 16 MiB of input; the reader's bounded ceilings on
  nodes (10,000), edges (100,000), occurrences (100,000), diagnostics (10,000)
  and work (1,000,000); and a shared budget of 1,000,000 work and 2^24
  native-join storage units. The budget's read-storage allowance is not
  limited.
- If the reader refuses `checked-package.json`, or the admitted package departs
  from `selection.json`, then `verify` SHALL refuse with the typed refusal the
  reader or `Selection::check` gives.
- The writer SHALL record in `selection.json` the SHA-256 digest of the bytes of
  the copied unit file and of each copied library file, as lowercase hex, in the
  `unit_sha256` member of the sidecar's `package` row and in the `sha256` member
  of each library row.
- `verify` SHALL compute the digest of each copied unit and library file it
  reads and compare it with its row, before it reads `checked-package.json`. A
  difference refuses `Error::SourceDigestDiffers`, code
  `handoff-source-digest-differs`, at `member` the copied file's path
  relative to the directory, `pointer` `null`. The digest detects an edit to a
  copied source, including an edit that leaves every offset and the package
  unchanged. It is not a signature: an edit of both a source and its digest in
  `selection.json` is not detected.
- When the reader and `Selection::check` accept the package, `verify` SHALL
  compile the listed sources under the sidecar's source identity, read that
  package with the same reader, and compare it with the admitted one by the
  typed values the reader returns, never by a second decoding of the bytes. The
  two SHALL hold the same `lock` sources and, for each `source_map` entry keyed
  by node, role and ordinal, the same source identity of each region, in order,
  and the same temporal interval sources (source ordinal, operator-region and
  interval-region source). If they do not, `verify` SHALL refuse
  `Error::SourceIdentityDiffers`, code `handoff-source-identity-differs`, at
  `member` `checked-package.json`, `pointer` `null`. The comparison ignores
  region coordinates (`start` and `end`) and nothing else, so a package whose
  region moved verifies, and a package that gives an occurrence another source
  does not.
- `verify` SHALL take its steps in this order, and the first that fails gives
  the refusal: (1) reading `selection.json` (`handoff-read`,
  `handoff-sidecar`); (2) reading the files the sidecar lists, in the order
  libraries, then domain package documents, then the unit, each library and the
  unit with its digest compared as it is read (`handoff-read`, `handoff-label`,
  `handoff-source-digest-differs`), so a missing listed model refuses before an
  edited unit does, and an edited source refuses before `checked-package.json`
  is read; (3) reading `checked-package.json` (`handoff-read`); (4) compiling
  the listed sources under the sidecar's inputs and gathering the reader's
  evidence (`handoff-compile`, for example for an invalid `package_name`),
  which therefore refuses before a malformed package does; (5) the strict
  reader's decoding of `checked-package.json` (`handoff-reader`); (6)
  `Selection::check` (`handoff-read-back-differs`); (7) reading the package
  the sources compile to and the source identity comparison
  (`handoff-source-identity-differs`), for a package the reader and the
  sidecar accept.
- If every check above passes, then `verify` SHALL succeed (FSpec FR-301). What
  success says: the copied sources are the bytes the sidecar digests name, the
  package is one the reader admits, the sidecar describes it, and it locates
  its occurrences in the sources the sidecar names. It does not say the package
  is the bytes the listed sources compile to: the package's region coordinates
  and any other part of it that no check above reads may differ.

### The locus of an `inspect --handoff` refusal

The handoff directory is an input the caller names by path, not an FR-001
artifact, so an `inspect --handoff <directory>` refusal names its position
with FR-095's `Locus::Input`, written as FR-267's `input` locus, and never
with an `artifact` locus. The refusal's document is operation `inspect`,
category refusal, exit 20, with one diagnostic whose `code` is the
`checked_handoff::Error` code name (`handoff-read`, `handoff-sidecar`,
`handoff-reader`, `handoff-read-back-differs`, and the others of
`Error::code_name`). Its `operand` SHALL be `<directory>` exactly as the
caller wrote it, and its `member` and `pointer` SHALL be:

| Defect | `member` | `pointer` |
| --- | --- | --- |
| the directory does not exist, is not a directory or cannot be read | `null` | `null` |
| a file `verify` reads (`selection.json`, `checked-package.json`, or a `sources/` or `models/` file the sidecar lists) is missing, unreadable, not a regular file or above its byte ceiling (`handoff-read`, `handoff-label`) | that file's path relative to the directory | `null` |
| `selection.json` does not parse as a sidecar (`handoff-sidecar`) | `selection.json` | `null`; `/format` when its `format` is another format's |
| the strict reader refuses `checked-package.json` (`handoff-reader`) | `checked-package.json` | the reader's pointer; `null` for a defect of the byte stream |
| the admitted package departs from the sidecar on a `SelectionAxis` (`handoff-read-back-differs`) | `selection.json` | `null` |
| a copied unit or library file's digest differs from its row (`handoff-source-digest-differs`) | that file's path relative to the directory | `null` |
| the admitted package locates occurrences in other sources than the sidecar names (`handoff-source-identity-differs`) | `checked-package.json` | `null` |
| any other refusal of the read-back (a recompile of the listed sources, a library that cannot be admitted as evidence, the native join budget) | `null` | `null` |

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-665-AC-1 | `fsl_command::command::compile` over a `native-compile/1` request for `tests/fixtures/spine-compile.native` carrying `handoff` `{"directory": "handoff", "package_name": "spine", "native_join": {"visits": 1000000, "storage_bytes": 1000000}}` exits 0 and writes `handoff/` holding `checked-package.json` equal to the compile's package bytes, `selection.json` whose `format` is `filament.checked-handoff.selection/1`, `identities.json`, `equality.json` and `inventory.json`, and no `mutations/`. | Test (TC-1748) |
| FR-665-AC-2 | `verify` over AC-1's directory returns category success with operation `inspect`; over a copy whose `selection.json` names one node count more it refuses with the `SelectionRefusal` axis of that count. Over copies whose `checked-package.json` has its first byte changed to `!`, is empty, or is the single byte `0xFF`, it refuses with the strict reader's typed refusal, written by `inspect` as `handoff-reader` at `member` `checked-package.json`, `pointer` `null`; for the first-byte and `0xFF` copies that refusal is `malformed_wire` with no pointer (filament-contract-ir FR-038-AC-509). Over a copy whose first `source_map` region ends one later, which the reader admits and the sidecar accepts, it returns success (FSpec FR-301). | Test (TC-1748) |
| FR-665-AC-3 | AC-1's request without `native_join`, with `corpus` `"all"`, and with an unknown member `digest` each refuse `invalid-request` at stage `request` naming the member and write no directory; AC-1's request run a second time refuses naming the existing `handoff` path and leaves its files unchanged. | Test (TC-1748) |
| FR-665-AC-4 | A handoff request over `tests/fixtures/parent.native` with `execution_points` `{"CanAttempt": {"kind": "pre", "operation": "attempt"}}` writes a directory whose `selection.json` records that object, and the same request with `execution_points` absent records `{}`; with `{"CanAttempt": {"kind": "loop", "name": "x"}}` it refuses `invalid-request` at stage `request` at `/handoff/execution_points/CanAttempt`, exit 20; with `{"Missing": {"kind": "pre", "operation": "attempt"}}` it refuses `missing_declaration`/`missing-name` at stage `check` at the unit's source-start region (FR-104-AC-15); neither writes a directory. | Test (TC-2627) |
| FR-665-AC-5 | `inspect --handoff handoff` over AC-1's directory with `selection.json` removed writes operation `inspect`, category refusal, exit 20, one diagnostic with code `handoff-read` and `locus` exactly `{"kind": "input", "member": "selection.json", "operand": "handoff", "pointer": null}`, never an `artifact` locus; written `inspect --handoff ./handoff/`, the same refusal's `operand` is `./handoff/`. `inspect --handoff absent`, naming no directory, gives code `handoff-read` with `locus` `{"kind": "input", "member": null, "operand": "absent", "pointer": null}`. AC-2's copy with one node count more gives code `handoff-read-back-differs` with `member` `selection.json`, `pointer` `null`; AC-1's copy whose `checked-package.json` has `contract_version` changed to `filament.checked-package/v1` gives code `handoff-reader` with `member` `checked-package.json` and `pointer` `/contract_version`, the pointer the strict reader names for that refusal (`unknown_contract_version`). | Test (TC-1748) |
| FR-665-AC-6 | Over the handoff of a unit that divides with `div` under the floor law selection, `verify` refuses each changed copy of `checked-package.json` as FR-110-AC-16's catalog-bound read does: the lock row alone changed to `filament.value.integer-division.ceiling/v1`, or to an authority the catalog does not hold, refuses `unknown_profile`/`unsupported-selection` at `/lock/definition_selections/{i}`; the row and its operation law changed to ceiling refuse `invalid_package`/`operation-law-mismatch` at that law's `definition`. | Test (TC-1748) |
| FR-665-AC-7 | AC-1's request with `package_name` `inspect-handoff` (not AC-1's `spine`) over `unit.native` and one library `lib.native` (identity `test/a`), unit source identity `test:unit:a` and package name `inspect-handoff`, writes `unit_sha256` `76909be7bd1040aaad7639e6a90f93219a2e712804a4872d0dfa79070fd86db9` in the `package` row of `selection.json` and `sha256` `83e6ced71d8f9d04cbb48c9c79b815c6d5067d96845a00a8ca1a246dc24650d2` in the library row, where `unit.native` is `language "ix:native" edition "1-draft";`, `profile v = "filament.value.complete/v1";`, `// checked unit` and `import "test/a" as a; function answer using v(): Integer pure { 7 + a::answer() }`, and `lib.native` is the same two header lines, `// checked library` and `function answer using v(): Integer pure { 21 }`, each line ending in a newline. `inspect --handoff handoff` over (a) that directory with the unit under `sources/` edited from `{ 7 +` to `{ 8 +`, (b) the same with `// checked unit` changed to `// khecked unit`, the file length unchanged, and (c) the same with the library's `{ 21 }` changed to `{ 22 }`, refuses `handoff-source-digest-differs`, exit 20, one diagnostic with `locus` `{"kind": "input", "member": "<the edited file's path under the directory>", "operand": "handoff", "pointer": null}`; over (a) with `checked-package.json` also deleted it gives the same refusal. Over a directory written by the same request with the unit's source identity `test:unit:b`, whose `checked-package.json` replaces the first directory's file, it refuses `handoff-source-identity-differs`, exit 20, one diagnostic with `locus` `{"kind": "input", "member": "checked-package.json", "operand": "handoff", "pointer": null}`. Over the unchanged directory, and over AC-2's moved-region copy, it succeeds (exit 0). | Test (TC-1748) |

## Dependencies

- [FR-517](FR-517-write-a-checked-package-handoff-directory-from-source-in-process.md), [FR-518](FR-518-write-the-adverse-mutation-corpus-from-checked-packages-and-name-the-destination-of-every-legacy-case.md), [FR-531](FR-531-evaluate-from-a-checked-package-read-from-its-bytes-alone.md): the writer, the corpus and the identity file.
- [FR-027](FR-027-export-compiled-native-package.md): the compile request.
- [FR-287](FR-287-reach-fsl-through-the-driver-cli.md): the driver reaches the command owner, never the root.
- FSpec FR-301: the `inspect --handoff` form.

---
id: FR-660
title: "Supply extension definitions through the request extensions member"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-006
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/US-029
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-354
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-110
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-111
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-027
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-100
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-275
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-287
    type: references
  - target: ix://agent-ix/filament-specification/FR-467
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-562
    type: depends_on
---
# FR-660: Supply extension definitions through the request extensions member

## Description

A unit selects an extension by a header `profile <alias> = "<identity>";`
whose identity the supplied `DefinitionCatalog` holds as an extension
definition (FR-110 "Extension selection"), and the compiler admits the
extension's forms from that definition (FR-354). The catalog is the caller's
input. The request reader SHALL read the catalog from one optional
top-level member, `extensions`, of a `native-compile/1` request (FR-027) or
a `native-run/1` request (FR-100), and by the `native-analyze/1`, `native-prove/1` and `native-generate/1` requests beside `program` or `package` (FSpec FR-520 "Document members", FSpec FR-834). The `parse` and `check` lifecycle
operations (FR-275) take the same catalog as an optional input, so every
path that reaches S1 reads extension forms from the same caller-supplied
definitions.

Definitions come from the request, not from an installed registry, a search
path or a configuration file: a result then depends only on the bytes the
request names (ADR-029 CB-5 "reads no configuration file the arguments do
not name"), and two machines given the same request and files compile the
same package. A definition is identified by the pair `{authority,
identity}` (FR-111 "Closure"), the same pair the unit's header profile
selects and the checked package's `definition_selections` row records
(FR-110); no other name, path or position identifies it.

## Inputs

The `extensions` member: a JSON array of closed records, each one extension
definition entry in FSpec FR-562's entry form:

- `authority`: the definition's authority, a non-blank string;
- `identity`: the definition's identity, a non-blank string;
- `file`: the path of the definition document, resolved against the
  request file's directory as every `file` member of the request is; the
  document holds FSpec FR-467's `grammar_schema` and `typed_node_schema`;
- `depends_on`: optional, an array of `{authority, identity}` records, the
  definition's dependency edges; absent is `[]`;
- `capabilities`: optional, an array of capability ids from the closed
  complete-V1 inventory; absent is `[]`.

## Outputs

The `DefinitionCatalog` passed to spine compile as `ProfileCatalogInput`
(FR-110, FR-354), in which every entry is a `Definition` with role
`DefinitionRole::Extension`, its exact document bytes, its dependency edges
and its capability ids; or a typed refusal.

## Behavior

- The request reader SHALL decode `extensions` under FR-100's closed-envelope
  rules: a `null` member, an entry that is not an object, an unknown entry
  member, a missing `authority`, `identity` or `file`, or a blank label
  refuses `invalid-request` at stage `request`, exit 20, naming the member,
  before any dependent file is read.
- The command SHALL read each entry's `file` as a dependent file of the
  category `extensions`, charged against the request's `dependent_bytes`
  ceiling and the selected-file count exactly as program, model and
  observation files are (FR-026), in entry order after the program and
  library sources.
- The command SHALL build every entry as a `Definition` with role
  `DefinitionRole::Extension` from the exact document bytes, and SHALL build
  the catalog from all entries. Two entries with one `{authority, identity}`
  refuse `invalid_package`/`conflicting-definition` naming both entry
  indices, before any compile.
- The catalog SHALL apply to every unit the request compiles, the program
  and each supplied library alike; a unit that selects no extension compiles
  exactly as it does without the member (FSpec FR-133).
- When a unit's header selects an identity that no entry supplies and no
  layer has, E3 SHALL refuse `unknown_profile`/`unsupported-selection` at the
  identity literal's span (FR-110). When an entry's `depends_on` names a
  definition no entry supplies, the catalog link SHALL refuse
  `missing_import`/`missing-selection` naming the edge (FR-111).
- An entry's `capabilities` SHALL name only capabilities of the closed
  complete-V1 inventory (FR-111 "Behavior"). The catalog link SHALL check
  every entry's capability ids against that inventory before it validates any
  definition document (FSpec FR-467), and an id outside it SHALL refuse
  `unknown_required_feature`/`unknown-feature` (FR-111's refusal table),
  category `unsupported`, exit 21 (FR-285), with the rendered diagnostic's
  `cause` `unknown-feature` and its message naming the id. The id is a
  capability no FSL build provides, so the request asks for a feature this
  compiler does not have: it is not a malformed definition, and it is never
  reported as `invalid_package`. The class stays distinct from the
  `unsupported-feature` row of the same code, which names an inventory
  capability the closed definitions miss, so a client tells the two apart
  by the cause. A malformed definition document under a known capability
  keeps its `invalid_package` refusal below.
- Definition validation SHALL follow FSpec FR-467 "Validation" through
  FR-354 "Definition validation": the first violated rule of
  `missing-member`, `conflicting-definition` and `definition-cycle` refuse
  `invalid_package` naming the definitions involved during the compile operation,
  at outcome stage `assembly`, exit 20, and no later rule is reported.
- A `missing-member` refusal caused by an extension definition document SHALL
  carry an input locus (FR-095) for the exact request operand and the
  definition file named by that request entry. Its pointer SHALL be the
  RFC 6901 pointer to the first missing member (for example,
  `/typed_node_schema`); FR-267 SHALL write this as an `input` locus. It SHALL
  preserve the refusal's code, cause, message, stage and exit status.
- A unit that uses an extension form without selecting the extension SHALL
  keep the existing refusal of an unselected form (FR-354 "Admission"),
  whether or not the request supplies the definition.
- The `parse` and `check` operations SHALL take an optional catalog.
- Given a catalog, the `parse` and `check` operations SHALL hold and parse
  with its selected extensions exactly as spine compile does (FR-354 steps 1
  to 3); without a catalog they behave as today.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-660-AC-1 | A `native-compile/1` request whose `extensions` member supplies `agent-ix`/`ext.retention` with FSpec FR-467-AC-1's `retention` document, over a `1-draft` unit whose header selects `profile r = "ext.retention";` and which declares `retention Audit { subject: "audit", days: 30 }`, compiles with exit 0, and the package holds one `extension` node of node kind `retention` and a `definition_selections` row `{agent-ix, ext.retention}`. The same unit run through a `native-run/1` clause or function request with the same member compiles the same package. | Test (TC-1740) |
| FR-660-AC-2 | The AC-1 unit compiled with no `extensions` member, and with an `extensions` member that supplies only `agent-ix`/`ext.other`, each refuse `unknown_profile`/`unsupported-selection` at the span of the literal `"ext.retention"`, exit 20. | Test (TC-1741) |
| FR-660-AC-3 | With AC-1's request, a definition document missing `typed_node_schema` refuses `invalid_package`/`missing-member` naming `ext.retention` and the member; its outcome has an `input` locus whose operand is the exact request operand, whose member is the extension entry's `file`, and whose pointer is `/typed_node_schema`. A production whose leading keyword is `function` refuses `invalid_package`/`conflicting-definition` naming `ext.retention`, the core grammar and `function`; two entries `ext.a` and `ext.b` whose `depends_on` name each other, both selected, refuse `invalid_package`/`definition-cycle` naming both in path order; each exits 20 at outcome stage `assembly` of the compile operation. | Test (TC-1741) |
| FR-660-AC-4 | An `extensions` member that is `null`, an entry with an unknown member `version`, an entry missing `file`, an entry with a blank `identity`, and two entries with one `{authority, identity}` each refuse before any compile: the first four `invalid-request` at stage `request` naming the member, the last `invalid_package`/`conflicting-definition` naming both entry indices; with every program and model file absent, none of them reads a file other than the request. | Test (TC-1741) |
| FR-660-AC-5 | An entry whose `file` makes the request's dependent files one byte over `dependent_bytes` settles `incomplete` with `resource_exhausted` (FR-026 Outputs) naming `dependent_bytes`, and with the ceiling raised to the total the same request compiles. | Test (TC-1741) |
| FR-660-AC-6 | The `parse` operation over the AC-1 unit with a catalog holding `ext.retention` returns an admissible `ParsedSource` holding one `retention` form; without the catalog the form refuses as an unselected extension form. | Test (TC-1740) |
| FR-660-AC-7 | A `native-compile/1` request over the unit `language "ix:native" edition "1-draft"; profile p = "filament.value.complete/v1"; function postage_marker using p(): Integer pure { 29 }` whose `extensions` member supplies one entry `{authority: "producer-tests", identity: "original:postal-extension", file: "definition.json", capabilities: ["original:unknown-capability"]}`, with `definition.json` holding `{}`, refuses `unknown_required_feature` with the rendered diagnostic's `cause` `unknown-feature`, category `unsupported`, exit 21, its message naming `original:unknown-capability`, and validates no grammar schema of `definition.json` (FSpec FR-467): the refusal comes before definition validation, so the `{}` document's missing members are not reported, and it is never `invalid_package`. With `capabilities` naming an id of the closed inventory instead, the request does not refuse `unknown-feature`. | Test (TC-1741) |
| FR-660-AC-8 | A `native-generate/1` request whose `extensions` member supplies one valid entry is admitted beside `program` and beside `package`; an entry this requirement refuses refuses at its pointer on both routes. | Test |
| FR-660-AC-9 | The AC-1 unit compiled with its handoff, then a `native-generate/1` request over that handoff's `package` whose `extensions` member supplies the same `agent-ix`/`ext.retention` entry, is admitted: the package's `extension` node reads against the supplied definition, and the item `Small` generates exactly once. The same package under a `native-analyze/1` request with that entry is admitted, not refused `invalid_package`. With the entry absent, or its `file` unreadable, the request refuses as before. | Test |
| FR-660-AC-10 | The AC-1 unit compiled to a package file, then a `native-run/1` request over `package` `{"file": P}` whose `extensions` member supplies the same `agent-ix`/`ext.retention` entry and whose `call` member calls `Small` (`function Small using v(n: Int[0, 9]): Boolean pure { n <= 9 }`) with `n = 4`, is admitted: the package's `extension` node reads against the supplied definition and the call completes with `true`. The AC-1 unit under a `native-run/1` request with `program` and that entry and an `export` member is admitted the same way and its export completes. With the entry absent, or its `file` unreadable, each request refuses as before: the run `package` request with `invalid_package` for the absent entry, the export request with `unknown_profile`/`unsupported-selection` at stage `assembly` (the unit does not compile without the definition), exit 20; an unreadable `file` gives `io-error` naming the file on both. | Test |

## Dependencies

- [FR-354](FR-354-admit-extensions-from-declarative-grammar-and-typed-node-schemas.md): the compile path that reads held definitions.
- [FR-110](FR-110-resolve-header-profile-selections-at-e3.md): the header selection of an extension.
- [FR-111](FR-111-link-a-complete-v1-definition-bundle.md): the catalog and the definition identity.
- [FR-027](FR-027-export-compiled-native-package.md), [FR-100](FR-100-run-a-named-function-through-the-spine.md): the request envelopes that carry the member.
- FSpec FR-467: the definition document's members; FSpec FR-562: the entry form and the CLI option that names the same entries.
- [FR-095](FR-095-occurrence-keyed-source-map-and-locus.md), [FR-267](FR-267-write-run-results-as-native-run-result-2.md): the caller-input locus and its output representation.

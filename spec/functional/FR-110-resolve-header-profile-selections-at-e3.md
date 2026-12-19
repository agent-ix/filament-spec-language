---
id: FR-110
title: "E3 resolves a unit's header profile selections against the layer table"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-014
    type: implements
  - target: ix://agent-ix/filament-spec-language/US-005
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-087
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-056
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-091
    type: traces_to
  - target: ix://agent-ix/filament-specification/FR-322
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-453
    type: depends_on
---
# FR-110: E3 resolves a unit's header profile selections against the layer table

## Description

When spine `compile` (the FR-278 composition) compiles a complete-V1
unit, E3 SHALL resolve each of the unit's `profile <alias> = "<identity>";`
header declarations in the catalog of the family that owns the selected
definition, and refuse, with its typed code and cause, every header profile
that does not resolve (ADR-011 §2.4, amended 2026-09-26).
The `Value` family's supported identities are represented by closed typed
roles in FSL; header-selectable layer roles also define their direct layer
requirements and admitted forms. A clause profile (FR-322 roles
`temporal_profile` and `protocol_profile`) resolves against its clause
family's supported profile roles (ADR-012 §2, the `TemporalTrace` and
`ProtocolClause` families, #218), which also writes its `profile_selections`
row. These roles do not form a separately recorded definition catalog.

This is the header-selection half of `complete::resolve_source_package`'s
successor (FR-087, "`ResolvedSourcePackage` retires when both successors
exist"; ruling on QSL-229). Its model half is I1 (FR-056), which spine
`compile` already runs, and which is the one model resolution path. The
edition and each law's `DefinitionRef` are produced from those closed roles
through the emitter (ADR-011 §2.4, amended 2026-09-24).

FR-361 states what a unit that selects `filament.model.complete/v1` gains.

## Inputs

- The unit's profile selections as S2 carries them
  (`fsl_foundation::selection::AuthoredProfileSelection`: SV's span-free
  `ProfileSelection` of alias and identity, with the declaration span and
  identity-literal span).
- The closed typed roles for definitions the FSpec prose names, each resolved
  by `{authority, identity}`, including header-selectable layers (each
  layer's identity, direct requirements and admitted forms). There is no
  separately recorded identity table.
- When spine `compile` is given a `ProfileCatalogInput`
  (`fsl_replay::spine`), that input's `DefinitionCatalog`
  (`fsl_semantics::library::bundle`), read only to classify a header
  identity no layer has as an extension selection ("Extension selection").

## Outputs

- `check::resolve_profiles(profiles: &[ProfileSelection])
  -> Result<(), Vec<ProfileRefusal>>`, in layer-3 `check`, matching the closed
  typed roles. Success returns nothing. The layers the headers resolve to reach the checked graph as
  `header_layers`, which gate admitted forms ("Layer selection").
- `check::ProfileRefusal`: the profile's alias, the span of its identity
  literal, the `DefinitionRef` it selected, the required role (`root`), the
  typed `DefinitionRole::Root` it was compared with and a `ProfileCause`:
  `UnsupportedSelection` or `WrongSelectionRole`. Its `code()` and `cause()`
  give the typed refusal code and cause pair in the table below.
- `fsl_replay::spine::CompileRefusal::Profile`: the refusals and the region
  of the first, reported at spine stage `assembly`.

## Behavior

### Profile resolution

For a header profile the `Value` family resolves, E3 SHALL compare its
identity, in source order, with the closed layer roles. A header selects
a header-selectable layer (see "Layer selection"); the catalog's
qualification definitions are not selected by a header. E3
compares the header's identity, the only member a header profile carries
(FSpec shared grammar `profile = 'profile', ident, '=', string, ';'`). The
emitter writes no `profile_selections` row for the selected layer ("Lock
rows").

| Header selection | Code | Cause |
| --- | --- | --- |
| identity equals a header-selectable layer's | resolves to that layer | |
| identity equals no header-selectable layer's and is held by the `DefinitionCatalog` supplied in `ProfileCatalogInput` as an extension definition | resolves to an extension selection (FR-354), not `unknown_profile`/`unsupported-selection` | |
| identity equals no supported role, no clause family admits it, and the supplied catalog holds no extension definition of it | `unknown_profile` | `unsupported-selection` |
| identity equals one of the three integer-division law definitions' (`filament.value.integer-division.euclidean/v1`, `.floor/v1`, `.truncating/v1`) | resolves to a law selection (FR-670), not a layer | |
| identity equals a qualification definition's and no layer's | `unknown_profile` | `wrong-selection-role` |

- If any header profile refuses, E3 SHALL return every refusing profile, in
  source order, and spine `compile` SHALL produce no checked package and no
  bytes (ADR-011 §2.3, E3 row).
- An `unknown_profile` refusal SHALL retain the supplied selection and the
  required role, `root` (native-diagnostics: "retain the supplied selection
  and required role").
- The spine registers no clause family yet, so every header profile a spine
  unit declares reaches this table.
- E3 does not admit or refuse `=` and `!=`: whether an equality is admitted
  depends on its operand types, so S3 decides it after typing (Equality by
  operand family).
- A unit whose header declares no profile selects no layer. The admitted forms are those that apply without a layer, as for a unit that
  selects `filament.value.complete/v1`. This is the explicit default.
- Two header profiles that both select the same layer both resolve;
  a repeated alias is the assembler's duplicate-alias refusal (FR-091-AC-22).
- Every code and cause is one `filament.native.diagnostics/v1` lists. The
  `unsupported-selection` row gives the pair the editor's profile check
  gives for the same standing (`complete::editor::profile_refusal`).

### Extension selection

An extension is selected by a header `profile <alias> = "<identity>";`
whose identity is no header-selectable layer's and which the
`DefinitionCatalog` supplied in `ProfileCatalogInput` holds as an extension
definition (FR-354, FSpec FR-467). The selection is typed: the catalog's
`DefinitionRole` has the variant `DefinitionRole::Extension`, and a held
definition is an extension definition exactly when its role is `Extension`
(a `Definition::is_extension()`, if provided, is `role() ==
DefinitionRole::Extension`). E3 never classifies by the identity's spelling
or the definition's members, so an `Extension` definition missing a member
is selected and then refused `missing-member` by FR-354.

- E3 SHALL return the unit's extension selections, each the catalog
  definition's `DefinitionRef` `{authority, identity}`, in header source
  order; FR-354 "Definition validation" holds them.
- An identity the catalog holds under any other role, and any identity when
  no `ProfileCatalogInput` is supplied, falls to the table's remaining rows.
- Two header profiles that select one extension both resolve, and the
  extension is selected once.
- An extension selection selects no layer: it adds no admitted form to a
  `using` declaration, and a declaration whose `using` alias names it is
  admitted as for a unit that selects no layer.

### Placement

Spine `compile` SHALL run the resolution in every unit it compiles, the
unit itself and each library the S4 source resolution compiles (ADR-015
D-1), after I1 and the S4 source resolution and before the FR-091
assembler. Replay recompiles through the same spine (ADR-011 §2.1 E9), so
it applies the same resolution.

### Layer selection

Every layer of FSpec AD-003's state, value, model and timed-model hierarchy
is header-selectable (FSpec FR-453; the FSpec definition prose lists the header-selectable
layers): `filament.state.core/v1`,
`filament.state.queries/v1`, `filament.state.graph/v1`,
`filament.value.complete/v1`, `filament.model.complete/v1` and
`filament.temporal.complete/v1` (which requires `filament.model.complete/v1`;
FR-361 item 18 states what a unit that selects it gains).

- When a header profile's identity names a header-selectable layer,
  E3 SHALL resolve it to that layer.
- When a declaration's `using` alias names a header profile resolved to a
  layer, S3 SHALL admit the declaration under exactly the admitted-form set
  of that layer's `admitted_forms` definition, together with the sets of
  the layers its `requires` closure names.
- When such a declaration uses a declaration form outside that set, S3
  SHALL refuse it with `unsupported_construct`/`declaration-form` at the
  declaration's span, naming the selected layer. When it uses an expression
  form outside that set, S3 SHALL refuse it with
  `unsupported_construct`/`expression-form` at the expression's span,
  naming the selected layer. S3 never admits a form under a wider layer.
  FR-361 item 12 governs a form of the model families that a unit not
  selecting the model profile writes: it receives FR-361's refusal alone.

### Editor profile check

The editor's profile check (`complete::editor::profile_refusal`, which
`complete::parse_with_catalog`, `complete::format_document`,
`complete::analyze_document` and `complete::apply_edit_with_catalog` run)
compares each header profile identity with the `ProfileCatalog` its caller
supplies. The root crate's `complete::header_profile_catalog()` SHALL return
the production catalog: a `ProfileCatalog` built from the identities of
the layer table's layers, the one layer table E3 reads, with no
second list of layer identities, together with the three integer-division
law identities FR-670 resolves. It contains each of those identities and no
other.

- With that catalog, the editor's profile check SHALL admit a header
  profile exactly when E3 resolves it to a layer or to an integer-division
  law selection (FR-670).
- With that catalog, the editor's profile check SHALL refuse every other
  header profile with `unknown_profile`/`unsupported-selection` at the span
  of its identity literal. The editor has no catalog roles, so a
  qualification definition's identity, which E3 refuses as
  `wrong-selection-role`, also receives `unsupported-selection` there.

### Equality by operand family

FSpec's layer definitions (`state-core.md`, `state-queries.md`,
`state-graph.md` under FSpec `proposals/filament-v1/definitions/`) admit
equality by what it compares, not by the operator. For a declaration whose
`using` alias names a header profile resolved to a layer (Layer selection),
S3 SHALL classify each `=` and `!=` by its typed operand families (FR-149)
and admit it under the declaration's selected layers only as this table
states. A declaration that selects no layer is not restricted by this
section.

| Operand family | Layers that admit `=` and `!=`, first the one a refusal names |
| --- | --- |
| Boolean, integer, rational, decimal, text, enum, quantity, UUID, Timestamp (scalar) | every layer |
| `Reference<T>` and object identity | `filament.state.graph/v1`, `filament.model.complete/v1` |
| record, tuple, union, `Option<T>`, `Sequence<T>`, `Set<T>`, `Bag<T>`, `OrderedSet<T>` (whole value) | `filament.value.complete/v1`, `filament.model.complete/v1` |

- An operand type's families SHALL be the family of the type itself and of
  every type it contains at any depth: `Sequence<Reference<T>>` and a record
  with a `Reference<T>` field are both whole-value and reference. A
  reference's target type `T` is not a contained type, so `a = b` over
  `Reference<Order>` has the reference family alone, whatever `Order`'s
  fields are.
- A declaration's selected layers admit a family when the family's row names
  one of them or a layer in one of their `requires` closures, and admit an
  equality only when they admit every family of its operand type.
- When a declaration's selected layers do not admit the operand family of
  an `=` or `!=`, S3 SHALL refuse it with
  `unsupported_construct`/`expression-form` at the operator's span, naming
  the selected layer and the first layer named by the first row, in table
  order, that the selected layers do not admit.
- S3 SHALL run this check after the equality is typed. An equality whose
  typing refuses (`ill_typed`/`type-mismatch` or
  `ill_typed`/`operator-ineligible`, FR-149) SHALL report that refusal and no
  layer refusal.
- An equality nested inside another form SHALL be classified by its own
  operands: `present(o)` admits under `filament.state.core/v1` while `o = p`
  over `Option<T>` operands does not.

### Model selections

E3 SHALL resolve each `model` declaration only against the domain package
I1 admitted for it (FR-056; ADR-011 §2.4). A declaration naming no supplied
package refuses at I1 with FR-056's cause (FR-056-AC-2, FR-056-AC-7). A
`model` declaration carries no clause beyond its identity; any other clause refuses at parse (`invalid_syntax`). Code that still parses `version ... digest ...` on a `model` line is CODE-LANE QSL-1260 (PR #1852, draft); this Test goes red on current code until #1852 lands.
The emitter records each admitted package by its `model_root` node only
(FSpec #510); the package has no model selection row.

### Emitted profile selections and law definitions

The emitter SHALL write `profile_selections` empty for a package whose
declarations are all `Value`-family: FR-322 fills it with clause profile
rows (`temporal_profile`, `protocol_profile`).

The emitter writes no `profile_selections` row for a selected layer or
extension. A law's `definition` is the `DefinitionRef` `{authority,
identity}` of the FSpec definition prose for that role, from the layer
table (FR-093).

### Lock rows

The emitter SHALL write the lock's `edition` as the catalog's edition and
its `definition_selections` as these rows, each `{authority, identity}`,
each once, in this order:

1. the closed rows, in the lock's row order: the header-selected layers and every layer their
   `requires` closure names; the qualification-catalog rows FSpec FR-001
   selects for those layers (the `always` rows for a unit that selects no
   layer), the edition excepted; and the complete-model and
   complete-temporal lock rows when those layers are in the closure
   (FR-361-AC-8);
2. the laws: each law definition the bodies name that is not already a row;
3. the extensions: one row per extension definition the unit selects
   ("Extension selection"), ascending by `(authority, identity)`.

The accounting definition is identified solely by the package's root
`accounting_identity` (FR-096). The closed qualification role catalog
does not select accounting.

An extension's row appears only in `definition_selections`: the emitter
adds no `required_features` entry and no `profile_selections` row for it.

### Reading definition selections against a catalog

Every row of a package's `definition_selections`, closed row, law row or
extension row, names a definition the selected `DefinitionCatalog` defines.
A consumer that holds that catalog (the definition closure of FR-111 at
compile, the replay request of FR-071, and a run or analyze request over a
package) SHALL refuse a package with a row the catalog does not define before
any item, step or run: `unknown_profile`/`unsupported-selection` at
`/lock/definition_selections/{i}`, retaining the row's `authority`,
`identity` and index, and producing no result. A row whose identity the
catalog defines only under another authority is the same refusal. A row whose
definition the catalog holds with a role the row cannot take (a law identity
in the position of a layer, or the reverse) refuses
`unknown_profile`/`wrong-selection-role` at the same pointer. The first
failing row in `definition_selections` order decides the refusal. The strict
checked-package reader (FR-531) holds no catalog: it admits the bytes by
structure alone and states nothing about a row's identity, so this refusal
belongs to the consumer that holds the catalog and never to the reader.

## Constraints

| ID | Constraint | Type | Validation |
| --- | --- | --- | --- |
| FR-110-CON-1 | The resolution's one source input is the unit's profile selections. It reads the layer table, which names each layer's admitted-form set and `requires` edges (ADR-011 §2.4: the package selections derive from the source and the FSL build), and, for the extension row only, the role of the supplied `ProfileCatalogInput`'s catalog definitions. FSL's Rust layer table is the machine form of FSpec's prose admitted-form sets; FSL adds no form of its own. | Design | Inspection |

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-110-AC-1 | A unit whose one header profile names `filament.value.complete/v1` compiles through spine `compile`. Its emitted package has empty `profile_selections`. | Test (TC-490) |
| FR-110-AC-2 | The same unit with the profile identity `test:unknown-profile` refuses `unknown_profile`/`unsupported-selection` at the span of the identity literal, naming alias `v`, the selection and required role `root`, and produces no package. | Test (TC-490) |
| FR-110-AC-3 | The same unit with the header profile set to the `ieee_profile` row's identity refuses `unknown_profile`/`wrong-selection-role`, retaining the selection and required role `root`. The `edition` row's identity (`ix:native`) refuses the same way. | Test (TC-490) |
| FR-110-AC-5 | A unit whose header `profile` declaration holds any token after its identity string and before its terminator refuses as a syntax error at that token, before E3, and produces no package. The tested production is `profile = 'profile', ident, '=', string, ';'` in FSpec's `proposals/filament-v1/shared-grammar.md`. | Test (TC-490) |
| FR-110-AC-6 | A unit with three header profiles, the `root` selection under alias `v`, the `ieee_profile` row's identity under `w` and an `unsupported-selection` selection under `x`, refuses with exactly two refusals, `w`'s then `x`'s, and no package. A unit with the `root` selection under two aliases compiles. | Test (TC-490) |
| FR-110-AC-7 | For each of `filament.state.core/v1`, `filament.state.queries/v1`, `filament.state.graph/v1`, `filament.value.complete/v1`, `filament.model.complete/v1` and `filament.temporal.complete/v1`, a unit whose one header profile names that layer and whose declarations use only its admitted forms compiles. | Test (TC-490) |
| FR-110-AC-8 | A unit whose header profile names `filament.state.core/v1` and whose declaration calls a named predicate refuses `unsupported_construct`/`expression-form` at the call's span naming `filament.state.core/v1`; a unit naming `filament.state.core/v1` that declares a named predicate refuses `unsupported_construct`/`declaration-form` at the declaration's span; both units naming `filament.state.queries/v1` compile. | Test (TC-490) |
| FR-110-AC-9 | **RETIRED (no layer-table comparison).** FSL no longer compares its layer table with FSpec's definition files; the catalog's behavior is asserted by FR-110-AC-1 to AC-8 and AC-10 to AC-13. This is already retired and remains migration history, not an FSL implementation obligation. | Test (TC-490), retired |
| FR-110-AC-10 | Under `filament.state.core/v1`, `x = y` over `Int[0, 9]`, over `Boolean` and over an enum compiles. Under `filament.state.core/v1` and under `filament.state.queries/v1`, each of a whole-record equality `r = q` (a record whose fields are `Int[0, 9]` and `Boolean`), a sequence equality `s = t` (over `Sequence<Int[0, 9]>`), an option equality `o = p` (over `Option<Int[0, 9]>`) and a reference equality `a = b` (over `Reference<Order>`) refuses `unsupported_construct`/`expression-form` at the operator's span, naming the selected layer and, in order, `filament.value.complete/v1`, `filament.value.complete/v1`, `filament.value.complete/v1` and `filament.state.graph/v1`. Under `filament.state.graph/v1`, `a = b` compiles and `r != q` refuses naming `filament.value.complete/v1`. Under `filament.value.complete/v1`, `r = q`, `s = t` and `o = p` compile and `a = b` refuses naming `filament.state.graph/v1`; under `filament.model.complete/v1`, all four compile. Under `filament.state.core/v1`, `r = 1` with `r` a record refuses `ill_typed`/`type-mismatch` and no layer refusal. | Test (TC-490) |
| FR-110-AC-11 | In a unit with no header profile, `r = q` over records and `x = y` over `Int[0, 9]` compile. Under `filament.value.complete/v1`, `s = t` over `Sequence<Reference<Order>>` and `r = q` over a record with a `Reference<Order>` field each refuse `unsupported_construct`/`expression-form` at the operator naming `filament.state.graph/v1`; under `filament.state.graph/v1` the same two refuse naming `filament.value.complete/v1`; under `filament.model.complete/v1` both compile. | Test (TC-490) |
| FR-110-AC-12 | `complete::header_profile_catalog()` contains each identity of the layer table's layers and each of the three integer-division law identities (FR-670), and contains neither `test:unknown-profile` nor the identity of any other qualification definition. For each of the six layers, `complete::parse_with_catalog` over a unit whose one header profile names the layer, with that catalog, adds no `unknown_profile` diagnostic. The same call over the unit with the identity `test:unknown-profile` reports `unknown_profile`/`unsupported-selection` at the identity literal's span, the pair FR-110-AC-2 gives; over the unit whose header profile names the `ieee_profile` row's identity, which E3 refuses `wrong-selection-role` (FR-110-AC-3), it reports `unknown_profile`/`unsupported-selection` at the identity literal's span. | Test (TC-490) |
| FR-110-AC-13 | A unit whose one header profile names `filament.temporal.complete/v1` resolves to that layer as a header-selectable layer, with no new refusal code; `complete::header_profile_catalog()` contains the identity, and `complete::parse_with_catalog` over the unit adds no `unknown_profile` diagnostic. A declaration whose `using` alias names the layer is admitted under the layer's and its `requires` closure's admitted forms, and an equality `r = q` over records, `a = b` over `Reference<Order>` and `s = t` over sequences compile under it. | Test (TC-490) |
| FR-110-AC-14 | A unit with the `root` profile `v` and a second header profile `r` naming `ext.retention`, an identity no layer has, compiled with a `ProfileCatalogInput` whose `DefinitionCatalog` holds `agent-ix`/`ext.retention` as a `DefinitionRole::Extension` definition, resolves `r` to the extension selection `{agent-ix, ext.retention}` and reports no `unknown_profile` refusal; the same unit with a catalog that does not hold the identity, and with one that holds it under another role, each refuse `unknown_profile`/`unsupported-selection` at the identity literal's span, as FR-110-AC-2. | Test (TC-490) |
| FR-110-AC-15 | The AC-14 unit's emitted lock has `definition_selections` whose last row is `{agent-ix, ext.retention}`, after every closed row and law row; a unit selecting `agent-ix`/`ext.b` and then `agent-ix`/`ext.a` ends `definition_selections` with `ext.a` then `ext.b`; no extension identity appears in `required_features` or `profile_selections`. | Test (TC-490) |
| FR-110-AC-16 | A unit whose body divides with `div` under the floor law selection (FR-670) emits a package whose `definition_selections` holds the law row `{authority, filament.value.integer-division.floor/v1}`. In a copy of those bytes, change that row's identity to `filament.value.integer-division.ceiling/v1` and change the corresponding `operation.laws[].definition` pair to the same `{authority, identity}`. The catalog-free strict package reader admits this structurally consistent package without resolving the opaque pair and reconstructs the row with exactly those authority and identity strings; it refuses a lock-row-only change whose selection no longer matches the operation law. A checked-package request whose reader holds the unit's `DefinitionCatalog` applies that catalog: changing only the lock row to the uncatalogued ceiling identity refuses `unknown_profile`/`unsupported-selection` at `/lock/definition_selections/{i}`; changing both the row and law to ceiling refuses `invalid_package`/`operation-law-mismatch` at that law's `definition`, as required by filament-contract-ir FR-038-AC-56. The catalog-bound replay, run and analyze requests admit the unchanged floor package. The same catalog-bound requests refuse a changed authority that has no catalog definition, an identity absent from FR-110-AC-14's extension catalog, or a layer identity in a law row (`unknown_profile`/`wrong-selection-role`); with two defective rows the refusal names the first in `definition_selections` order. | Test (TC-3217) |
| FR-110-AC-17 | The closed qualification role catalog has no `accounting` role and no definition identity in the `filament.value.accounting/` namespace. | Test |

## Dependencies

- [ADR-011](../decisions/ADR-011-stage-dag-and-dependency-architecture.md)
  §2.1 (E3 row), §2.3 (E3 refusals), §2.4 (package selections, amended
  2026-09-24 and 2026-09-26), §5 (spine `compile`).
- [FR-087](FR-087-typestate-and-cross-package-node-key.md), whose AC-7 and
  CON-4 retire `ResolvedSourcePackage` once this requirement and the
  dependency half exist.
- [FR-056](FR-056-admit-domain-package-model-declarations.md), I1: the
  model half.
- [FR-091](FR-091-produce-value-forms-and-assemble-package-declarations.md),
  whose assembler resolves each `using` alias to a header profile
  (FR-091-AC-22) after this resolution.
- The FSpec definition prose (the catalog definitions and the
  header-selectable layers), `native-diagnostics.md`
  (the codes and causes) and FR-322 (the package members).
- FSpec FR-453 and FSpec FR-001 (header selection of each layer and its
  restricted admission).

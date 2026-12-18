---
id: TC-490
title: "E3 resolves header profile selections against the layer table"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-110
    type: verifies
---
# TC-490: E3 resolves header profile selections against the layer table

## Description

Verify that spine `compile` admits a header profile only when its identity
is a header-selectable layer's, refuses every other header profile
with its catalogued code and cause, and restricts each declaration to its
selected layer's forms. Scope: FR-110-AC-1 to FR-110-AC-3 and FR-110-AC-5
to FR-110-AC-15.

This catches a resolver that accepts any catalog row as a profile, a parser
that still accepts a header `version` or `digest`, and a resolver that stops
at the first refusing profile.

## Test Procedure

Every unit starts with `language "ix:native" edition "1-draft";`, then its
header profiles, each `profile <alias> = "<identity>";`, then
`function f using v(): Boolean pure { true }`. `R` is
the layer table's root definition identity; the test reads it from the
table, never from a literal.

1. Compile the unit whose one profile is `v` with `R`'s identity. Read the
   emitted package.
2. Compile it with the identity `test:unknown-profile`.
3. Compile it with the `ieee_profile` definition's identity, then with the
   `edition` definition's.
4. Compile it with one further token, the word `version`, after the
   profile's identity string and before its `;`.
5. Compile a unit with profiles `v` (`R`'s identity), `w` (the
   `ieee_profile` definition's identity) and `x` (`test:unknown-profile`). Then
   compile a unit with profiles `v` and `u`, both `R`'s identity.
6. Compile six units, each with one profile `v` naming, in turn,
   `filament.state.core/v1`, `filament.state.queries/v1`,
   `filament.state.graph/v1`, `filament.value.complete/v1`,
   `filament.model.complete/v1` and `filament.temporal.complete/v1`; each unit's
   declaration uses only forms admitted by that profile.
7. Compile a unit whose profile `v` names `filament.state.core/v1` and whose
   declaration calls a named predicate, then one that declares a named
   predicate; then both units with `v` naming `filament.state.queries/v1`.

8. (Retired with FR-110-AC-9: no layer-table comparison.)
9. For each layer FR-110-AC-10 names, compile a unit whose profile `v`
   names the layer and whose declaration holds one equality of each
   FR-110-AC-10 operand family, then the `r = 1` unit under
   `filament.state.core/v1`.
10. Compile a unit with no header profile holding `r = q` over records and
    `x = y` over `Int[0, 9]`; then, under `filament.value.complete/v1`,
    `filament.state.graph/v1` and `filament.model.complete/v1`, a unit holding
    `s = t` over `Sequence<Reference<Order>>` and `r = q` over a record with
    a `Reference<Order>` field (FR-110-AC-11).
11. Build `complete::header_profile_catalog()`. Call `contains` with each
    identity of the layer table's layers, with
    `test:unknown-profile` and with each qualification definition's
    identity. For each layer step 6 names, run `complete::parse_with_catalog`
    with that catalog over the unit whose one profile `v` names the layer;
    then over the unit with `test:unknown-profile`, and over the unit with
    the `ieee_profile` definition's identity (FR-110-AC-12).

12. Compile a unit whose profile `v` names `filament.temporal.complete/v1` and
    whose declarations hold one equality of each FR-110-AC-10 operand
    family (FR-110-AC-13).

13. Build a `DefinitionCatalog` holding `agent-ix`/`ext.retention` as a
    `DefinitionRole::Extension` definition with TC-882's grammar and
    typed-node schemas. Compile, with a `ProfileCatalogInput` over that
    catalog, the unit with profiles `v` (`R`'s identity) and `r` naming
    `ext.retention`; then the
    same unit over a catalog that does not hold `ext.retention`, and over
    one that holds it under `DefinitionRole::Source` (FR-110-AC-14).
14. Read step 13's first emitted lock. Then compile, over a catalog holding
    both, a unit with profile `v` (`R`'s identity) and profiles selecting
    `agent-ix`/`ext.b` and then `agent-ix`/`ext.a`, and read its lock (FR-110-AC-15).

Tag the test `#[trace("FR-110-AC-1", …, "FR-110-AC-15", "TC-490")]` over the
criteria each step backs.

## Expected Results

- Step 1 compiles. `profile_selections` carries only the required `execution_accounting` row.
- Step 2 refuses `unknown_profile`/`unsupported-selection` at the identity
  literal's span, naming `v`, the selection and required role `root`. No
  package.
- Step 3 refuses `unknown_profile`/`wrong-selection-role` twice, once per
  compile, each retaining the selection and required role `root`.
- Step 4 refuses as a syntax error at the token after the identity string,
  before E3, with no package.
- Step 5's first unit refuses with exactly two refusals, `w`'s then `x`'s,
  and no package. Its second unit compiles.
- Step 6: all six units compile.
- Step 7: the call refuses `unsupported_construct`/`expression-form` at the
  call's span and the predicate declaration refuses
  `unsupported_construct`/`declaration-form` at the declaration's span,
  each naming `filament.state.core/v1`, with no package; both
  `filament.state.queries/v1` units compile.
- Step 8: retired.
- Step 9: each equality compiles or refuses `unsupported_construct`/`expression-form` at the operator's span, naming the selected layer and the admitting layer, as FR-110-AC-10 lists; `r = 1` refuses `ill_typed`/`type-mismatch` with no layer refusal (FR-110-AC-10).
- Step 10: the no-profile unit compiles; each nested-reference equality refuses `unsupported_construct`/`expression-form` naming `filament.state.graph/v1` under value.complete and `filament.value.complete/v1` under state.graph, and compiles under model.complete (FR-110-AC-11).
- Step 11: `contains` is true for each layer identity and false for `test:unknown-profile` and every qualification definition identity; each layer unit carries no `unknown_profile` diagnostic; the `test:unknown-profile` unit and the `ieee_profile` unit each carry `unknown_profile`/`unsupported-selection` at the identity literal's span (FR-110-AC-12).
- Step 12: the unit compiles; every equality compiles (FR-110-AC-13).
- Step 13: the first compile resolves `r` to the extension selection
  `{agent-ix, ext.retention}` with no `unknown_profile` refusal; the other
  two each refuse `unknown_profile`/`unsupported-selection` at the identity
  literal's span (FR-110-AC-14).
- Step 14: the last `definition_selections` row is
  `{agent-ix, ext.retention}`, after every closed row and law row; the
  two-extension lock ends `ext.a` then `ext.b`; neither lock holds an
  extension identity in `required_features` or `profile_selections`
  (FR-110-AC-15).

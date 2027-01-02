---
id: FR-099
title: "Compile a complete-V1 unit against supplied libraries"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-014
    type: implements
  - target: ix://agent-ix/filament-spec-language/US-005
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-015
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-087
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-027
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-098
    type: traces_to
  - target: ix://agent-ix/filament-specification/FR-307
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-322
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-146
    type: depends_on
---
# FR-099: Compile a complete-V1 unit against supplied libraries

## Description

When a complete-V1 unit declares an `import`, spine `compile`
(the FR-278 composition) SHALL resolve it against the dependency
input its caller supplies, compile each imported library from its source
through S1 to S4, bind each import to the library's recompiled
dependency selection (its identity), type every use of an imported name from the library's checked
graph, and emit the importing package with the library closure and its
cross-package references (ADR-015 D-1, D-2, D-3, D-5; FSpec FR-307, FR-322).

## Inputs

- The unit's source (FR-001 `SourceIdentity`, path, bytes), FR-056's
  package input and the stage limits, as today.
- The dependency input: supplied libraries, each `{identity, source}`,
  where `identity` is a non-empty library identity string and `source` a
  source unit with its two FR-001 labels (authority and identity), path and bytes. At most one
  library per identity.
- The optional **refinement internals** input (FSpec FR-375, FR-432): one JSON
  value for the unit, and one optional JSON value on each supplied library
  (`{identity, source, refinement_internals}`). Each value is the array of
  `{"refinement", "internal"}` objects that FR-147 describes, naming only
  refinements declared in the source it is supplied with. An absent value is
  the empty list.

## Outputs

- A checked package carrying the resolved
  closure as FR-322 `dependency_selections`, and whose nodes reference
  imported declarations by `dependency_reference`; or a refusal with no
  package.

## Behavior

- An import SHALL be `import "L" [as a];`: it names its library by identity
  alone. S1 SHALL refuse a `version` token after the identity
  string as a syntax error. The library is selected by identity, and the
  package records the selection the resolution recompiles (ADR-013 O-02).
- A library identity SHALL be any non-empty string, compared and ordered by
  its UTF-8 bytes, with no segment structure (`LibraryName`).
- The dependency input SHALL refuse a second library supplied under an
  identity it already holds, or a library whose source has the authority
  and identity of the unit's or another library's source, with
  `invalid_package`/`conflicting-definition` naming both, and an empty
  identity with `invalid_identifier`.
- The compile input SHALL carry each `refinement_internals` value to S3 as
  supplied, a JSON value that the input builder neither parses nor checks:
  a `null`, an object or an array of the wrong shape is carried as it is,
  because every defect of the value, including its shape, is S3's (FR-147)
  and is located by an RFC 6901 pointer into the value.
- The input builder SHALL NOT refuse a refinement internals value.
- The compile SHALL refuse a defect in a supplied library's value for the
  whole compilation, the unit included, whether or not the unit imports the
  library (FSpec FR-375, FR-375-AC-12; FR-147-AC-10). This holds for every
  defect, including a `refinement` that names no refinement of the library.
- The S4 source resolution owns the refusal for a library no import reaches.
  For each supplied library that no import reaches and for which a
  refinement internals value was supplied, it SHALL compile the library's
  source through S1 to S3, charged as a library compile to
  `DependencyLimits`, solely to resolve that value by FR-147; it SHALL
  discard the result and record neither the library nor a selection. Only
  the refusals of the supplied value refuse the compilation here; the
  library's other source defects do not. The library's own imports resolve
  through the same supplied-libraries set as for a reached library. The
  value's refusals are reported as for any library: `CompileRefusal::Dependency`
  with the library's `LibraryName` as the path, located by (that library's
  value, pointer). A library compiled for an import resolves its own value in
  its own S3, the same way.
- The emitter SHALL write the package member `refinement_internals` that FSpec
  FR-322 defines (FR-322-AC-77) from the resolved list of the package being
  emitted alone, in FR-322's canonical order: the unit's package holds only the
  unit's own list, and each library's package holds that library's own list,
  since entries are keyed by refinement name and FSpec FR-323 and FR-307 give
  each package its own value. The emitter SHALL omit
  the member when every list is empty, never writing `[]` or `null`. The replay
  request copies the member from the package (FSpec FR-323).
- Each library's value SHALL be the value of that library's own refinements
  only; the unit's value SHALL NOT be applied to a library's refinements nor
  a library's to the unit's.
- A replay SHALL build the same input from the request's package reference:
  the value at `/package/lock/refinement_internals` for the proved package and at
  `/dependencies/<n>/refinement_internals` for the `n`th dependency
  entry (zero-based), as FSpec FR-375 locates them. A replay request that
  omits a non-empty value recompiles with the empty list and so fails the
  package identity check, because the list is part of the refinement node
  (FSpec FR-375).
- The S4 source resolution, which runs between S2 and E3, SHALL report its
  own refusals at stage `intake`.
- The resolution SHALL apply ADR-015 D-1's steps to each import, depth
  first in source order, in D-1's order: cycle, reuse, selection, compile,
  view.
- When an import in the unit's closure names the unit's own package name
  (the compile's `package_name`, FR-091), or a library whose compile is in
  progress, the resolution SHALL refuse `invalid_package`/`definition-cycle`
  naming the identity path. A cycle through the unit's own name has that name
  at both ends of the path, and is refused whether or not a library is supplied
  under that name and whatever such a library declares (FSpec FR-307).
- When an import names an identity that an earlier import in the closure
  named, the resolution SHALL reuse that
  import's library once its compile has completed.
- The resolution SHALL select the library supplied under the import's
  identity, refusing `missing_import`/`missing-selection` at the import's
  identity string when none is.
- The resolution SHALL compile each selected library's source through S1 to
  S4 against the same dependency input, package input and stage limits, once
  per library within one compile, each charged the full stage limits as
  its own unit.
- The resolution SHALL check the import graph's structural sizes against
  `DependencyLimits`, whose members are caller-configurable resource limits
  with published defaults: `libraries`, a node count of the library compiles
  in the closure (default 4096, setting `dependency.libraries`);
  `import_edges`, an edge count of the imports resolved across the closure
  (default 16384, setting `dependency.import_edges`); and `source_bytes`,
  the summed input bytes of the library sources compiled (default 16777216,
  setting `dependency.source_bytes`). When a charge would exceed one of
  them, the resolution SHALL refuse `stage_limit_exceeded` at stage
  `intake`, at the import whose resolution made the charge, naming the
  limit kind, the configured bound, the count the charge would have reached
  and the setting (FR-255). A dependency chain of any length within these
  limits resolves (ADR-030 D-1).
- The top-level compile SHALL report the dependency-input and cycle
  refusals unwrapped wherever in the closure they arise, the cycle at the
  identity string of the import that closes it. It SHALL likewise report a
  reached limit unwrapped, as a `LimitExceeded` (FR-277) located at the
  import that charged it, with no library path.
- The compile SHALL wrap every other refusal raised while resolving or
  compiling a library as `CompileRefusal::Dependency { path, refusal }`,
  carrying the library's own stage and a region in the library's source.
- The resolution SHALL recompile each library by emitting its
  checked package and bind its identity as the library's selection.
- The resolution SHALL read each library's emitted bytes through the I2
  reader, for that one selection, into its `ImportView` (ADR-011 §4).
- E3 SHALL resolve `a::Name` through the import's `ImportView` (FR-087-AC-13)
  and SHALL type the use from the library's `CheckedGraph`, finding the
  declaration by lookup of the resolved `WireNodeId` among that graph's keys
  and never by minting a `NodeKey`. E3 SHALL check a call `l::f(x)`'s
  arguments against `f`'s checked parameter types and SHALL give the call
  `f`'s checked result type. E3 SHALL refuse `ill_typed`/`operator-ineligible`
  at a use of an imported name other than as a callee, or that names a
  declaration other than a function, or a function one of whose nodes in
  the transitive closure of its signature type nodes' `dependencies`
  carries an FR-322 `declaration` or a `ModelOwner`.
- E3 SHALL check each argument of an imported call `l::f(x)` against `f`'s
  checked parameter type with the conversions and FSpec FR-146 obligations
  of a call of a local function with `f`'s signature, and SHALL discharge
  each obligation from the importing unit's own facts. E3 SHALL NOT re-check
  `f`'s body obligations, which the library's own compile discharged
  (ADR-015 D-5).
- The lowering SHALL write into the importing graph exactly the type nodes
  its own nodes reference, and no other node of an imported signature.
- E4 SHALL link each import's checked library package through
  `CheckedPackage::link_with` (FR-087-AC-14). A supplied library no import
  reaches and for which no refinement internals value was supplied SHALL be
  neither compiled nor recorded.
- The lowering SHALL write a reference to an imported declaration as the
  FR-322 `dependency_reference` term `{package, node}` (the view's
  package reference and the declaration's `WireNodeId`) in the node body and in
  its node-identity preimage, and SHALL NOT list it in the node's
  `dependencies`.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-099-AC-1 | A unit declaring `import "test/geometry" as g;`, and referencing nothing of it, compiled with `test/geometry` supplied from source, emits a package that holds the one `DependencySelection` naming `test/geometry`, and FSL's I2 read admits it. The same unit with `test/geometry` and an unimported `test/other` supplied emits identical bytes. | Test (TC-446) |
| FR-099-AC-2 | `import "test/geometry" as g;` and `import "test/geometry";` each admit and name `test/geometry` by identity alone. An import with `version "1"` after the identity string refuses at S1 as a syntax error and records no selection. The same import compiled against `test/geometry` supplied from a source whose one declaration is changed compiles, and the package's selection names `test/geometry`. | Test (TC-446) |
| FR-099-AC-3 | With no library supplied as `test/geometry` the import refuses `missing_import`/`missing-selection` at the import's identity string, stage `intake`; with two libraries supplied as `test/geometry`, or a library whose source has the unit's authority and identity, the dependency input refuses `invalid_package`/`conflicting-definition` naming both; with an empty identity it refuses `invalid_identifier`; with `test/a` and `test/b` supplied, each importing the other, the compile refuses `invalid_package`/`definition-cycle`, unwrapped, naming both identities, at `test/b`'s import of `test/a`; with `test/a` importing a `test/missing` no library supplies, the compile refuses `CompileRefusal::Dependency` with path `[test/a]` carrying `missing_import`/`missing-selection` in `test/a`'s source. None yields a package. | Test (TC-446) |
| FR-099-AC-4 | `LibraryName` admits `test/geometry`, `a.b` and `L` and refuses only the empty string; two supplied libraries `test/b` and `test/a` import in either order into a closure listed `test/a` then `test/b`. | Test (TC-446) |
| FR-099-AC-5 | With `test/geometry` exporting `function f using v(x: Int[0, 9]): Boolean pure { x < 5 }`, a unit importing it `as g` checks `function p using v(y: Int[0, 9]): Boolean pure { g::f(y) }`, and `g::f(true)` refuses `ill_typed` at the argument. The emitted `p` body is a `filament.op.function.call` application whose callee is `{term: "dependency_reference", package: <test/geometry's package reference>, node: <f's node id>}`, whose `result_type` is the Boolean type node, and whose node `dependencies` do not list `f`; `g::f(3)` emits the `Int[0, 9]` type node typing the conversion of `3` to `f`'s parameter, as a call of a local function does. With `test/geometry` also declaring a record `R`, a call `g::mk(y)` of a function returning `R`, a call of a function over `Set<R>`, a call of a function over a tuple holding `R`, a call of a function over `Reference<M::T>` for a model type `M::T`, and a use `g::R`, each refuses `ill_typed`/`operator-ineligible` at the use. | Test (TC-446) |
| FR-099-AC-6 | **RETIRED (no content-addressed ids).** Node ids and the package reference are structural (owner, declaration path, role, ordinal), so a body change to a supplied library does not change them. | Test (TC-446), retired |
| FR-099-AC-7 | A unit importing `test/a`, which imports `test/b`, which imports `test/c`, compiled with `dependency.libraries` at 2, refuses `stage_limit_exceeded` at stage `intake` at `test/b`'s import of `test/c`, with limit kind node count, bound 2, actual 3 and setting `dependency.libraries`, and no package; with `dependency.libraries` at 3 it compiles. The same unit with `dependency.import_edges` at 2 refuses naming edge count, bound 2, actual 3 and setting `dependency.import_edges`; with `dependency.source_bytes` one byte below the three libraries' summed source bytes it refuses naming input bytes and setting `dependency.source_bytes`. A chain of 200 libraries, each importing the next, compiles at the default limits. | Test (TC-446) |
| FR-099-AC-8 | With `test/geometry` exporting `function f using v(x: Int[0, 9]): Boolean pure { x < 5 }` and the importing unit also declaring a local `function f2 using v(x: Int[0, 9]): Boolean pure { x < 5 }`, each call `g::f(e)` receives the same verdict, refusal code, cause and locus as `f2(e)` in the same body, for `e` each of `y` with `y: Int[0, 9]`, `3`, `12`, `y` with `y: Int[0, 20]`, and `y` with `y: Int[0, 20]` under `if y <= 9`. With `f`'s body changed to `(10 div x) < 5`, whose divisor `x` may be zero, the compile refuses `CompileRefusal::Dependency` with path `[test/geometry]` carrying `undefined_expression`/`unproved-nonzero` in the library's source, and raises no refusal at the call site. | Test (TC-894) |
| FR-099-AC-9 | A compile given `refinement_internals` `[{"refinement": "CasTwice", "internal": ["Spec::Twice::finish"]}]` for the unit and none for any library hands S3 that value unchanged and the empty list for every library refinement, and writes the package member `refinement_internals` with that list; the same compile with no value writes no such member, and a value `[]` writes none either. With the value `null`, `{}` or `7` the input builder does not refuse it and S3 reports `invalid_model_binding`/`malformed-declaration` at the root pointer (the empty string) of the unit's value (FR-147-AC-6). A defect in the value of a supplied library, a shape defect or a `refinement` naming a refinement the library does not declare, refuses the compilation, the unit included, located at (that library's value, pointer) whether or not the unit imports the library, and for a library no import reaches the refusal is the resolution's, wrapped as `CompileRefusal::Dependency` with that library's identity as the path. A library no import reaches with no value is neither compiled nor recorded. | Test (TC-446) |
| FR-099-AC-10 | A unit compiled under `package_name` `R` that imports `R`, and one that imports `test/a` whose source imports `R`, each refuses `invalid_package`/`definition-cycle`, unwrapped, at stage `intake`, at the identity string of the import naming `R`, with identity path `R`, `R` and `R`, `test/a`, `R` respectively, and yields no package: with no library supplied as `R`, with one supplied as `R` from another source identity declaring what the unit declares, and with one supplied as `R` from a source identity different from the unit's that differs. Each supplied library's source identity differs from the unit's, so the AC-3 `conflicting-definition` does not apply. | Test (TC-446) |

## Dependencies

- ADR-015 D-1 to D-3 and D-5; ADR-011 §2.1 E3 and E4, §4; ADR-013 O-02,
  O-04, O-18.
- [FR-087](FR-087-typestate-and-cross-package-node-key.md): `ImportView`
  (`ImportView::of`) and E3 name resolution (AC-13), and the E4 link step
  with dependencies (AC-14).
- [FR-027](FR-027-export-compiled-native-package.md): the CLI supplies the
  dependency input in native-compile/1's `libraries`.
- FSpec FR-307 (import binding, supplied libraries, diamond and cycle
  rules), FR-322 (`dependency_selections`, `dependency_reference`,
  FR-322-AC-36).
- [FR-255](FR-255-name-the-setting-that-raises-a-reached-limit.md): the
  `dependency.*` settings and the limit outcome's fields.
- IR's v2 reader admits the `dependency_reference` term for the emitted
  package of AC-5 and AC-6 to read back through IR.

## References

- Linear QSL-264 (AC-8: call-site preconditions of an imported function).

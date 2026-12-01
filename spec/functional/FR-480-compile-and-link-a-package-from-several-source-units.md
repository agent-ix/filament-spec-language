---
id: FR-480
title: "Compile and link one checked package from several source units"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-012
    type: implements
  - target: ix://agent-ix/filament-spec-language/US-014
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-033
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-091
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-096
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-098
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-110
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-278
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-302
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-362
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-142
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-151
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-322
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-323
    type: depends_on
---
# FR-480: Compile and link one checked package from several source units

## Description

FSL SHALL compile one checked package from an ordered, non-empty list of
complete-V1 source units, the package's **unit list**. FSpec FR-151 defines
the linked-source-unit language rules; FSpec FR-322 defines the corresponding
package representation. This requirement specifies FSL's compile order,
cross-unit stage behavior, source ownership and emitted package obligations.
Each unit is read once and parsed once with the one grammar (ADR-033,
FR-362). A unit list of one source is the one-unit compile every other
requirement describes.

## Use case

An author splits a specification into a file of types and operations and a
file of their contracts. Both files compile into one checked package, a
contract in the second file names the first file's operation by name, and
the package means the same whichever order the two files are listed in.

## Inputs

- The unit list: one `Source` per unit (authority and identity, FR-001, with the
  exact bytes), in **request
  order**, the order in which the caller lists them.
- The domain package documents and dependency input (FR-099) the units'
  selections need, as for one unit.
- FR-278's library operations take the unit list as follows: `parse` runs
  once per unit and returns that unit's `ParsedSource`; `select` takes the
  model selections of every unit; `check` takes every unit's
  `ParsedSource`, in request order, with the `AdmittedModels` and dependency
  input. FR-027's native-compile/1 `1-draft` request names
  the unit list as its `program`: one source selection, or a non-empty array
  of source selections in request order (FR-027 states the command's
  edition, intake and refusal rules for each unit).

## Outputs

- One `CheckedPackage` whose `filament.checked-package/v2` `sources` list every
  unit, with one checked unit (FR-362) per source unit.
- On refusal: one refusal with the stage, code, cause and locus this
  requirement or the one-unit rules give. Every locus names its unit's
  `RawSourceRef` (FR-096). No partial package is produced.

## Behavior

### The unit list

- The compiler SHALL refuse an empty unit list with
  `invalid_package`/`invalid-value`, and two units with one (authority,
  identity) with `invalid_package`/`conflicting-definition`, naming both
  list positions. Both refusals happen before any unit is parsed.
- The compiler SHALL parse each unit once through S1 and S2 under that
  unit's own FR-001 labels and limits, in request order. A unit's S1 or S2
  refusal refuses the package, and the first such refusal in request order
  is reported.
- **Source order** is request order, then the byte offset within a unit. It
  is FSpec FR-142's source order. It orders refusal reports, FR-091's "in
  source order" lists and FR-142's turn list. It never orders the admitted
  package: see "Ownership, identity and emission".

### Headers

- Every unit SHALL declare the same `language` and `edition`, and the same
  profile selections, as definition identities in the same order. A unit
  whose header differs from the first unit's SHALL be refused with
  `invalid_package`/`conflicting-definition` at that unit's header, naming
  both headers. Profile aliases are local to their unit, so two units may
  spell one profile's alias differently.
- This check runs in the spine compile (FR-278's `check` over the unit
  list), after every unit has parsed. Through FR-027's command, the per-unit
  edition check of FR-027 runs first, before any unit reaches the spine, so a
  command request that mixes `1-draft` and `0-draft` units refuses
  `unknown_edition` there and never reaches this check.
- FR-110's layer table resolution is therefore one for the package: each unit gives
  the same layers.

### Selections and imports

- A `model` or `import` alias SHALL resolve only within the unit that
  declares it (FSpec FR-151-AC-16). Two units may bind one alias to two
  model identities, or two aliases to one identity, and alias uniqueness
  applies within each unit.
- A domain package that one unit, or two units, select under several
  aliases SHALL be projected once, under the first alias in canonical unit
  and source order that selects its identity: its object, record, tuple,
  variant and scalar types, its operation table, relationships, populations,
  operation-effect rows and `model_root` contribute once. Each further alias
  `N` SHALL name every type the first alias `M` names, `N::T` for each
  `M::T`, in every position `M::T` is written (a type form, a state clause's
  context or operation, an `allInstances` or `lookup` type argument, a
  variant case `N::T::Case`), and `N::T` SHALL resolve to the declaration
  `M::T` resolves to. Type and node identity remain the package
  declaration's, independent of the alias (FSpec FR-322-AC-71, AC-132,
  AC-142; FR-480-AC-3), so a value written through one alias is a value of
  the type the other alias names. A selected relationship is rooted once,
  at the first alias's declaration site (FR-094).
- A model-qualified type name `N::T` SHALL resolve through the alias `N`
  of the unit that writes it, in every position a type name is written. When
  two units bind one alias `N` to two identities that both declare `T` (as a
  further alias of one package and the first alias of the other, or as the
  first alias of each), each unit's `N::T` SHALL resolve to the declaration
  of the package that unit binds `N` to, never to the other unit's. Two
  units that each select one package under one alias `N` SHALL both resolve
  `N::T` to its declaration. A unit that binds no model alias `N` SHALL
  refuse `N::T` with `missing_declaration`/`missing-name`, even when another
  unit binds `N`, in every position a type name is written: a type form, a
  state clause's context or operation, an `allInstances` or `lookup` type
  argument, a variant case `N::T::Case`, and a timed model's predicate.
- Every other join through a model alias `N` SHALL read the package its own
  unit binds `N` to, the join keyed by the alias and the package identity,
  never by the alias alone: a workload weight, a reward and a `delay` on
  `N::T::op` name the `T::op` of that package; a claim's reward and workload
  content state that package's operations only; a verification-plan domain
  `N::T` is that package's `T`; `N::P` in a population position is that
  package's population `P`; each package selected under `N` has its own
  checked `terminal` record, and a second `terminal` declaration for `N` is
  one for the same alias on the same package; and a unit's `time N`,
  time invariants and `urgent` declarations belong to the timed model of that
  package. A reader of one of these records finds its package in the record,
  not by looking up the alias.
- The package SHALL record each selected domain package identity over
  every unit once, by its `model_root` node (FR-110).
- `dependency_selections` SHALL hold one entry per directly imported
  library identity over every unit, with FR-099's closure and identity rules
  unchanged. Two units that import one identity with conflicting package
  definitions are refused as FR-099 refuses two closures that disagree.

### Names

- The native declaration names of every unit form one package namespace:
  types, enums, unions, aliases, functions, predicates, operations,
  `operation-body` declarations, clauses, dimensions, units and every other
  declaration a unit's top level holds. A declaration SHALL be visible by
  its bare name in every unit, whether its unit comes before or after the
  referring unit in request order.
- A name declared in two units SHALL be refused as two declarations of it in
  one unit are, `ambiguous_declaration`/`ambiguous-name` (FR-091; FSpec
  FR-151 "native declaration names"), naming both declarations, each with
  its unit.
- An `import` names a library of the dependency input (FR-099), never a
  unit of the package. A unit reaches a sibling unit's declarations through
  the package namespace, never through an alias.
- If the dependency input supplies a library whose source has the
  (authority, identity) of a unit of the package, then the compiler SHALL
  refuse with `invalid_package`/`conflicting-definition`, naming the unit
  and the library entry, before any unit is parsed: one source cannot be
  both a unit of the package and a library it imports. An `import` naming
  a library the dependency input does not supply is refused as FR-099
  refuses it (`missing_import`/`missing-selection`).
- Cycles across units (alias cycles, definition and call-graph cycles,
  FR-142 dimension and unit cycles) are refused as the same cycle within one
  unit is, with the cycle's edges named in source order.

### Linking across units

- The S3 checker SHALL link over the declarations of every unit together.
  FR-083 dispatch, FR-302's one-body rule ("across all source units linked
  into one package"), redefinition chains and FR-104's resolution of a
  clause to its operation all read the whole namespace.
- A member's own `pre` and `post` clauses SHALL be gathered from every unit
  whose clauses resolve to that member's operation identity, after each
  unit's local alias is resolved. `view_clauses` and FR-120's expansion
  conjoin them in ascending clause name under FR-006's short-circuit, so
  neither the unit that declares a clause nor the request order changes an
  outcome (FSpec FR-151-AC-19, TC-196 D10).
- FR-091's assembler SHALL build one `PackageDeclarations` from every unit's
  parsed unit, each declaration keyed under its own unit's `SourceOwner`.
  The unit-graph topology check takes FSpec FR-142's turn list over the
  whole unit list.

### Ownership, identity and emission

- Each declared node SHALL carry the `SourceOwner` (authority, identity) of
  the unit that declares it (FSpec FR-322). Its structural `node_id` is
  `{package, path, ordinal}` and is compared componentwise, never hashed.
  Moving a declaration to another unit of the same package changes its
  owner and source-map region; its package and declaration path remain the
  same. The producer assigns an ordinal unique among nodes with that
  package and path.
- The admitted package SHALL NOT depend on request order. `sources`
  lists every unit's `RawSourceRef` in ascending UTF-8 byte order of
  (`authority`, `identity`), the **canonical unit order**. The emitter
  writes the graph as the one-unit emission writes it, taking the units in
  canonical unit order and writing a node shared by several units (an
  application-keyed node, a builtin, a model-owned node) once, at its first
  position.
- Occurrences and their ordinals SHALL be numbered across units in
  canonical unit order: the occurrences recorded in an earlier unit of that
  order come first, and within one unit FR-093's insertion order and
  FR-092's source-position order apply unchanged. A node shared by several
  units therefore has one sequence of occurrences and `source_map` rows,
  whatever the request order. Refusals keep source order.
- Reordering the unit list therefore leaves the package bytes and structural
  node ids unchanged.
- Each declared node's `declaration` occurrence regions SHALL name its own
  unit's source in the source map (FSpec FR-322-AC-52).
- The spine SHALL return one checked unit per source unit. Each unit carries
  that source's one `RawSourceRef`; its graph and type report are outputs of
  that source unit's parse, as FR-362 defines. The package graph lists every
  unit reference in `sources`.
- The emitted source provision (FR-278 `package`) SHALL carry every unit's
  source bytes under their source identities.

### Replay and import of a several-unit package

- A package reference's `sources` (FSpec FR-323) names the package's
  `sources`: one or more sources, each named by its authority and identity. FSpec states
  no order for that list, so the FR-098 executor SHALL accept it in any
  order and recompile it as one unit list in canonical unit order, which
  gives the package that `sources` describes. A `dependencies` entry's
  `sources` likewise lists that library's units.
- FR-098 SHALL refuse, before any recompile, a `sources` list that is empty,
  names a definition document or repeats one (authority, identity), with
  `invalid_package`/`invalid-value` at `/package/lock/sources` (or the entry's
  `sources`).

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-480-AC-1 | FSpec TC-196 D10 split across two units: unit `U1` holds D01, `PX` and `pre PA`; unit `U2` holds `pre PB1` and `pre PB2`, both on `M::B::size` through `U2`'s own `model M` alias. Evaluating `I` for `d1` gives D10's first result (`undefined`, reason `absent-key`, with `PB2` and `PA` not evaluated). With the two bodies' names swapped it gives D10's second result (`undefined`, reason `precondition-false`, after the false clause and `PA`, the lookup clause neither evaluated nor charged). Each result is equal, charges included, for the unit lists `[U1, U2]` and `[U2, U1]`, and so is each result with `PB1` in `U1` and `PB2` in `U2`, again in both link orders. Each placement gives byte-equal packages in both orders, and `sources` lists `U1` and `U2` in canonical unit order. The body node of `false`, shared by `pre PA` in `U1` and `pre PB2` in `U2`, has its `expression` occurrences numbered `U1`'s first in both orders, with equal `source_map` rows. | Test |
| FR-480-AC-2 | Unit `A` declares `record Point { x: Integer; }` and unit `B` declares `function px using v(p: Point): Integer pure { p.x }`. The list `[B, A]` checks, and `px`'s parameter type is `A`'s `Point` node. With `record Point { x: Integer; }` also declared in `B`, the compile refuses `ambiguous_declaration`/`ambiguous-name`, naming both declarations with their units. A `B` that writes `import A` refuses as an import of a library that the dependency input does not supply (FR-099). With a dependency input that also supplies a library whose source has `A`'s (authority, identity), the compile refuses `invalid_package`/`conflicting-definition` before any parse, naming the unit `A` and the library entry. | Test |
| FR-480-AC-3 | FSpec FR-151-AC-16: units `A` and `B` select one domain package as `model M` and `model N` respectively, and each declares an `operation-body` for a different operation of it; the package links. When `B`'s body targets `A`'s operation instead, the compile refuses `conflicting_declaration`/`duplicate-declaration` (FR-302) with no partial package. | Test |
| FR-480-AC-4 | Through the spine compile (FR-278's composition over the unit list, not FR-027's command), two `1-draft` units whose headers select the same two profiles in different orders refuse `invalid_package`/`conflicting-definition` at the later unit's header, naming both headers, and so do two units selecting different profile sets; two units spelling one profile's alias `v` and `w` check. An empty unit list refuses `invalid_package`/`invalid-value`, and two sources with one (authority, identity) refuse `invalid_package`/`conflicting-definition` before any parse. | Test |
| FR-480-AC-5 | AC-2's package with `Point` moved from `A` to `B`, and `B` keeping `px`, has a `Point` node whose `owner` is `B`'s `SourceOwner`. Its structural `node_id` retains the package name and declaration path; the producer-assigned ordinal remains unique within that package and path. A source-map `declaration` region of `Point` names `B`'s source. | Test |
| FR-480-AC-6 | FSpec TC-187 U11q through FSL: document 1 declares `dimension T;` and `unit z : T = rational(0, 1) * z2; unit z2 : T = rational(1, 1);`, and document 2 declares `dimension L;` and `unit u_self : L = rational(1, 1) * u_self;`. The list `[1, 2]` refuses `invalid_package`/`invalid-value` (FR-142's unit-graph table, row 1: a zero scale) at `z` in document 1, and `[2, 1]` refuses `invalid_package`/`definition-cycle` (FR-142 row 6: a unit target cycle) at `u_self` in document 2, its payload the dependency edge `u_self` to `u_self`; each refusal names the document's source reference and the declaration span, as FR-091 states for one unit, and the first defect in list order is the one reported (FR-514-AC-5). | Test |
| FR-480-AC-7 | AC-1's package replays: an FR-098 request whose package reference lists `U1` and `U2` in canonical unit order, with both sources in the byte provision, recompiles to the same structural package and replays the D10 call. The same reference with the two sources reversed recompiles to the same structural package and replays; with one source repeated it refuses before any recompile, `invalid_package`/`invalid-value` at `/package/lock/sources`. A reference naming a definition document refuses before any recompile. | Test |
| FR-480-AC-8 | The spine returns two checked units for AC-2's package, each carrying its own source reference and a type report (FR-514) produced from that source unit's parse. The API does not accept an independently supplied type report or source for rebinding. | Test |
| FR-480-AC-9 | One unit selects `example/config-version` as `Config` and then as `History`: an invariant on `History::ConfigVersion`, a `pre` and a `post` on `History::ConfigVersion::attemptUpdate`, `allInstances<History::ConfigVersion>(History::config_history)`, `lookup<History::ConfigVersion>(p, r)`, a `bound` on `History::config_history` and a function over `History::VersionNumber` each check, a `History::ConfigVersion` parameter and a `Config::ConfigVersion` parameter have one type, and the type environment declares `ConfigVersion` once. With unit `a` selecting the package as `Config` and unit `b` as `History`, `b`'s function over `History::ConfigVersion` and `History::VersionNumber` calls `a`'s function over the `Config` spellings, both have one signature, and the package has one object type and one `model_root`. | Test |
| FR-480-AC-10 | AC-9's unit has the model nodes, the one `model_root`, the operation-effect rows and the operation table of the unit selecting the package once, and a selected relationship has one generated root, at the first alias. | Test |
| FR-480-AC-11 | Through a second alias of the FR-360 package, in one unit and in a second unit, a variant case, a record field read, an object type and an operation context resolve to the first alias's declarations, and each variant type is declared once. A subtype's inherited fields and operation resolve through a second alias. | Test |
| FR-480-AC-12 | A profile alias spelled as a model alias refuses `ambiguous_declaration`/`ambiguous-name`. | Test |
| FR-480-AC-13 | A unit record sharing a package type's artifact name keeps its bare name apart from both alias spellings of the package type. | Test |
| FR-480-AC-14 | With unit `a` selecting one package as `M` and `N` and unit `b` binding `N` to a second package that declares the same type names, `a`'s `N::ConfigVersion` as a state clause context and a parameter type is the type `M::ConfigVersion` names, and `b`'s is the second package's type. | Test |
| FR-480-AC-15 | With units `a` and `b` each selecting one of two packages that declare the same type names as `N`, each unit's state clause context and parameter type `N::ConfigVersion` is its own package's type. | Test |
| FR-480-AC-16 | A unit that binds no `M` refuses `M::ConfigVersion` with `missing_declaration`/`missing-name`, though another unit binds `M`, as a state clause context, a parameter type, an `allInstances` type argument and a `lookup` type argument; and a unit that binds no `Config` refuses the variant case `Config::Tier::Gold` the same way, though another unit binds `Config`. | Test |
| FR-480-AC-17 | With unit `b` alone selecting `Config`, a timed model in `b` whose time invariant and `urgent when` predicate read `convert<Config::Call>(self)` checks, though the canonically first unit binds no `Config`. This verifies type-name resolution through `b`'s alias; their named-population scope is FR-230-AC-58's (FR-391). | Test |
| FR-480-AC-18 | Units `a` and `b` each select `example/config-version` as `M`; in the unit lists `[a, b]` and `[b, a]`, each unit's `M::ConfigVersion` as a parameter type and a state clause context is one type. | Test |
| FR-480-AC-19 | A `native-compile/1` request whose `program` is `[]` refuses at stage `request` with code `invalid-request`, exit 20, with a message naming the program, before any unit or model is read (FR-027); `PackageDeclarations::assemble_units` handed an empty unit list refuses `invalid_package`/`established-invariant-broken` (`AssemblyCause::EmptyUnitList`). The command's refusal is the request reader's because an empty array is a malformed request, not a package, so an empty list that reaches the assembler breaks its callers' invariant. | Test (TC-2179) |
| FR-480-AC-20 | With units `a` and `b` binding `N` to `example/config-version` and `example/alternate-config-version`, which declare the same names, in both assignments of the packages to the units, each unit's workload weight and reward on `N::ConfigVersion::attemptUpdate` resolves to the operation of its own package, no `duplicate-reward` is reported for the two units' reward `cost`, and each unit's `expected accumulate cost` claim has the reward and workload content of its own package's operations only. | Test |
| FR-480-AC-21 | In AC-20's units, each unit's verification-plan domain `N::ConfigVersion` has its own package's declaration key, and `exists(c in N::config_history : c = self)` in each unit's invariant on `N::ConfigVersion` checks over its own package's population. | Test |
| FR-480-AC-22 | In AC-20's units, the checked package has one terminal record per package, found by (alias, package identity): the declared record on the declaring unit's package and one with no declaration on the other, and a `terminal` declaration in each unit for `N` is not a second declaration. Each unit's `time N` is the timed model of its own package, found by (alias, package identity). | Test |
| FR-480-AC-23 | In AC-20's units, one probabilistic claim of each unit checked and analyzed end to end uses its own package's operations, rewards and workload only, in both assignments; with the units' source models of one package under one alias (FR-569), the claims merge as before. | Test |

## Dependencies

- Consumer facts (FSpec FR-661, bound in FR-761): `CF-IR-02` (`fsl_package::read_import_view`). A dependency package of another checked-package document type than the pinned standard defines refuses before it is linked (FR-760).
- FSpec FR-151 (linked source units, native declaration names, the
  one-body rule across units), FR-322 (`sources`, `SourceOwner`, graph
  order and structural `node_id`), FR-323 (package reference `sources`), FR-142
  (source order of several documents), TC-196 D10 and TC-187 U11q.
- [FR-091](FR-091-produce-value-forms-and-assemble-package-declarations.md),
  [FR-096](FR-096-stage-limits-refusal-records-and-readers-carry-a-locus.md),
  [FR-098](FR-098-execute-a-replay-request.md),
  [FR-099](FR-099-compile-against-supplied-libraries.md),
  [FR-110](FR-110-resolve-header-profile-selections-at-e3.md),
  [FR-120](FR-120-simulate-a-checked-package-s-state-family.md),
  [FR-278](FR-278-parse-select-check-and-package-as-library-operations.md),
  [FR-302](FR-302-link-dispatch-during-unit-compile.md),
  [FR-362](FR-362-produce-the-checked-graph-and-the-type-report-from-one-source.md), ADR-033.

## References

- Linear STD-384 (spec gap for QSL-939).

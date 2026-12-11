---
id: TC-516
title: "call_site names a function's parameters and an operation's and a state clause's identities, matching what replay accepts"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-121
    type: verifies
---
# TC-516: call_site names a function's parameters and an operation's and a state clause's identities, matching what replay accepts

## Description

Verify `fsl_replay::call_site` over real complete-V1 source: it pairs a
named function's declared parameters with their node ids, and the pairing
is the one `fsl_replay::replay` actually accepts, proved by driving `replay`
with a request keyed by `call_site`'s own pairs rather than by re-running
the same node lookup `call_site` uses and comparing -- including for a unit
compiled against a dependency input. It locates a named operation's anchor,
frame and state clause identities in a unit compiled against a domain
package, read back against the compiled graph's nodes by semantic form and
against occurrence keys built through the facade's own `OccurrenceKey`,
`Origin` and `Role`, keeping only the selected operation's clauses in
declaration order, and locates a named state clause of any kind. It
refuses a function, operation or clause resolving to nothing, pairing it
with the package it was looked up in, and an unsupplied domain package as
`ModelIntake`, and a refused dependency input or an uncompilable supplied
library as `DependencyInput` or `Dependency`.

It returns the compiled package's bytes its `package_id` names, builds a
`DeclaredDomain` through the facade's re-exports, and keys a named state
field under its declaring type's node by its name ordinal, apart from any
population key, and keys a named population as the requirement records do.

It locates a function a library declares through an `ImportedFunctionName`,
from the library's checked package in the unit's own compile, equal to the
`dependency_reference` term the unit's call lowers to and to the site a
standalone compile of the library gives, and refuses a library the unit
does not import directly or a function it cannot import.

Scope: FR-121-AC-1 to FR-121-AC-24, FR-121-AC-28, FR-121-AC-29 and
FR-121-AC-32 to FR-121-AC-36.

## Test Procedure

1. Compile a unit declaring one Boolean predicate `p(x: Int[0, 9]): Boolean
   { x < 5 }` through `call_site`. Assert `parameters` holds exactly one
   pair, whose `Identifier` is `x`. Build a `ReplayRequestWire` for the same
   source and function, keyed by that exact `(Identifier, WireNodeId)` pair
   (the `WireNodeId` as the `CanonicalAssignment::parameter`), and call
   `replay`.
2. Compile the TC-452 fixture unit `F` (`function f(x: Int[0, 9]): Integer`)
   through `call_site` naming a function the compiled package does not
   declare.
3. Compile FR-108's ConfigVersion unit through `call_site` with the
   `test/config-version` domain package document, selecting
   `Config::ConfigVersion::attemptUpdate`. Compare the answer with the
   compiled package's `package_id`, the graph's one `state`/`operation_anchor`
   and one `state`/`frame` node, and its one postcondition `state_clause`
   node; build the expected occurrence keys with
   `OccurrenceKey::new(node, Origin::new(Role::new(role), 0))` from the
   facade's re-exports.
4. Compile TC-444 step 7's unit importing `test/units` through `call_site`
   selecting `q`, once with a `DependencyInput` supplying `test/units` and
   once with none. From the first answer alone, key a `ReplayRequestWire`
   carrying `test/units` as its `dependencies` entry (its identity and one
   source, no `package_id`, with `q`'s one parameter), and call `replay` with the input `x = 3`.
5. Compile the step 3 unit through `call_site` selecting
   `Nope::ConfigVersion::attemptUpdate`, `Config::Nope::attemptUpdate` and
   `Config::ConfigVersion::nope`.
6. Build the two-operation unit: the step 3 domain package with `probe`
   added, the step 3 invariants, a precondition `AttemptPre` on
   `attemptUpdate`, then `VersionAdvances`, then a postcondition
   `ProbeUnchanged` on `probe`, and the function `sameIdentity`. Select
   `attemptUpdate` and `probe`.
7. Build the same unit with no `AttemptPre` and no `ProbeUnchanged`, and
   select `Config::ConfigVersion::probe`.
8. Over the step 6 unit, select the clauses `ParentOrder`, `NoCycle`,
   `AttemptPre`, `VersionAdvances`, `Absent` and `sameIdentity`. Compare
   the answers with the graph's `state_clause` nodes of each kind, with the
   step 6 `attemptUpdate` answer, and with `claim` occurrence keys built
   through the facade.
9. Compile the step 6 unit through `call_site` with no domain package.
10. Compile the step 4 unit through `call_site` with `test/units` supplied
    from a source with the unit's own authority and identity.
11. Compile the step 4 unit through `call_site` with `test/units` supplied
    from source bytes that do not parse.
12. Compile the step 2 unit through `call_site`; read the returned
    `package` bytes.
13. Over the step 1 unit, from outside the crate, build a `DeclaredDomain`
    for `[0, 9]` on `x`'s node using only `fsl_replay` root paths, and an
    inverted range through `FiniteBound::integer_range` and
    `IntegerInterval::new`.
14. Read `CallSiteRefusal::code` for the refusals of steps 2, 5, 8, 9,
    10 and 11 and step 4's unit with no dependency input, and for a unit
    with a syntax error; run `replay` over the same unit, packages and
    dependency input for each and read `ReplayRefusal::code`.

15. Compile a unit declaring `p(x: Int[0, 9]): Boolean { x < 5 }` and
    `q(x: Int[0, 9]): Boolean { x < 5 }`, select `p` and `q`, and compare
    each `function` and `declaration` with the compiled graph's `function`
    nodes and an occurrence key built through the facade. Recompile the unit
    with a comment and blank lines inserted before `p` and select `p`
    again. Over the step 6 unit, select `sameIdentity` and compare its
    `function` with every `ClauseSite` `node` of steps 6 and 8.
16. Map `ReplayRefusal::UnboundParameter` and the two fault refusals
    (`ReplayRefusal::Fault`, `ReplayRefusal::Admission` carrying
    `AdmissionFailure::Fault`) through the `From<&ReplayRefusal>` conversion to
    `TerminalValue`.
17. Map a `CallSiteRefusal::Compile`, a `CallSiteRefusal::UnknownFunction` and
    a `CallSiteRefusal::Fault` through the `From<&CallSiteRefusal>` conversion
    to `TerminalValue`.
18. Add `Sub`, a subtype of `ConfigVersion` declaring `zeta` then `alpha`,
    to the step 3 domain package, and an invariant on `Config::Sub` to the
    step 3 unit. Select `parent` and `versionNumber` through
    `ConfigVersion`, and `versionNumber`, `alpha` and `zeta` through `Sub`;
    compare each node with the graph's own `object_type` node for its
    declaring type. Select `Config::Sub.nope`, `Config::ConfigVersion.alpha`,
    `Config::Nope.parent` and `Nope::Sub.alpha`.
19. Over the step 18 domain package without the `Sub` invariant, select
    `Config::Sub.alpha`.
20. Over the step 3 unit, select `Config::ConfigVersion.parent`, and read the
    `config_history` population key from the compiled package's requirement
    records.
21. Add a second population `aaa_subs` of `Sub`, after `config_history`, to
    the step 18 domain package. Over the step 3 unit's clauses, select
    `Config::config_history` and `Config::aaa_subs`, and read the
    population keys the requirement records carry.
22. Over the step 21 unit, select `Config::nope`, `Nope::config_history`
    and `Config::ConfigVersion`.

23. Over the step 18 domain package and the step 3 unit, select
    `Config::ConfigVersion::attemptUpdate` and `Config::Sub::attemptUpdate`.

24. Over FR-103-AC-10's domain package (`Sub.size` redefines
    `ConfigVersion/size`) and a unit with a postcondition on each of
    `Config::ConfigVersion::size` and `Config::Sub::size`, select both.
25. Add FR-121-AC-28's `Span` record and `Box` object type to the step 3
    domain package. Select `Config::Box.span`, `tags` and `note` with the
    steps FR-121-AC-28 lists, including the refused ones, and select `span`
    through both `FieldName::new` and `FieldName::nested` with no steps.
26. Build FR-121-AC-29's domain package with the recursive `Node` record,
    the `List` object type, the `Shape` union and the `Figure` object type.
    Select `Config::List.head` with no steps, `[Field(value)]`,
    `[Field(next), Payload]` and `[Field(next), Payload, Field(value)]`, and
    compare the re-entry key with the `Recursive` key of the extent walk over
    `head`'s type. Select `Config::Figure.shape` with `[Member(Rect, 1)]` and
    `[Member(Circle, 1)]`.
27. Add `function small using v(x: Int[0, 9]): Boolean pure { x < 2 }` to
    step 4's `test/units` (TC-444 step 7's library, whose `big` is
    `{ x > 5 }`). Over step 4's unit with the `DependencyInput` supplying `test/units`, select
    `ImportedFunctionName { test/units, big }` and `{ test/units, small }`.
    Read the `dependency_reference` callee term of `q`'s call from the
    `CallSite`'s own `package` bytes (its `package` member is the
    dependency's name, its `node` the callee's node id); this test checks the
    term itself. Separately, run `call_site` over
    `test/units`'s own source with package name `test/units`, an empty
    `DependencyInput` and the `QualifiedName`s `big` and `small`.
28. From step 27's `big` answer alone, key a `ReplayRequestWire` with
    package name `test/units`, the site's `package_id`, `test/units`'s one
    source, no `dependencies` entry and the site's parameter pair, and call
    `replay` with `x = 3`.
29. Add the unit's own `function big using v(x: Int[0, 9]): Boolean pure
    { x < 2 }` to step 4's unit; select `{ test/units, big }` and the `QualifiedName` `big`.
30. Over step 27's unit, select `{ test/other, big }` with `test/other`
    supplied but not imported and `{ test/absent, big }`; build a unit
    importing only `test/wrap`, whose source imports `test/units`, and select
    `{ test/units, big }`. Map each refusal through the
    `From<&CallSiteRefusal>` conversion to `TerminalValue`.
31. Over step 27's unit, select `{ test/units, nope }`; add a record `R` and
    `function pick using v(r: R): Boolean pure { true }` to `test/units` and select
    `{ test/units, pick }`.

Tag the tests `#[trace("TC-516", "FR-121-AC-n")]`.

## Expected Results

- Step 1: `replay` does not refuse `UnknownParameter` or `UnboundParameter`
  -- the node id `call_site` names for `x` is the one `replay`'s own
  argument join accepts.
- Step 2: `call_site` refuses `CallSiteRefusal::UnknownFunction`, pairing
  the given `QualifiedName` with the compiled package's own `package_id`,
  never a bare `QualifiedName`.
- Step 3: `package_id`, `anchor` and `frame` equal the compiled ones;
  `frame_occurrence` is the frame node's `generated` occurrence at ordinal
  0; `clauses` holds exactly `VersionAdvances`, at the postcondition node
  and its `claim` occurrence at ordinal 0. `ParentOrder` and `NoCycle` are
  absent.
- Step 4: with the dependency input, the parameter is `x` and the replay
  reproduces without a witness with the value `false`; without it,
  `call_site` refuses `CallSiteRefusal::Import`.
- Step 5: each refuses `CallSiteRefusal::UnknownOperation`, pairing the
  given `OperationName` with the compiled package's own `package_id`.
- Step 6: `attemptUpdate`'s clauses are exactly `AttemptPre`, then
  `VersionAdvances`; `probe`'s are exactly `ProbeUnchanged`, at a
  different frame node.
- Step 7: `call_site` refuses `CallSiteRefusal::UnknownOperation`, pairing
  the `OperationName` with the compiled package's own `package_id`.
- Step 8: the invariants' answers are the two invariant nodes,
  `AttemptPre`'s the precondition node, `VersionAdvances`'s a
  postcondition node equal to the `attemptUpdate` answer's entry, each at
  its `claim` occurrence at ordinal 0 and with the compiled `package_id`;
  `Absent` and `sameIdentity` each refuse `CallSiteRefusal::UnknownClause`
  paired with the package.
- Step 9: `call_site` refuses `CallSiteRefusal::ModelIntake` with the alias
  `Config`.
- Step 10: `call_site` refuses `CallSiteRefusal::DependencyInput` with
  `DependencyInputRefusal::SharedOwner`: `first` the unit, `second`
  `test/units`, and the unit's authority and identity.
- Step 11: `call_site` refuses `CallSiteRefusal::Dependency` whose `path`
  is exactly `test/units`.
- Step 12: `package` equals the emitter's bytes.
- Step 13: the domain names `x`'s node and the range, of kind
  `FiniteBoundKind::IntegerRange`; the inverted range refuses
  `EmptyFiniteBound::InvertedIntegerRange` and `EmptyInterval`.
- Step 14: `missing_declaration` for steps 2, 5 and 8; for the others,
  each `CallSiteRefusal::code` equals the `ReplayRefusal::code` for the
  same input, the syntax error's equal to that of `replay`'s
  `ReplayRefusal::Recompile`.
- Step 15: `p`'s `function` is the graph's `function` node declared `p`
  and its `declaration` is that node's `declaration` occurrence at ordinal
  0; `q`'s `parameters` equal `p`'s and its `function` differs; the
  recompiled unit gives `p` the same `function` and `declaration`;
  `sameIdentity`'s `function` equals no `ClauseSite` `node`.
- Step 16: `UnboundParameter` maps to `Inconclusive(ReplayRefused(code))` with
  `ReplayRefusal::code`'s code and category `inconclusive`; both faults map
  to `Failed`.
- Step 17: the `Compile` and `UnknownFunction` refusals map to `Declined` with
  cause `InvalidInput` and each refusal's own code as `DeclineCode::Fsl` (category `refusal`); the
  `Fault` maps to `Failed`.
- Step 18: `parent` is `[0]` and `versionNumber` `[1]` under
  `ConfigVersion`'s node, through either type; `alpha` is `[0]` and `zeta`
  `[1]` under `Sub`'s node; the four unresolved selections refuse
  `CallSiteRefusal::UnknownField` paired with the package.
- Step 19: the graph holds no `Sub` node, and the key equals step 18's.
- Step 20: the population key is `DomainKey::Population` with member type
  `ConfigVersion`'s node and ordinal 0, and differs from `parent`'s
  `DomainKey::Node` on that node with path `[0]`.
- Step 21: `config_history` is `DomainKey::Population` on `ConfigVersion`'s
  node at ordinal 1, the records' only population key; `aaa_subs` is on
  `Sub`'s node at ordinal 0.
- Step 22: each refuses `CallSiteRefusal::UnknownPopulation` paired with
  the package.
- Step 23: each `OperationSite`'s `frame_operation` is
  `{Config::ConfigVersion, attemptUpdate}`, and the two sites' `anchor`,
  `frame` and `frame_occurrence` are equal (FR-121-AC-23).
- Step 24: `Config::Sub::size`'s `frame_operation` is `{Config::Sub, size}`
  and `Config::ConfigVersion::size`'s is `{Config::ConfigVersion, size}`,
  at different `frame` nodes (FR-121-AC-24).
- Step 25: on `Box`'s `object_type` node, `span` is `[0, 1]`, `span.lo`
  `[0, 1, 0]`, `span.hi` `[0, 1, 1]`, `tags` `[0, 2]`, its element
  `[0, 2, 0]`, `note` `[0, 0]` and `note.hi` `[0, 0, 0, 1]`; the two
  no-step selections give equal keys; each refused selection refuses
  `CallSiteRefusal::UnknownField` paired with the package.
- Step 26: no steps and the re-entry both give `[0, 0]`, the walk's `Recursive`
  key for `Node`; `[Field(value)]` gives `[0, 0, 0]`, and `Member(Rect, 1)`
  gives `[0, 0, 2]`; the path past the re-entry and `Member(Circle, 1)` each
  refuse `CallSiteRefusal::UnknownField`.
- Step 27: `big`'s site has `library` and `function.function` equal to the
  term's `package` (`test/units`) and `node`, and one parameter pair `x`.
  Each site's `function` equals the standalone `FunctionSite` of the same
  name member for member, and its `package_id` and `package` equal the
  standalone `CallSite`'s; the `CallSite`'s own `package_id` is the unit's
  and differs (FR-121-AC-32).
- Step 28: `replay` agrees with the value `false` and refuses neither
  parameter nor `package_id` (FR-121-AC-33).
- Step 29: the imported selection's `function` is the `dependency_reference`
  node and differs from the unit's own `big`'s `function` (FR-121-AC-34).
- Step 30: each refuses `CallSiteRefusal::UnknownImport` paired with the
  unit's `package_id`, code `missing_import`, message leading with
  `missing_import/missing-selection`, and maps to `Declined` with
  `InvalidInput` (FR-121-AC-35).
- Step 31: `nope` refuses `CallSiteRefusal::UnknownImportedFunction`
  (`missing_declaration/missing-name`) and `pick` refuses
  `CallSiteRefusal::NotImportable` (`ill_typed/operator-ineligible`), each
  paired with `test/units`'s `package_id` (FR-121-AC-36).

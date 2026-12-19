---
id: FR-121
title: "Locate a function's, an operation's or a state clause's call site through the replay facade"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-010
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-027
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-088
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-098
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-105
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-115
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-116
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-015
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-577
    type: references
  - target: ix://agent-ix/filament-specification/FR-322
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-323
    type: depends_on
---
# FR-121: Locate a function's, an operation's or a state clause's call site through the replay facade

## Description

FSL SHALL provide `fsl_replay::call_site`, a second public entry of the
layer-6 replay facade (ADR-011 §6.1, ADR-013 TK-01) beside `replay`
(FR-098), for a consumer that must build an FR-071 replay request or an
FR-116 frame or state-clause counterexample itself rather than execute
one: the compiled package's own `package_id` and, for one selection, a
named function's node, its `declaration` occurrence key and its declared
parameters, each paired with its own node id; a
named operation's `operation_anchor` and `frame` nodes, the frame's
occurrence key and the node and occurrence key of every state clause
naming the operation; a named state clause's node and occurrence key; or
a named state field's or population's domain key (ADR-012 §15.4, §15.7).

`call_site` compiles one unit through S1 to S4 -- the same
the FR-278 composition FR-027's `compile` command uses -- against the
supplied domain package documents and dependency input, under the default
spine stage limits. It resolves a function by the same one-segment name
lookup in the compiled package's declarations FR-098's selection uses
(OQ-5), an operation by the same typed `OperationName` resolution
FR-115's `Frame` selection uses, which resolves the owner and the operation
as FR-104 resolves a clause's context and operation, and a state clause by the declared name
FR-106's `ClauseSelection` names it by. It derives each node id the same way
`replay` and `replay_frame` do, so a request or counterexample keyed by
`call_site`'s answer is keyed the way those entries actually accept. It
builds no `replay` call and no `spine::Call`; it names a call site, it does
not make one.

CG needs this because it reaches FSL only through `fsl_replay` (ADR-011
FB-05) and may not name `fsl_replay::spine` (ADR-011 §3 FB-05, T-12 rule
(a): `spine` is public for `command` and the orchestrating driver), yet must know these identities
to build the harnesses and requests `replay` and `replay_frame` later
execute. For the same reason `fsl_replay` re-exports, at its root, the
types a caller constructs a `call_site` input from or matches a refusal
on: `DependencyInput`, `SuppliedLibrary`, `DependencyInputRefusal`,
`SourceHolder`, `OperationName`, `FieldName`, `FieldStep`, `PopulationName`,
`ImportedFunctionName` and the `LibraryName` it names a library by, and the kernel `Origin`
and `Role` that `OccurrenceKey::new(WireNodeId, Origin)` takes. It also
re-exports the types a caller builds a `DeclaredDomain` from: `ProofBound`,
`DomainKey`, `FiniteBound`, `FiniteBoundKind`, `EmptyFiniteBound`, and the
kernel `Integer`, `IntegerInterval` and `EmptyInterval`. A caller reads a
library identity, catalog code or host cause through the methods of the
value that carries it (`LibraryName::as_str`, `DependencyInputRefusal::code`
and `host_cause`).

Pairing each parameter with its declared name, and each clause's node with
its declared name, rather than returning node ids alone, is required by
ADR-013 O-25: a consumer joins a witness row or an argument to its
declaration by declared identity, never by position.

A field selection names a position in the field's value: the field
itself, or a position inside its type reached by `FieldStep`s, and returns
that position's ADR-012 §15.4 key `[ordinal, ...child path]`, so a caller
can bound a domain nested inside a state field's type as it bounds the field.

An imported-function selection names a function a library declares, not
the unit: the library by its `LibraryName` (ADR-015 D-3) and the function
by its `Identifier`. It locates the function in the library's checked
package that the unit's own compile produced from the same `dependencies`
(ADR-015 D-1), so the declaring package identity and the function's node,
`declaration` occurrence and parameters all come from one compile of one
dependency input -- the input CG builds from its dependency lock. The
selected `library` and the function's node equal the `package` (the
dependency's name) and `node` of the FSpec FR-322 `dependency_reference`
term a call of that function in the unit lowers to. CG needs
this to replay a dependency-owned function: a one-segment `QualifiedName`
resolves only among the unit's own declarations, and CG may neither
substitute a same-named unit function nor rebuild the declaring package's
site from text.

## Inputs

- `source`: the unit's FR-001 source identity.
- `path`, `bytes`: the unit's authored path and source bytes.
- `packages`: the domain package documents, each keyed by its own
  package identity as I1's package input, exactly as `replay` keys the
  documents of its byte provision.
- `dependencies`: the `DependencyInput` of supplied libraries (ADR-015
  D-1), built by `DependencyInput::new`.
- `clocks`: the `RequestClocks` (FR-640) the unit and its libraries compile under,
  keyed by clock name. A `temporal` clause of the unit or of a library on a
  clock whose profile needs a configuration is compiled with the member of
  that name, so the located package carries the `temporal_bindings` rows a
  replay recompiles under (FR-640-AC-8). An empty `clocks` selects nothing:
  a clause that needs a configuration then refuses with the emitter's
  `MissingTemporalClockSelection`, as before, and a unit with no such clause
  compiles as it does without the parameter. A member no declaration reads is
  refused `unused-clock-selection` (FR-640-AC-9).
- `selection`: a `QualifiedName` naming a function, an `OperationName`
  naming an operation `M::T::op` as model alias, owner and operation
  identifiers, the owner `T` an object type, a process or a state machine
  of `M`'s domain package, or a `ClauseName` naming a state clause by its declared
  `Identifier`, or a `FieldName` naming a state field `M::T.f` as model
  alias, object type and field identifiers, with a list of `FieldStep`s into
  the field's type (empty for the field's own value), or a `PopulationName` naming a
  population `M::P` as model alias and population artifact id, or an
  `ImportedFunctionName` naming a function of a library as `library`, the
  library's `LibraryName`, and `function`, the function's `Identifier`. The
  selection types are exactly the six implementors of the sealed trait
  `CallSiteSelection`.

## Outputs

- A `CallSite` on success: `package_id` (`LibraryName`, the exact identity
  from the emitted checked package's `name` member), `package` (`Vec<u8>`,
  the compiled package's `filament.checked-package/v3` bytes exactly as the
  S4 emitter wrote them), and
  `site`, whose type the selection decides:
  - for a `QualifiedName`, a `FunctionSite`: `function` (`WireNodeId`,
    the function declaration's `function` node, FR-092), `declaration`
    (`OccurrenceKey`, that node's `declaration` occurrence),
    `obligation_identity()` (the read-only FSL-issued function-contract
    `ObligationIdentity` for that occurrence),
    `parameters`, `Vec<(Identifier, WireNodeId)>`, in declared order, and
    `value_parity` (`Option<ValueParitySite>`, the function-value parity
    preimage and the obligation identity FSL mints from it, `Some` exactly
    for a function whose declared result is not `Boolean`, FR-484);
  - for an `OperationName`, an `OperationSite`: `frame_operation`
    (`FrameOperation`: `object`, the declaring object's `QualifiedName`,
    and `operation`, the operation's `Identifier`), `anchor` and `frame`
    (`WireNodeId`), `frame_occurrence` (`OccurrenceKey`),
    `obligation_identity()` (the read-only FSL-issued operation-frame
    `ObligationIdentity` for that occurrence), and `clauses`
    (`Vec<ClauseSite>`, each `name: Identifier`, `node: WireNodeId` and
    `occurrence: OccurrenceKey`, in declaration order);
  - for a `ClauseName`, a `ClauseSite`: `name`, `node` and `occurrence`;
  - for a `FieldName`, a `FieldSite`: `domain` (`DomainKey`);
  - for a `PopulationName`, a `PopulationSite`: `domain` (`DomainKey`);
  - for an `ImportedFunctionName`, an `ImportedFunctionSite`: `library`
    (`LibraryName`, the selected library), `package_id` (`LibraryName`, the
    exact identity from the emitted library package's `name` member),
    `package` (`Vec<u8>`, the library's `filament.checked-package/v3` bytes
    exactly as the S4 emitter wrote them in the unit's compile), and
    `function` (`FunctionSite`, the members above, located in the
    library's checked package); the `CallSite`'s own `package_id` and
    `package` stay the unit's; a replay request names that function by
    `library` as the target's `function_owner` and `function`'s declared name
    (FR-071, FR-098);
- or a typed `CallSiteRefusal` with no partial result.

## Behavior

- `call_site` SHALL compile `bytes` with the FR-278 composition
  against `packages` and `dependencies` under the default spine stage
  limits, and SHALL carry a compile refusal as the `CallSiteRefusal`
  variant for the input it concerns, each holding facade types and
  rendered messages:
  - a `model` declaration whose domain package the supplied `packages` do
    not admit: `ModelIntake`, with the declaration's alias;
  - the dependency input refused against the unit: `DependencyInput`, with
    its `DependencyInputRefusal`;
  - an `import` of the unit that does not resolve against `dependencies`:
    `Import`;
  - a supplied library's own refusal: `Dependency`, with the library path;
  - the unit's own source, forms, profile, assembly, check, link or emit
    refusal: `Compile`.
- `call_site` SHALL carry on `CallSiteRefusal::Compile`, beside its code and
  rendered message, `region: Option<SourceRegion>` (the `fsl_replay` root type): the
  region the spine `CompileRefusal` names for its first refusal, or `None`
  when it names none. For a check refusal located at an expression, such as
  FR-577's `unproved-range` at an arithmetic node, the region SHALL span
  exactly that expression's source bytes in the unit.
- For a function selection, `call_site` SHALL resolve the name by
  one-segment name lookup in the compiled package's declarations (OQ-5). A
  name with zero or more than one segment, or naming no declared function,
  SHALL refuse `CallSiteRefusal::UnknownFunction`, pairing the
  `QualifiedName` with the compiled package's own `package_id` -- never a
  bare `QualifiedName` (FR-088-AC-6, TC-258).
- For a function selection, `call_site` SHALL return the resolved
  function's own node id and its one `declaration` occurrence key
  (function node id, `declaration`, 0): the subject node id and occurrence
  key of the function's ADR-013 O-09 function-contract obligation
  identity, which CG computes and never derives itself.
- For a function selection, `call_site` SHALL return the resolved
  function's `value_parity` as FR-484 states: the function-value parity
  obligation identity FSL mints, which a value-parity claim producer
  carries and never derives itself.
- For a function selection, `call_site` SHALL pair each of the resolved
  function's declared parameters, in declared order, with its own node id,
  derived the same way `replay`'s own executor derives it (FR-098), so the
  same parameter always gets the same node id from either entry.
- For an operation selection, `call_site` SHALL resolve the model alias
  to its domain package, the owner `T` among that package's object types,
  processes and state machines, as FR-104 resolves a clause's context
  `M::T`, and the operation in the owner's effective view (FR-103, FR-081,
  FSpec FR-342): its own and its inherited operations, along its
  supertypes of the same kind, for an object type, a process and a state
  machine alike. This is the resolution FR-104 makes for a clause's `op`
  and FR-115's `Frame` selection makes for its operation.
- For an operation selection, `call_site` SHALL return the operation's
  FR-105
  `operation_anchor` and `frame` node ids and the frame's `generated`
  occurrence key (FR-104-AC-5) -- the identities an FR-116 frame
  counterexample carries.
- For an operation selection, `call_site` SHALL return the resolved
  operation's `frame_operation`: as `object`, the object type, process or
  state machine whose own declaration of the operation the selected type's
  effective view resolves to, found through that view's AD-006 effective
  declaration and its original declaration keys (for an operation the
  selected type only inherits, the supertype that declares it; for an
  operation the selected type redefines, the redefining type itself, whose
  own declaration FSpec FR-342 resolves the pair to, never the type whose
  member it redefines), named by
  its `QualifiedName` under the unit's model alias for its domain package;
  as `operation`, the operation's `Identifier`. This pair is the FSpec
  FR-323 `frame_operation` replay target that CG FR-024 copies into a frame
  packet. The selection's own object type is not authority for the
  declaring object, and no `OperationSite` is returned without the pair. A
  declaring object that is no declaration of the selected model alias's
  domain package refuses `CallSiteRefusal::Fault`, never a partial site.
  The declaring object is an object type, a process or a state machine,
  the kinds FSpec FR-323's `frame_operation.object` allows; for an
  operation the selected owner inherits it is the supertype of the same
  kind that declares it (for a state machine, the declaring state machine). Because
  `frame_operation` always names the declaring object, a replay request
  built from it never meets FR-323's refusal of an operation its `object`
  only inherits.
- If the owner `T` names a declaration of the package other than an
  object type, a process or a state machine (a record value type, an event
  type, a persistence or systems interface, an enum, a variant, a scalar
  type, a relationship or a population), then `call_site` SHALL refuse
  `CallSiteRefusal::NotAnOperationOwner`, pairing
  the `OperationName` with the compiled package's own `package_id`; its
  code is `invalid_model_binding`, cause `malformed-declaration`, as FSpec
  FR-323 refuses such an `object`. This differs on purpose from FR-104 and FR-115,
  which report `missing_declaration`/`missing-name` for a clause or
  `Frame` selection whose owner is not an object type, a process or a
  state machine: `call_site` builds the FR-323 replay target, so it
  mirrors FR-323's refusal of such an `object`.
- If the operation name resolves in the owner's effective view to
  declarations of two supertypes, neither hiding the other, then
  `call_site` SHALL refuse `CallSiteRefusal::AmbiguousOperation`, pairing
  the `OperationName` with the compiled package's own `package_id`; its
  code is `ambiguous_declaration`, cause `ambiguous-name`, as FSpec FR-323
  refuses such a name.
- While it resolves the owner and the operation, before it looks for the
  operation's frame, `call_site` SHALL decide `NotAnOperationOwner` and
  `AmbiguousOperation`, so an ambiguous name is never reported as
  `UnknownOperation` for want of a frame.
- The rendered message of `NotAnOperationOwner` and of
  `AmbiguousOperation` SHALL lead with the refusal's `<code>/<cause>` (`invalid_model_binding/
  malformed-declaration`, `ambiguous_declaration/ambiguous-name`), as the
  `UnknownOperation` message leads with `missing_declaration/missing-name`;
  `CallSiteRefusal::code` gives the code.
- For an operation selection, `call_site` SHALL return every `pre` and
  `post` clause of the unit whose operation resolves to the same
  (declaring object, operation) as the selected frame, in declaration
  order, each with its declared name, its `state_clause` node id and its
  `claim` occurrence key (ADR-013 O-07).
- For a clause selection, `call_site` SHALL resolve the name among the
  unit's state clauses -- invariants, preconditions and postconditions --
  by declared name, and SHALL return the clause's declared name, its
  `state_clause` node id and its `claim` occurrence key, the identities a
  state-clause counterexample carries. A name that declares no state
  clause SHALL refuse `CallSiteRefusal::UnknownClause`, pairing the
  `ClauseName` with the compiled package's own `package_id` (FR-088-AC-6).
- For a field selection, `call_site` SHALL resolve the model alias and
  an object type (not a process or a state machine) among the package's
  object types, and the field in the object
  type's effective attribute set, and SHALL return the field's ADR-012
  §15.4 domain key: `DomainKey::Node` with the `model`/`object_type` node
  of the type that declares the field, whether or not the package's own
  lowering keyed that node, and the one-element path holding the field's
  ordinal among that type's own field declarations in ascending field-name
  UTF-8 byte order. A selection whose alias, object type or field does not
  resolve SHALL refuse `CallSiteRefusal::UnknownField`, pairing the
  `FieldName` with the compiled package's own `package_id` (FR-088-AC-6).
- The `fsl_replay` facade SHALL define `FieldStep` with exactly the variants
  `Element`, `Payload`, `Field(Identifier)`, `Position(u32)` and
  `Member(Identifier, u32)`, and SHALL build a `FieldName` with steps through
  `FieldName::nested(alias, object_type, field, steps)`, `FieldName::new`
  building one with no steps.
- For a field selection with steps, `call_site` SHALL resolve the field as
  for a field selection with none, then walk the steps in order from the
  field's declared value type, and SHALL return `DomainKey::Node` on the same
  `model`/`object_type` node with the path `[ordinal, i1, ..., in]`, where
  each `ik` is the child index ADR-014 §4's extent walk gives the position
  that step reaches:
  - `Element` on a collection type: its element, index 0;
  - `Payload` on an optional type: its payload, index 0;
  - `Field(f)` on a record type: field `f`, at its index among the record's
    fields in declaration order;
  - `Position(p)` on a tuple type: position `p`, at index `p`;
  - `Member(v, p)` on a union type: position `p` of member `v`, at the index
    of that position in the concatenation of every member's positions, the
    members in declaration order.
  The walk SHALL resolve each record, tuple and union declaration through the
  compiled package's type environment, the one the extent walk reads, so a
  nested key equals the key that walk gives the same position.
- If a step does not apply to the type it reaches (`Element` on a type that
  is not a collection, `Payload` on a type that is not optional, `Field`
  naming no field of the record, `Position` past the tuple's last position,
  `Member` naming no member of the union or a position past that member's
  last, or any step on a scalar, enum, quantity or reference type), then
  `call_site` SHALL refuse `CallSiteRefusal::UnknownField`, pairing the
  `FieldName` with the compiled package's own `package_id`.
- If a step reaches a record, tuple or union declaration that the field's
  own type or an earlier step of the same selection already entered, then that position is the
  declaration's recursive domain, keyed by ADR-014 §4 at the path where the
  declaration was first entered. When it is the last step, `call_site` SHALL
  return that key. When steps follow it, `call_site` SHALL refuse
  `CallSiteRefusal::UnknownField`, because no position below a re-entry has a
  key of its own.
- For a population selection, `call_site` SHALL resolve the model alias
  to its domain package and the population among its population
  declarations by artifact id, and SHALL return the population's ADR-012
  §15.7 domain key, `DomainKey::Population` with its canonical member
  type's `model`/`object_type` node and its ordinal among the package's
  population declarations in ascending `DeclarationKey` order, computed by
  the same ordering and key construction the checker's requirement records
  use. A selection whose alias or population does not resolve SHALL refuse
  `CallSiteRefusal::UnknownPopulation`, pairing the `PopulationName` with
  the compiled package's own `package_id` (FR-088-AC-6).
- For an imported-function selection, `call_site` SHALL resolve `library`
  among the unit's own direct imports, the libraries its compiled
  package's `dependency_selections` hold (FSpec FR-322), by `LibraryName`
  equality, and SHALL never fall back to a function of the unit with the
  same name.
- If `library` names no library that an `import` of the unit names -- one
  supplied in `dependencies` but reached by no import, one reached only
  through another library's import (transitive-only), or one not supplied
  at all -- then `call_site` SHALL refuse `CallSiteRefusal::UnknownImport`,
  pairing the `ImportedFunctionName` with the unit's compiled package's own
  `package_id`; its code is `missing_import`, cause `missing-selection`,
  the pair ADR-015 D-1 step 3 gives an import no supplied library
  selects. A library outside the unit's direct imports is, for the
  selection, an import the unit does not have, so the source-side pair
  applies rather than the `missing_declaration`/`missing-selection` pair
  the FSpec FR-322 reader gives a `dependency_reference` outside the
  direct selections; FSL's diagnostic catalog admits cause
  `missing-selection` only under code `missing_import`.
- For an imported-function selection, `call_site` SHALL resolve `function`
  by name among the declarations of the library's checked package that the
  unit's compile produced from `dependencies` (ADR-015 D-1 step 4), and
  `call_site` SHALL compile the library only in that compile, never a
  second time or from any other input.
  A name that declares no function of that package SHALL refuse
  `CallSiteRefusal::UnknownImportedFunction`, pairing the
  `ImportedFunctionName` with the library's `package_id`; its code is
  `missing_declaration`, cause `missing-name`.
- For an imported-function selection, a function whose parameter or result
  type is not package-independent, so that ADR-015 D-5 refuses a use of
  it as an imported name, SHALL refuse
  `CallSiteRefusal::NotImportable`, pairing the `ImportedFunctionName`
  with the library's `package_id`; its code is `ill_typed`, cause
  `operator-ineligible`, as D-5 refuses such a use.
- For an imported-function selection, `call_site` SHALL return the
  library's `package_id` and v3 `package` bytes from the unit's own
  compile, and the function's `FunctionSite` located in that package by
  the same derivation a function selection uses: equal, member for member,
  to the `FunctionSite` `call_site` returns for a one-segment
  `QualifiedName` of the same function over the library's own source,
  compiled with the library's identity as its package name against the
  same supplied libraries less the selected one (which would otherwise
  share the compiled source's owner, ADR-015 D-1); its `package_id` and
  `package` SHALL equal that call's `CallSite` `package_id` and `package`.
  The site's `library` and `function.function` SHALL equal the `package`
  (the dependency's name) and `node` of the FSpec FR-322
  `dependency_reference` term every call of that function in the unit
  lowers to. That term carries no `package_id`; the declaring package's
  `package_id` is bound by the equality with the library's own compile.
- An operation selection whose model alias or owner does not
  resolve to a declaration of the package, whose operation resolves to no operation, or that no
  clause or attempt of the unit names (FR-105 emits no frame for it) SHALL
  refuse `CallSiteRefusal::UnknownOperation`, pairing the `OperationName`
  with the compiled package's own `package_id` (FR-088-AC-6).
- A broken invariant -- a resolved function's own node is not itself a
  function node, its parameter count disagrees with its checked signature,
  or a declared parameter or clause name is not itself a valid
  `Identifier` -- SHALL refuse `CallSiteRefusal::Fault(InternalFault)`.
- `CallSiteRefusal::code` SHALL return each refusal's code from the closed
  catalog `ReplayRefusal::code` (FR-098) draws on, the same code `replay`
  gives the same refusal: `Compile`, `ModelIntake`, `Import` and
  `Dependency` the code of the compile, intake, import-resolution or
  library refusal they carry, as `ReplayRefusal::Recompile` does;
  `DependencyInput` its `DependencyInputRefusal::code`; `UnknownFunction`,
  `UnknownOperation`, `UnknownClause` and `UnknownImportedFunction`
  `missing_declaration`; `UnknownImport` `missing_import`;
  `NotAnOperationOwner` `invalid_model_binding`; `AmbiguousOperation`
  `ambiguous_declaration`; `NotImportable` `ill_typed`; and `Fault`
  `runtime_invariant`. Each variant other than `Fault` carries the code of
  the refusal it was built from rather than only its rendered message.
- The settlement of a refusal is keyed on timing, by the terminal mapping
  ADR-013 C-09 owns (FSpec FR-331). A `CallSiteRefusal` other than `Fault`
  refuses the obligation's own input before any backend run, so it settles
  `TerminalValue::Declined` with cause `ProofRefusalCause::InvalidInput` for
  every such variant (`Compile`, `ModelIntake`, `DependencyInput`, `Import`,
  `Dependency`, `UnknownFunction`, `UnknownOperation`, `UnknownClause`,
  `NotAnOperationOwner`, `AmbiguousOperation`, `UnknownImport`,
  `UnknownImportedFunction`, `NotImportable`) and
  its own code (`CallSiteRefusal::code`) as `DeclineCode::Fsl(code)`, which
  `TerminalValue::from(&CallSiteRefusal)` builds. `DeclineCode` carries an FSL catalog code (`DeclineCode::Fsl`) or a STD-001 registry code (`DeclineCode::Std001`, IR's `kani_*` codes among them); a code is never remapped from one registry onto the other, the `Std001` arm records no issuer, and it refuses no unregistered code (`Std001Code`'s own form check is all). A `ReplayRefusal` after a
  backend run (the replay of a refutation) is no refusal of the obligation's
  input: it settles `TerminalValue::Inconclusive` with
  `InconclusiveCause::ReplayRefused` carrying its code, which
  `TerminalValue::from(&ReplayRefusal)` builds. A `Fault` of either,
  `CallSiteRefusal::Fault` or `ReplayRefusal::Fault` (and
  `ReplayRefusal::Admission` with `AdmissionFailure::Fault`), settles
  `failed` (`TerminalValue::Failed`).
- `call_site` SHALL read no path, environment variable, clock or search
  location, and SHALL give the same result for the same input.

### Request-only frame replay preparation

The documented `fsl_replay` facade SHALL expose the following entry beside
`call_site`, using its existing facade types:

```rust
pub fn prepare_frame_replay_selection<'request>(
    request: &'request ReplayRequestWire,
    caller: &CallerLimits,
    cancel: &Cancel,
) -> Result<PreparedFrameReplaySelection<'request>, FrameReplayPreparationRefusal>;
```

The preparation SHALL borrow the original request unchanged and use the native
replay preparation owners, rather than compiling a second selection with
`call_site`'s default limits. It SHALL accept no expected value or secondary
selector and perform no backend dispatch or evaluation.

Before parsing any document, preparation SHALL perform the original native
request byte admission under `caller.replay` (FR-071). It SHALL then construct
the existing neutral `ModelPackageInput` from the request's original document
channel, preserving source provision separately. It SHALL reject repeated outer
source keys and repeated domain `package.identity` values even when their bytes
are identical. A state document absent from `byte_provision` SHALL be admitted;
when provisioned, it SHALL agree with the provision's two source labels and
bytes. Domain packages SHALL be keyed by their own `package.identity`, not
outer labels or a version. Neutral intake SHALL leave unselected packages
semantically unread; selected packages retain the native model reader's refusals.
Neutral parsing SHALL preserve the existing FR-056-AC-13/14 exact-number
admission on original lexemes in source order before canonical or serde tree
conversion, including typed escaped document pointers, the first finite inexact
number and the precedence of an out-of-range non-finite double over an earlier
finite inexact number. Accepted neutral values SHALL retain the original
canonical conversion. Sharing this parser SHALL preserve the product intake
adapter and its probability-checker consumer's values and typed refusals.

Preparation SHALL use the original source/dependency closure and native proved
package admission, preserving both unit and dependency clock namespaces,
refinement internals, check modes and function modes. It SHALL honor the actual
native I2/external-package read, source, check and emission allowances under
caller preparation ceilings, retaining genuine checked and emitted evidence.
The same supplied `Cancel` SHALL be polled during byte admission, document and
source rows, native stages and association walks.

Preparation SHALL validate requested setting names and shapes without replacing
raw accounting limits from a stage accounting entry or denying a requested
proving budget merely because it exceeds caller grants. The consumer compares
the original request with its expected value before requested-budget admission;
preparation SHALL preserve every raw accounting and stage value for that step.

For a frame target, preparation SHALL require the native target sentinels
`arguments = false`, `occurrence_key = None` and `over = None`. The request
supplies the operation target and mandatory full native obligation (node, model
and ordinal); it supplies no frame occurrence selector. Preparation SHALL derive
the full frame occurrence from the genuinely checked frame and its generated
origin, and associate that selected site and the request's operation/obligation
with the unique original admitted proved package anchor and frame. The site
SHALL retain the original declaring owner, including inherited operations.
An absent matching proved item, wrong-family, ambiguous or differing
requested/selected identities
SHALL refuse without deriving any identity from an expected value.

`PreparedFrameReplaySelection<'request>` SHALL have a private constructor, no
`Clone` implementation, and own the neutral models, admitted proved package and
genuine checked/emitted preparation owners while borrowing only the request.
Its documented methods SHALL be:

```rust
pub fn request(&self) -> &'request ReplayRequestWire;
pub fn site(&self) -> &OperationSite;
pub fn proved_package(&self) -> &filament_contract_model::CheckedPackageV2;
pub fn proved_anchor(&self) -> &filament_contract_model::CheckedNodeId;
pub fn proved_frame(&self) -> &filament_contract_model::CheckedNodeId;
pub fn model_inputs(&self) -> &ModelPackageInput;
pub fn into_model_inputs(self) -> ModelPackageInput;
```

The consuming transfer SHALL end the request borrow and return the same owned
neutral models, allowing the caller to move the original request into frame
execution without cloning it or repeating intake. No caller-limit or external
model-input lifetime SHALL escape through the result.

`FrameReplayPreparationRefusal` SHALL be the closed typed sum
`Native(Box<ReplayRefusal>)`, `Selection(Box<CallSiteRefusal>)`,
`Association` carrying a typed reason and original requested/selected facts,
and `Cancelled(CancelCause)`. Native refusal payloads SHALL remain unchanged;
association refusal denotes invalid supplied input. Supplied-token polls SHALL
retain the original cancellation cause, without message parsing, a default
fault or a successful mismatch value. This contract adds no cancellation
promise during frame execution.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-121-AC-1 | For a unit declaring one Boolean predicate `p(x: Int[0, 9]): Boolean`, `call_site` over `p` returns `parameters` holding exactly one pair, its `Identifier` equal to `x`, and its `WireNodeId` is the one `replay` accepts: a `ReplayRequestWire` keyed by that exact pair does not refuse `UnknownParameter` or `UnboundParameter`. | Test (TC-516) |
| FR-121-AC-2 | A function selection naming no declared function of the compiled package refuses `CallSiteRefusal::UnknownFunction`, pairing the `QualifiedName` with the compiled package's own `package_id`, never a bare `QualifiedName`. | Test (TC-516) |
| FR-121-AC-3 | For FR-108's ConfigVersion unit with its domain package supplied, an operation selection of `Config::ConfigVersion::attemptUpdate` returns the compiled package's `package_id`, the unit's one `operation_anchor` and one `frame` node id, a `frame_occurrence` equal to the key built through the facade as `OccurrenceKey::new(frame, Origin::new(Role::new("generated"), 0))`, and exactly one clause: `VersionAdvances`, at its `postcondition` `state_clause` node and that node's `claim` occurrence at ordinal 0. Neither invariant of the unit is returned. | Test (TC-516) |
| FR-121-AC-4 | For a unit importing a library, `call_site` with a `DependencyInput` supplying that library returns a `package_id` and parameter pair such that a `ReplayRequestWire` carrying the library as its `dependencies` entry (`{identity, sources}`, no `package_id`) and keyed by the returned `package_id` and pair, replays and agrees; with no dependency input the same unit refuses `CallSiteRefusal::Import`. | Test (TC-516) |
| FR-121-AC-5 | An operation selection whose model alias, object type or operation does not resolve refuses `CallSiteRefusal::UnknownOperation`, pairing the `OperationName` with the compiled package's own `package_id`. | Test (TC-516) |
| FR-121-AC-6 | For the ConfigVersion unit over a domain package also declaring `probe`, with a precondition `AttemptPre` on `attemptUpdate` declared before `VersionAdvances` and a postcondition `ProbeUnchanged` on `probe`, the `attemptUpdate` selection's `clauses` are exactly `AttemptPre` then `VersionAdvances`, and the `probe` selection's are exactly `ProbeUnchanged`, at a different `frame` node. | Test (TC-516) |
| FR-121-AC-7 | For the same domain package with no clause of the unit naming `probe`, the `Config::ConfigVersion::probe` selection refuses `CallSiteRefusal::UnknownOperation`, pairing the `OperationName` with the compiled package's own `package_id`. | Test (TC-516) |
| FR-121-AC-8 | For the AC-6 unit, a clause selection of `ParentOrder`, `NoCycle`, `AttemptPre` and `VersionAdvances` each returns the compiled package's `package_id` and the clause's own `state_clause` node -- the two invariant nodes for the invariants, the precondition node for `AttemptPre`, a postcondition node for `VersionAdvances` equal to the `attemptUpdate` selection's entry -- at `OccurrenceKey::new(node, Origin::new(Role::new("claim"), 0))`. `Absent` and the function name `sameIdentity` each refuse `CallSiteRefusal::UnknownClause`, pairing the `ClauseName` with the package. | Test (TC-516) |
| FR-121-AC-9 | The AC-6 unit with no domain package supplied refuses `CallSiteRefusal::ModelIntake` with the alias `Config`. | Test (TC-516) |
| FR-121-AC-10 | For the AC-4 unit, a `DependencyInput` supplying the imported library from a source with the unit's own authority and identity refuses `CallSiteRefusal::DependencyInput`, carrying `DependencyInputRefusal::SharedOwner` with `first` the unit, `second` the library and that shared authority and identity. | Test (TC-516) |
| FR-121-AC-11 | For the AC-4 unit, a `DependencyInput` supplying the imported library from source bytes that do not parse refuses `CallSiteRefusal::Dependency`, its `path` exactly that library's identity. | Test (TC-516) |
| FR-121-AC-12 | A `CallSite`'s `package` equals the S4 emitter's bytes for the same compile, and its `name` member equals the exact input package identity as UTF-8 bytes; `CallSite.package_id` carries that same identity. For input identity `test:clocks-program`, the emitted `name` and `package_id.as_str()` are both exactly `test:clocks-program`. The identity is not derived from the package contents. | Test (TC-516) |
| FR-121-AC-13 | From outside the crate, a `DeclaredDomain` over an integer range on a parameter node `call_site` returned is built through `fsl_replay`'s root paths alone (`ProofBound`, `DomainKey`, `FiniteBound`, `Integer`), its kind is `FiniteBoundKind::IntegerRange` and its interval equals the `IntegerInterval` built there; an inverted range refuses `EmptyFiniteBound::InvertedIntegerRange` through `FiniteBound::integer_range` and `EmptyInterval` through `IntegerInterval::new`. | Test (TC-516) |
| FR-121-AC-14 | `CallSiteRefusal::code` returns `missing_declaration` for AC-2's `UnknownFunction`, AC-5's `UnknownOperation` and AC-8's `UnknownClause`; for AC-9's `ModelIntake`, AC-10's `DependencyInput`, AC-11's `Dependency` and AC-4's `Import`, the code `ReplayRefusal::code` returns when `replay` is given the same unit, packages and dependency input; and for a unit with a syntax error, `Compile` carrying the same code as the `ReplayRefusal::Recompile` `replay` returns for it. | Test (TC-516) |
| FR-121-AC-15 | Worked example. For a unit declaring `p(x: Int[0, 9]): Boolean { x < 5 }` and `q(x: Int[0, 9]): Boolean { x < 5 }`, the `FunctionSite` for `p` carries `function` equal to the compiled graph's `function` node whose `declaration` is `p`, and `declaration` equal to `OccurrenceKey::new(function, Origin::new(Role::new("declaration"), 0))`. With a CG obligation kind and `arguments` `[(x's parameter node id, [0, 9])]`, these are the members of `p`'s ADR-013 O-09 function-contract obligation preimage. `q`'s `FunctionSite` has the same `parameters` (one shared parameter node) and a different `function`, so the two obligations differ. Recompiling the unit with a comment and blank lines inserted before `p` gives `p` the same `function` and `declaration`. Over the AC-6 unit, `sameIdentity`'s `function` equals no `ClauseSite` `node` returned for `attemptUpdate`, `probe` or any AC-8 clause selection. | Test (TC-516) |
| FR-121-AC-16 | A `ReplayRefusal` that is no fault, such as `UnboundParameter`, maps by `TerminalValue::from(&ReplayRefusal)` to `TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(code))` with `code` equal to `ReplayRefusal::code` for it, and category `inconclusive`; `ReplayRefusal::Fault` and `ReplayRefusal::Admission` with `AdmissionFailure::Fault` map to `TerminalValue::Failed`. | Test (TC-516) |
| FR-121-AC-17 | A `CallSiteRefusal` other than `Fault`, such as `Compile` or `UnknownFunction`, maps by `TerminalValue::from(&CallSiteRefusal)` to `TerminalValue::Declined { cause: ProofRefusalCause::InvalidInput, code: DeclineCode::Fsl(code) }` with `code` equal to `CallSiteRefusal::code` for it, and category `refusal`; `CallSiteRefusal::Fault` maps to `TerminalValue::Failed`. | Test (TC-516) |
| FR-121-AC-18 | For the ConfigVersion domain package plus `Sub`, a subtype of `ConfigVersion` declaring `zeta` then `alpha`, a field selection returns `DomainKey::Node` on `ConfigVersion`'s own `object_type` node with path `[0]` for `parent` and `[1]` for `versionNumber`, the same `[1]` key for `versionNumber` named through `Sub`, and on `Sub`'s own `object_type` node `[0]` for `alpha` and `[1]` for `zeta`; each node equals the one the compiled graph's lowering keyed for that type. `Config::Sub.nope`, `Config::ConfigVersion.alpha`, `Config::Nope.parent` and `Nope::Sub.alpha` each refuse `CallSiteRefusal::UnknownField` (code `missing_declaration`), pairing the `FieldName` with the package. | Test (TC-516) |
| FR-121-AC-19 | For the AC-18 domain package and a unit with no clause on `Sub`, so that the compiled graph holds no `Sub` node, `Config::Sub.alpha`'s domain key equals the one returned for the AC-18 unit. | Test (TC-516) |
| FR-121-AC-20 | For the ConfigVersion unit, the field key of `parent` (ordinal 0 under `ConfigVersion`) differs from the `config_history` population key its clauses' requirement records carry (ordinal 0, member type `ConfigVersion`), which is a `DomainKey::Population` on the same node. | Test (TC-516) |
| FR-121-AC-21 | For the AC-18 domain package with a second population `aaa_subs` of `Sub` declared after `config_history`, a population selection returns `DomainKey::Population` with `ConfigVersion`'s node and ordinal 1 for `config_history` -- equal to the one population key every requirement record of the unit's `ConfigVersion` clauses carries -- and with `Sub`'s node and ordinal 0 for `aaa_subs`. | Test (TC-516) |
| FR-121-AC-22 | `Config::nope`, `Nope::config_history` and `Config::ConfigVersion` (an object type, not a population) each refuse `CallSiteRefusal::UnknownPopulation` (code `missing_declaration`), pairing the `PopulationName` with the compiled package's own `package_id`. | Test (TC-516) |
| FR-121-AC-23 | For FR-121-AC-18's domain package (`Sub` a subtype of `ConfigVersion` declaring no `attemptUpdate` of its own) and the ConfigVersion unit, the `Config::ConfigVersion::attemptUpdate` selection's `frame_operation` is `{Config::ConfigVersion, attemptUpdate}`, and the `Config::Sub::attemptUpdate` selection's is the same `{Config::ConfigVersion, attemptUpdate}`, not `Config::Sub`, with `anchor`, `frame` and `frame_occurrence` equal to the `ConfigVersion` selection's. | Test (TC-516) |
| FR-121-AC-24 | Over FR-103-AC-10's domain package (`Sub.size` declares `redefines` `ConfigVersion/size`) and a unit with a postcondition on each of `Config::ConfigVersion::size` and `Config::Sub::size`, the `Config::Sub::size` selection's `frame_operation` is `{Config::Sub, size}`, not `{Config::ConfigVersion, size}`, and its `frame` differs from the `Config::ConfigVersion::size` selection's, whose `frame_operation` is `{Config::ConfigVersion, size}`. | Test (TC-516) |
| FR-121-AC-25 | Over FR-104-AC-10's package (process `Flow` declaring `go`) and its unit with `P`, `Q` and `I`, the `Config::Flow::go` selection returns an `OperationSite` whose `frame_operation` is `{Config::Flow, go}`, whose `anchor` and `frame` are FR-105-AC-8's `operation_anchor` (context the `Flow` `model`/`process` node) and `frame` nodes, whose `frame_occurrence` is that frame's `generated` occurrence, and whose `clauses` are exactly `P` then `Q`. A `Config::Flow::stop` selection, naming no operation of `Flow`, refuses `CallSiteRefusal::UnknownOperation` (code `missing_declaration`). | Test (TC-1162) |
| FR-121-AC-26 | Over TC-1045's package (TC-1040's state machine `OrderLifecycle` declaring `place`, and `ExpressLifecycle` specializing it) and TC-1040's unit, the `M::OrderLifecycle::place` selection returns an `OperationSite` whose `frame_operation` is `{M::OrderLifecycle, place}`, whose `anchor` is the `operation_anchor` node whose `context` is the `OrderLifecycle` `model`/`state_machine` node (not a `model`/`object_type` node), whose `frame` is that operation's `frame` node and `frame_occurrence` its `generated` occurrence, and whose `clauses` are exactly `PlaceRequires` then `FlagsPlaced`. The `M::ExpressLifecycle::place` selection, an inherited operation, returns `frame_operation` `{M::OrderLifecycle, place}` with the same `anchor`, `frame` and `frame_occurrence`. A domain package whose `OrderLifecycle` declares `place` that no clause or attempt of the unit names refuses `CallSiteRefusal::UnknownOperation`. | Test (TC-1162) |
| FR-121-AC-28 | For the ConfigVersion domain package plus a record value type `Span` declaring `lo: Integer` then `hi: Int[0, 9]` and an object type `Box` whose fields are `span: Span`, `tags`, an unbounded collection of `Integer`, and `note`, an optional `Span`, a field selection of `Config::Box` returns `DomainKey::Node` on `Box`'s `object_type` node with paths: `[0, 1]` for `span` with no steps; `[0, 1, 0]` for `span` with `[Field(lo)]` and `[0, 1, 1]` with `[Field(hi)]`; `[0, 2]` for `tags` and `[0, 2, 0]` with `[Element]`; `[0, 0]` for `note` with no steps and `[0, 0, 0, 1]` with `[Payload, Field(hi)]`. `FieldName::new` and `FieldName::nested` with no steps give equal keys. `span` with `[Field(mid)]`, `[Element]` or `[Field(lo), Element]`, `tags` with `[Payload]` and `note` with `[Field(lo)]` each refuse `CallSiteRefusal::UnknownField` (code `missing_declaration`), pairing the `FieldName` with the package. | Test (TC-516) |
| FR-121-AC-29 | For a domain package whose record `Node` declares `value: Integer` then `next`, an optional `Node`, and whose object type `List` declares one field `head: Node`, `Config::List.head` with `[Field(next), Payload]` reaches `Node` again and returns path `[0, 0]`, where `Node` was first entered: the `Recursive` domain key ADR-014 §4's extent walk gives `Node` under `head`, equal to `head`'s key with no steps. `[Field(value)]` returns `[0, 0, 0]`, and `[Field(next), Payload, Field(value)]` refuses `CallSiteRefusal::UnknownField`. With a union `Shape` declaring member `Circle(r: Integer)` then `Rect(w: Integer, h: Int[0, 9])`, and an object type `Figure` whose one field is `shape: Shape`, `Config::Figure.shape` with `[Member(Rect, 1)]` returns `[0, 0, 2]` and with `[Member(Circle, 1)]` refuses `CallSiteRefusal::UnknownField`. | Test (TC-516) |
| FR-121-AC-27 | An operation selection whose owner names a record value type, an event type, an enum, a persistence interface or a population of the package refuses `CallSiteRefusal::NotAnOperationOwner` (code `invalid_model_binding`, message leading with `invalid_model_binding/malformed-declaration`); over a package where `C` specializes `A` and `B`, each declaring `touch` with a clause of the unit on each, the `M::C::touch` selection refuses `CallSiteRefusal::AmbiguousOperation` (code `ambiguous_declaration`, message leading with `ambiguous_declaration/ambiguous-name`), although `C` has no frame for `touch`; each pairs the `OperationName` with the compiled package's own `package_id` and maps by `TerminalValue::from(&CallSiteRefusal)` to `Declined` with `InvalidInput` and its code. | Test (TC-1162) |
| FR-121-AC-30 | For AC-15's `p` and `q`, each `FunctionSite::obligation_identity()` returns a borrowed FSL-issued `ObligationIdentity` whose node is its own checked function node, model is `None`, and ordinal is its `declaration` occurrence ordinal 0. The two identities differ even though the parameter node is shared; inserting a comment and blank lines before `p` leaves `p`'s identity equal. | Test (TC-516) |
| FR-121-AC-31 | For AC-3's selected operation, `OperationSite::obligation_identity()` returns a borrowed FSL-issued `ObligationIdentity` whose node is the selected frame node, whose model is the selected model's domain package identity, and whose ordinal is the frame's `generated` occurrence ordinal. An inherited selection of the same frame yields the same identity; two distinct frames yield different identities. | Test (TC-516) |
| FR-121-AC-32 | For TC-444 step 7's library and unit -- `test/units` declaring `function big using v(x: Int[0, 9]): Boolean pure { x > 5 }`, here also `function small using v(x: Int[0, 9]): Boolean pure { x < 2 }`, and the unit importing it `as u` and declaring `function q using v(x: Int[0, 9]): Boolean pure { u::big(x) }` -- with the `DependencyInput` supplying `test/units`, the `ImportedFunctionName` `{test/units, big}` returns an `ImportedFunctionSite` whose `library` and `function.function` equal the `package` (the name `test/units`) and `node` of the `dependency_reference` callee term of `q`'s call in the `CallSite`'s own `package` bytes, and whose `function.parameters` hold exactly one pair, its `Identifier` `x`. The `function` equals, member for member, the `FunctionSite` a `QualifiedName` `big` selection returns from `call_site` over `test/units`'s own source with package name `test/units` and an empty `DependencyInput`, and the site's `package_id` and `package` equal that call's `CallSite` `package_id` and `package`. The `CallSite`'s own `package_id` is the unit's and differs from the site's `package_id`. `{test/units, small}`, which the unit never calls, returns `small`'s site by the same equality with the standalone compile. | Test (TC-516) |
| FR-121-AC-33 | From the AC-32 answer alone, a `ReplayRequestWire` with package name `test/units`, whose package reference is the site's `package_id` with `test/units`'s one source and no `dependencies` entry, keyed by the site's one parameter pair with `x = 3`, replays `big` (`x > 5`) and agrees with the value `false`; it does not refuse `UnknownParameter`, `UnboundParameter` or for its `package_id`. | Test (TC-516) |
| FR-121-AC-34 | For the AC-32 unit with its own `function big using v(x: Int[0, 9]): Boolean pure { x < 2 }` added, `{test/units, big}` returns the library's `function` node (the `dependency_reference` `node` of `q`'s call), which differs from the `function` the `QualifiedName` `big` selection returns for the unit's own `big`; neither selection answers with the other's node. | Test (TC-516) |
| FR-121-AC-35 | For the AC-32 unit, `{test/other, big}` with `test/other` also supplied but imported by no `import`, `{test/absent, big}` naming no supplied library, and, for a unit importing only `test/wrap` whose source imports `test/units`, `{test/units, big}` (a transitive-only library) each refuse `CallSiteRefusal::UnknownImport`, pairing the `ImportedFunctionName` with the unit's compiled package's own `package_id`, with code `missing_import` and a message leading with `missing_import/missing-selection`; each maps by `TerminalValue::from(&CallSiteRefusal)` to `Declined` with `InvalidInput` and its code. | Test (TC-516) |
| FR-121-AC-36 | For the AC-32 unit, `{test/units, nope}` refuses `CallSiteRefusal::UnknownImportedFunction` (code `missing_declaration`, message leading with `missing_declaration/missing-name`), pairing the `ImportedFunctionName` with `test/units`'s `package_id`. With `test/units` also declaring a record `R` and `function pick using v(r: R): Boolean pure { true }`, `{test/units, pick}` refuses `CallSiteRefusal::NotImportable` (code `ill_typed`, message leading with `ill_typed/operator-ineligible`), paired with `test/units`'s `package_id`. | Test (TC-516) |
| FR-121-AC-37 | For FR-577-AC-3's unit (the bank withdrawal postcondition with no precondition), `call_site` refuses `CallSiteRefusal::Compile` whose `region` is `Some`, names the unit's source and spans exactly the byte offsets of the text `pre(self.balance) - amount`, and whose `code` is `undefined_expression`. | Test (TC-1416) |
| FR-121-AC-38 | `call_site` over a program that imports a library whose `temporal` clause `Late` writes clock `plant-ms`, with `clocks` holding the member `plant-ms`, returns the site of a library function and a package whose `temporal_bindings` hold the `plant-ms` row; a `replay` of that site recompiles under those rows and gives the function's value; with an empty `clocks`, `call_site` refuses `MissingTemporalClockSelection` naming `Late`. | Test (TC-444) |
| FR-121-AC-39 | With a frame target carrying `arguments = false`, `occurrence_key = None` and `over = None` and the mandatory full obligation, the documented request-only entry prepares a genuine source-backed selection and returns the original request by reference, declaring operation site and unique admitted proved anchor/frame. The full frame occurrence equals that derived from the checked frame and generated origin; an inherited operation retains its original declaring owner. No expected value, backend dispatch or evaluation is needed. | Test |
| FR-121-AC-40 | Original native request admission at its exact byte ceiling reaches document intake; one byte below refuses with the original byte-bound payload before an unread malformed document is parsed, including when the oversized bytes occur only in the separate document channel (FR-071-AC-35). | Test |
| FR-121-AC-41 | Original model and state documents prepare under their distinct identity domains; a state document absent from `byte_provision` is admitted, while same-label/different-content and same-content/different-label state/provision disagreement refuses. Repeated outer source keys and package identities refuse even with identical bytes. Shared neutral parsing and the product/probability adapters preserve FR-056-AC-13/14: source-ordered inexact numbers at `/b` then `/a/0` report `/b`; escaped keys retain typed escaped pointers; an out-of-range double retains its precedence over an earlier finite inexact number; admitted exact controls yield the same canonical neutral value. A semantically invalid unselected neutral package remains unread while selecting it returns the native reader refusal. | Test |
| FR-121-AC-42 | Source/dependency closure, both clock namespaces, unit/library refinement internals and recorded check/function modes reach the original native preparation. Native proved-package/read, source, check and emission exact/one-short controls retain their original typed refusals and genuine check/emission evidence. | Test |
| FR-121-AC-43 | Cancellation before measurement, during row traversal, during native preparation and during association returns the supplied token's original cause with no partial selection. | Test |
| FR-121-AC-44 | Independently setting frame-target `arguments = true`, a populated `occurrence_key` or a populated `over` refuses through the original native target rules. With valid sentinels, a wrong-family mandatory obligation, a differing model or ordinal, a mismatching operation/obligation pair, absence of a matching proved anchor/frame item and an ambiguous operation refuse through the appropriate typed native, selection or association arm. The positive full occurrence is checked-derived; no E-derived identity can make a mismatch succeed. Omission of a raw obligation member belongs to transport, not this typed entry. | Test |
| FR-121-AC-45 | Preparation leaves raw accounting and stage entries unchanged, including an accounting-counter stage replacement and requested proving values above caller grants; an above-grant proving value alone is not an early requested-budget denial. Native work still uses caller preparation ceilings. | Test |
| FR-121-AC-46 | An outside-crate caller uses the documented facade and getters, consumes `into_model_inputs`, then moves the original wire into existing frame execution without a clone or repeated intake. Public construction and cloning of the opaque preparation owner fail to compile. | Test |

## Dependencies

- Consumer facts (FSpec FR-661, bound in FR-761): `CF-CG-01` (`fsl_replay::call_site`), `CF-CG-02` (`ImportedFunctionSite::library`, `package` and `function`) and `CF-CG-03` (`FunctionSite::obligation_identity`, `OperationSite::obligation_identity`).
- [FR-027](FR-027-export-compiled-native-package.md): the spine compile
  `call_site` runs.
- [FR-088](FR-088-clause-name-and-type-identity.md): no identity treats a
  bare name as sufficient; `UnknownFunction` and `UnknownOperation` pair it
  with the package it was looked up in (FR-088-AC-6, TC-258).
- [FR-098](FR-098-execute-a-replay-request.md): the replay facade
  `call_site` is a second entry of, and the parameter node id derivation it
  shares.
- [FR-105](FR-105-emit-state-nodes.md): the `state_clause`,
  `operation_anchor` and `frame` nodes an operation selection names.
- [FR-115](FR-115-run-an-operation-frame-over-an-invocation.md): the
  typed `OperationName` resolution an operation selection shares.
- [FR-116](FR-116-replay-a-frame-counterexample.md): the frame
  counterexample whose anchor, frame and occurrence an `Operation`
  selection supplies, and the `frame_operation` replay target it reads.
- FSpec AD-006 (original and effective declaration identities) and FSpec
  FR-323 (the `frame_operation` replay target); CG FR-024 builds a frame
  packet's `frame_operation` from the `OperationSite` and refuses without
  it.
- [ADR-011](../decisions/ADR-011-stage-dag-and-dependency-architecture.md)
  §6.1, §3 FB-05, T-12 rule (a).
- ADR-013 O-07, O-09 (the function-contract obligation identity whose
  subject members a `FunctionSite` carries), O-25, C-11, TK-01.
- [FR-092](FR-092-key-type-parameter-and-declared-nodes.md): the
  `function` node a `FunctionSite` names.
- [ADR-012](../decisions/ADR-012-semantic-family-extension-contracts.md)
  §15.4, §15.7: the state field and population domain keys.
- [ADR-015](../decisions/ADR-015-compile-and-replay-against-dependencies.md)
  D-1 (the dependency input and the closure compile an imported-function
  selection reads, and step 3's `missing_import`/`missing-selection` pair
  `UnknownImport` uses), D-3 (the `LibraryName` it names a library by)
  and D-5 (the package-independent signature an imported function has, and
  the call lowering to a `dependency_reference` term).
- FSpec FR-322: `dependency_selections`, the direct imports an
  imported-function selection resolves among, and the members of the
  `dependency_reference` term (`package`, the dependency's name, and
  `node`) the site's `library` and `function` equal.

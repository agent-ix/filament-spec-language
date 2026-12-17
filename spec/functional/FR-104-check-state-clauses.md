---
id: FR-104
title: "Check state clauses at S3 and record their requirements"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-003
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-012
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-014
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-062
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-057
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-097
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-102
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-103
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-105
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-380
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-391
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-093
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-577
    type: references
  - target: ix://agent-ix/filament-specification/FR-153
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-149
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-043
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-010
    type: references
  - target: ix://agent-ix/filament-specification/FR-341
    type: references
---
# FR-104: Check state clauses at S3 and record their requirements

## Description

When S2 admits a `StateClauseForm` (FR-102), the FR-091 assembler SHALL
resolve its profile alias, context type, operation for a `pre` or `post`
clause, and population domains. It SHALL refuse an unresolved or ambiguous
name at its span (see "Resolution"). The `ProtocolClause` family SHALL type
the body as a Boolean under its clause kind. It SHALL bind `self`, `result`,
the operation's parameters and `pre(e)` as FSpec's state contract states, and
qualify every model read by its observation. It SHALL produce one checked
state clause with its identity or a refusal with a catalog code. Its
`requirements` hook SHALL return one `operation-contract` record per clause
and per frame (ADR-012 §2, §15.7; FR-057).

## Inputs

- A `StateClauseForm`; the assembled `PackageDeclarations` with the
  operations FR-103 admits; `CheckContext` (ADR-012 §2).
- `fsl_replay::spine::check` accepts a
  `StateClauseExecutionPoints` (`BTreeMap<String, filament_contract_model::ExecutionPoint>`) keyed by each authored FSL state
  clause's exact declared name. Its values are the accepted points from
  `ClauseBinding.execution_point`; FR-105 defines their existing V2 carrier.
  The ordinary `spine::check` entry point supplies an empty map.
- The native route using `CheckBindings` and `ClauseBinding` in
  `src/checking.rs` remains a complete, no-extra-entry mapping. FR-105 owns
  the accepted `ClauseBinding.execution_point` carrier and TC-049 exercises
  the native mapping. After that route validates its `Vec<ClauseBinding>`, the
  adapter selects the binding whose exact `name`
  matches each FSL `StateClauseForm.name` and projects its
  `execution_point` into `StateClauseExecutionPoints`; it does not weaken or
  replace native completeness validation. The map is partial only relative to
  FSL state clauses with no accepted native binding.

## Outputs

- A checked state clause: its kind, its context object type, its operation
  (for `pre` and `post`), its checked Boolean body with each model read's
  observation, its accepted execution point when one was supplied, its node
  identity and its `claim` occurrence (ADR-013 O-07, O-09), recorded in the
  `CheckedGraph` under its declared name.
- One `Requirements` record per clause, and one per frame of an operation
  that at least one `pre` or `post` clause, or protocol attempt (FR-114),
  of the unit names.
- Or a refusal with a family cause and catalog code, or
  `StageFailure::Limit`.

## Behavior

### Resolution

The S2 assembler performs every resolution this section describes, exactly
as it does a function's alias and declarations (FR-091): the `ProtocolClause`
family `check` reads the resolved context, operation and population domain(s)
off the assembled declaration rather than re-resolving them. A `reaches`
target's population is the one exception: its type is unknown before the
body is typed, so S3 resolves and refuses it (see "Requirements").

- S3 SHALL perform its existing clause/function name ambiguity checks
  (ADR-012 §15.4) before validating `StateClauseExecutionPoints`. Each map key
  SHALL then resolve to exactly one authored `StateClauseForm`; an unknown or
  non-clause key SHALL refuse `missing_declaration`/`missing-name` at the
  check unit's source-start region, before lowering or minting clause
  identity. A `BTreeMap` cannot contain duplicate keys. The native
  `CheckBindings` validator SHALL continue to reject duplicate names or
  qualified identities at the native check source-start region before
  projecting to the map. A clause with no entry has no accepted point; S3
  SHALL NOT infer, synthesize, or default a point from its kind, operation,
  profile, or body.
- For an `invariant` or `constraint`, an accepted point SHALL be an
  initialization or handler point. For a `pre` clause it SHALL be a pre point;
  for a `post` clause it SHALL be a post point. For either operation clause,
  the point's operation name SHALL equal the operation member authored in
  `on M::T::op`, after that member resolves to the operation declaration. Any
  inapplicable variant or mismatched operation name SHALL refuse
  `invalid_model_binding`/`malformed-declaration` at the authored clause
  name's span, with no checked clause or node identity (FSpec FR-341 step 4).
  This input does not alter FSpec's accepted `ExecutionPoint` contract or its
  V2 carrier in FR-105.
- A point-bearing `pre` or `post` clause SHALL not be eligible for a derived
  state-transition node; a clause without a supplied point retains the
  eligibility FR-105 defines (FR-105-AC-16).

- The assembler SHALL resolve the `using` alias to one of the unit's profile
  selections, exactly as it does for a function (FR-091).
- If `M` names no `model` declaration of the unit, or `T` no object type,
  state machine or process of its package, then the assembler SHALL refuse
  `missing_declaration`/`missing-name` at the name.
- A one-segment context `T` or operation `T::op` names an object type the
  unit's own source declares (FR-569). The assembler SHALL resolve it among
  the unit's source object types only, and `M::T` among the selected domain
  packages only; neither falls back to the other. A one-segment `T` that names
  no source object type SHALL be refused `missing_declaration`/`missing-name`
  at the name. Every other rule of this section applies to a source-declared
  context and operation as written for `M::T` and `M::T::op`.
- The context `M::T` of a clause is the declaration `T` names, whichever of
  the three it is, and a process is a context as an object type is. The
  `self` of a clause on a process is one run of it (FSpec FR-208): a
  `Reference<M::T>` to the run, whose declared object identity roots the
  clause's receiver path (FR-107), so an invariant on a process holds for
  every run of its population at `current` and a `pre` or `post` clause of a
  process operation reads the run the operation is called on, as one on an
  object type reads its object. An operation `op` a process declares
  (FR-103) is resolved, anchored and framed as an object type's operation is
  (FR-105): its anchor and frame are the ones every clause and attempt that
  names it share, the anchor's `context` is the node of the process that
  declares `op` (`model`/`process`), and the frame is the operation's
  `OperationEffect` as FR-103 and FR-154 admit it. No scoped frame is built
  for a process operation: intake refuses its receiver-scoped members
  (`modifies_receiver`, `deletes_receiver: true`) at the member
  (FR-154-AC-8), so the frame a clause names holds only `every-object` `modifies`
  entries, `creates`, `deletes` and `deletes_parameters` entries, and no
  clause can name a process operation whose frame holds a receiver-scoped
  entry. The anchor context of an operation of a state machine is the node of
  the state machine in the same way, with `self` the machine's context
  (FR-107).
- If a `pre` or `post` clause's `op` names no operation of `M::T`'s effective
  view (FR-103), then the assembler SHALL refuse `missing_declaration`/
  `missing-name` at `op`.
- An operation `op` resolves through `M::T`'s ancestry (FR-103, FR-081's
  effective view, "visible on a subtype through FR-081's effective view, as a
  field is"): a declaration a more derived type of the view makes hides one
  an ancestor makes, and the declaring type it keeps may differ from `T`. If
  `op` names operations of two or more ancestors and neither declaring type
  is more derived than the other, then the assembler SHALL refuse
  `ambiguous_declaration`/`ambiguous-name` at `op`, naming those declaring
  types.
- If a state clause's name equals the name of another state clause or of a
  function of the unit, then the checker SHALL refuse
  `ambiguous_declaration`/`ambiguous-name` at every declaration of that name,
  as it refuses two functions of one name today
  (`fsl-semantics/src/check/mod.rs:557-572`). Clauses and functions share one
  selection namespace (FR-109).

### Typing

- When the `ProtocolClause` checker checks a protocol control slot, it SHALL
  type the slot against [FR-218](./FR-218-check-every-protocol-control-construct-at-s3.md)'s
  compiled binder scope, including the repeat body's completed-iteration
  binders at that repeat's `visible` and guard slots.

- The checker SHALL check the body against `Boolean`. If the body has another
  type, then the checker SHALL refuse `ill_typed`/`non-boolean-root` at the
  body.
- The checker SHALL type `self` as `Reference<M::T>`, the context object, and
  a field read `self.f` as the `Attribute` node `deref(self).f` produces,
  typed by `f`'s declared type in the effective view. If `self` appears
  outside a state clause, then the checker SHALL refuse
  `missing_declaration`/`missing-name`.
- The checker SHALL admit `result` only in a `post` clause of an operation
  that declares a result, typed as that result. If `result` appears anywhere
  else, then the checker SHALL refuse `wrong_snapshot`/`wrong-anchor` at
  `result`, naming the clause kind and the operation.
- A clause names a population by `M::P` as the operand of `allInstances` or
  `lookup` or as the domain of a quantifier or population form; FR-391 owns
  its resolution, typing and domain.
- The checker SHALL bring each parameter of the operation into scope by name
  in a `pre` or `post` body, typed as FR-103 declares it, and no parameter
  into an invariant's scope.
- In a `pre` or `post` body the checker SHALL also resolve the qualified name
  `<op>::p`, where `<op>` is the clause's operation name spelled exactly as
  its `on` authors it (`M::T::op`, or `T::op` for a source-declared context)
  and `p` names a parameter of that operation, to that parameter (FSpec
  [FR-012](ix://agent-ix/filament-specification/FR-012)): its declared type,
  the observation rules of a parameter read, and the `value`/`parameter` node
  FR-105 lowers the parameter to. The qualified name denotes the parameter
  whatever `let` or quantifier binder is in scope; the bare name `p` resolves
  the innermost binder of that name first and denotes the parameter only when
  no such binder is in scope. This is how a body reads a parameter whose name
  is a reserved word of the edition, such as `by`: the domain model declares
  parameters and fields with one identifier class, so intake admits the name,
  and the shared grammar's `member-name` accepts a reserved word after `::`
  while a bare reserved word is no expression (`invalid_syntax`/
  `unexpected-token` at S1). The grammar has no escape form for a reserved
  word, so the qualified name is the one spelling. It is admitted for every
  parameter, reserved or not. `pre(<op>::p)` refuses
  `wrong_snapshot`/`forbidden-pre-read` at the `pre`, as `pre(p)` does.
- The prefix is matched against the clause's authored operation name, not
  resolved through FR-081's effective view. If the last segment names no
  parameter of the clause's operation, or the prefix spells any other name
  (another operation of `T`, or the same operation spelled through an
  ancestor or subtype of the `on` type), then the checker SHALL refuse
  `missing_declaration`/`missing-name` at the name and SHALL NOT resolve it to
  that operation's parameter. In an invariant or constraint, which has no
  operation, every such name SHALL refuse `missing_declaration`/`missing-name`
  at the name.
- This resolution is disjoint from the qualified resolution of enum, union
  and import names. A model-side parameter name `M::T::op::p` has four
  segments, while an enum or union member path has at most three
  (`M::E::case`, `E::case`). A source-side `T::op::p` has three segments whose
  first is a source object type, and FR-569 refuses a source declaration named
  like a model or import alias, so no `M::E::case` path shares its first
  segment. The checker SHALL try the parameter resolution only for a name
  whose prefix equals the clause's authored operation name; every other
  qualified name keeps its existing resolution and refusals.
- Equality of two `Reference<M::T>` values SHALL check as identity equality,
  as it does for function parameters today.
- The checker SHALL type every `=` and `!=` in a clause by FSpec FR-149's
  expected-type rule for an arithmetic operand against a bounded integer,
  wherever the equality is written: a guard, a capture, an invariant, a
  function body, a retry relation or a recovery predicate. When one operand has
  type `Int[lo,hi]` and the other, ignoring parentheses, is a binary `+`, `-`
  or `*` whose operands are `Integer` or `Int[..]`, the checker SHALL type the
  arithmetic node `Int[lo,hi]` with the obligation that its interval, under the
  facts that hold where it executes, lies inside `[lo,hi]`. Those facts are
  the guard facts of "Definedness facts" below, the difference facts
  [FR-577](./FR-577-discharge-a-postcondition-s-range-obligations-from-its-operation-s-preconditions.md)
  adds, and, in a postcondition, the facts of its operation's preconditions
  that FR-577 transfers. The checker SHALL refuse an
  unproved obligation with `undefined_expression`/`unproved-range` located at
  the arithmetic node, never at the equality, without clamping, wrapping or
  widening the value.
- The checker SHALL NOT apply that rule to any other form: an `Integer`-typed
  unary `-`, path, call, `div`, `rem`, `count`, `sum` or unannotated
  `let`-bound name against an `Int[..]` operand, and an arithmetic operand
  against a `Rational[..]` or `Decimal[..]` operand, each refuse
  `ill_typed`/`type-mismatch` at the comparison. An operand of the same
  `Int[..]` type as its peer is accepted unchanged. The ordering operators `<`,
  `<=`, `>` and `>=` supply no expected type to a non-literal operand and
  coerce nothing: between an `Integer` operand and an `Int[..]` operand they
  are an integer ordering and are accepted. A `decimal(c, s)` constructor or
  bare decimal literal operand of a comparison takes the other operand's
  static type when that operand is not a literal (FSpec FR-140, FR-093
  "Decimal constructors"); when both operands are literals, the first literal
  is `ill_typed`/`ambiguous-literal`, located at that literal.
- The checker SHALL type infix decimal arithmetic by FSpec FR-140's rule,
  wherever it is written and whether or not its position supplies an
  expected type. A binary `+`, `-` or `*` whose operands, ignoring
  parentheses, have one named `Decimal[..]` type, and are not both
  `decimal(c,s)` literals, SHALL have that type, with the type's `smax` as
  its target scale; a literal operand SHALL take the other operand's type.
  A binary `/` SHALL be typed the same way, rounding into the target scale by
  the type's mode, and a unary `-` SHALL have its operand's decimal type. The
  checker SHALL type a quotient whether or not its position supplies an
  expected type, so `let s = a / b in s = a` over `a` and `b` of one named type
  types the quotient by it. The checker SHALL record the nonzero obligation on
  every decimal divisor, discharge it only for a `decimal(c,s)` literal of
  nonzero coefficient (FR-093 "Decimal constructors"), and refuse any other
  divisor `undefined_expression`/`unproved-nonzero` at the division after the
  quotient has been typed.
  So `a + b = b + a` with `a` and `b` of one decimal type is an equality of
  that type (FSpec FR-149). Operands of two distinct named decimal types
  SHALL refuse `ill_typed`/`type-mismatch` at the arithmetic node until a
  `convert` selects one type. An operation whose operands are both literals
  and whose position supplies no unique expected type SHALL refuse
  `ill_typed`/`ambiguous-literal` at the arithmetic node.
- The checker SHALL NOT record a range obligation for decimal arithmetic or
  widen its type: a result outside the type's range is refused when it is
  evaluated, `decimal_out_of_domain`/`outside-domain` (FSpec FR-140). A
  result that needs a wider type `W` SHALL be written with its operands
  converted to `W`, as in `convert<W>(a) + convert<W>(b)`. A declared result
  or `convert` target gives the arithmetic no type of its own:
  `convert<W>(a + b)` evaluates `a + b` in the operands' type first, and a
  sum outside that type is refused before the conversion runs.

### Observations of reads

- The checker SHALL give every model read (a field read, `deref`, `reaches`,
  `allInstances`, `lookup`) one observation: `current` in an invariant, `pre`
  in a precondition and `post` in a postcondition, except inside `pre(e)`,
  where reads of `self`, and reads through references obtained inside `e`,
  are `pre`.
- A reference value keeps the observation it was read in, and a read through
  it uses that observation (FSpec: "Dereference follows the reference's own
  universe/type/observation"). A `let` binder keeps its initializer's
  observation.
- A read through a reference-typed operation parameter SHALL take the
  clause's own observation, as a read through `self` does: `pre` in a
  precondition and `post` in a postcondition, and `pre` inside `pre(e)`. So in
  a postcondition `deref(target).versionNumber` reads `post` and
  `pre(deref(target).versionNumber)` reads `pre`; in a precondition
  `deref(target).versionNumber` reads `pre`. The clause's observation is the
  qualification the binding supplies (FSpec `state-contract.md`, "The
  model/binding must supply any reference qualification before evaluation").
- The checker SHALL admit `pre(e)` only in a `post` clause (the existing
  `ForbiddenPreRead` rule) and only when `e` itself contains an eligible
  state read: `self`, a field read (through `self` or a parameter
  reference), `allInstances`, `lookup` or `pre`.
- If `pre(e)`'s operand reads only parameters, literals, `result` or `let`
  binders bound outside the `pre`, or reads a field only through a `let`
  binder bound outside the `pre`, then the checker SHALL refuse
  `wrong_snapshot`/`forbidden-pre-read` at the `pre`. This covers FSpec's
  `pre(delta)`, `pre(result)`, `let v = self.version in pre(v)` and
  `let s = self in pre(s.version)` rows, and `pre(target)` over a
  reference-typed parameter `target` in a postcondition: FSpec
  `state-contract.md` states "A pre selector cannot retag a post-qualified
  parameter reference" and "a bare or parameter-only historical selection
  refuses". `let s = pre(self) in s.version` is admitted and reads `pre`.
- If `reaches` appears outside a state clause, then the checker SHALL refuse
  `ill_typed`/`operator-ineligible` at the `reaches`: only a clause has an
  observation to traverse (ADR-012 §15.2).
- The checker SHALL admit `reaches(a, b, edge)` only when `edge` names a field
  of an object type `M::T` whose type is `Reference<M::T>`,
  `Option<Reference<M::T>>` or a sequence of `Reference<M::T>`. For a package
  selecting `filament.model.complete/v1`, the checker SHALL apply FSpec
  [FR-043](ix://agent-ix/filament-specification/FR-043)'s conformance to the
  static edge owner `T` to each operand and retain the checked operand
  references without erasing the type identity that FR-043 uses for each
  object's most-specific identity at evaluation; FSpec
  [FR-010](ix://agent-ix/filament-specification/FR-010) delegates this traversal
  profile to FR-043. For any other selection, `a` and `b` SHALL both be
  `Reference<M::T>` of that exact object type, as before. An ineligible
  operand or edge shape, including a set, bag or ordered set of references,
  SHALL refuse `ill_typed`/`operator-ineligible` at the `reaches`. When `edge` names a
  relationship end instead of a field, [FR-365](FR-365-reach-an-object-over-a-relationship-end-in-a-state-clause.md)
  checks, lowers and evaluates the form.
- For a qualified edge `M::T::member`, S3 SHALL resolve `M::T` through the
  source unit's existing object-type namespace and look up `member` in that
  type's effective view. An unknown qualifier or member SHALL refuse
  `missing_declaration`/`missing-name`, retaining the full authored edge
  name, before testing conformance to the qualifier. For an existing member,
  the first operand SHALL conform to that qualifier; otherwise it refuses
  `ill_typed`/`operator-ineligible`. It SHALL NOT fall back to an unqualified member
  lookup. An unqualified edge continues to use the first operand's type.

### Definedness facts

- The checker SHALL run the static definedness check (`CheckMode::Linked`)
  over the body, with presence and interval facts extended to model read
  paths: a stable path is a root (`self`, a parameter or a `let` binder) and
  its field steps, including the steps `deref(value(p)).f` takes, and each
  fact is keyed by (observation, path).
- A fact that `present(p)` or an ordering establishes at one observation
  SHALL discharge only an obligation at the same (observation, path). So
  `present(self.parent) implies deref(value(self.parent)).versionNumber < self.versionNumber`
  checks, and a fact about `pre(self.parent)` never discharges
  `value(self.parent)`.
- If a `value(p)` has no presence fact at its own (observation, path), then
  the checker SHALL refuse `undefined_expression`/`unproved-presence` at the
  `value`. FSpec's `present(pre(self.parent)) implies value(self.parent)`
  refuses this way.
- An integer ordering or equality against an integer literal adds an
  interval fact. An integer ordering between two non-literal paths adds the
  difference bound FR-577 defines, and only that bound. A comparison of a
  two-path `+` or `-` term against an integer literal adds the sum or
  difference bound FSpec FR-146 item 8 defines (FR-680 "Two-path term
  guards"), and only that bound. A precondition's
  facts reach a postcondition of the same operation and context only as
  FR-577 states. Every other comparison of two non-literal operands adds no
  fact.

### Requirements

- The `requirements` hook SHALL return one `Requirements` with capability kind
  `operation-contract` for each clause other than a state constraint, keyed
  by its `claim` occurrence (ADR-012 §13.5). A state constraint is a method
  parameter of a model-check request and gets no record (FR-158).
- The hook SHALL return one `operation-contract` record for each frame of an
  operation that a `pre` or `post` clause or a protocol attempt (FR-114) of
  the unit names, keyed by one
  `generated` occurrence of the frame node (FR-105): the checker SHALL mint
  one occurrence per distinct operation the unit's clauses and attempts
  name, in
  ascending (declaring type `DeclarationKey`, operation name as UTF-8 bytes)
  order over those operations, before lowering any clause; every clause
  naming the same operation shares its occurrence. Two operations are two
  occurrences even when their frame nodes coincide (equal
  `modifies`/`creates`/`deletes` and declaring type, FR-105): the occurrence
  is per operation identity, not per frame-node identity, so two operations
  never merge into one record and neither raises a fault. The ordinal SHALL
  NOT depend on source order: reversing the unit's clauses SHALL NOT change
  which operation a given key names. An operation no clause and no attempt
  names gets no record.
- The checker SHALL record on each such occurrence one region: the span of
  the operation reference in the first clause or attempt, in source order,
  that names the operation (FR-105 Outputs). The region follows source
  order; the key does not.
- Each record's extent SHALL follow ADR-014 §4 as FR-097 classifies it, over
  the clause's `self`, `result` and parameter types and the populations the
  clause ranges over: the context's population (every object of which the
  clause holds for) and each population a `reaches` walks. A domain-package
  population declaration has no maximum of its own (FSpec FR-153's own record
  has none), so a population is an unbounded `Population(None)` domain,
  boundable by `Cardinality`, unless the package authors a bound on it
  (FR-380). A population with an authored bound `N` is a `Population(Some(N))`
  domain: it is not listed among the unbounded domains, and its available
  finite bound is `Cardinality{N}`.
- The checker SHALL key a population domain as
  `DomainKey::Population{member_type, ordinal}` with `member_type` the
  `model`/`object_type` or `model`/`process` node of the population's *canonical*
  member type: the least, in ascending `DeclarationKey` order, of its
  declared member types -- never a node of the clause's context type `T`
  itself when `T` is a proper subtype of a member (SR-736 FND-010), and
  never the particular member that happens to cover `T` when the population
  declares more than one member type (SR-736 FND-011): a population has
  exactly one `DomainKey`, whatever member type a clause's context conforms
  to. A clause over `T` and one over a subtype of `T`, or over any other
  member type the same population declares, all key that population's
  domain identically. `ordinal` names the population: its ordinal among the package's population declarations in ascending
  `DeclarationKey` order (its own `Ord`: `package`, then `node`, each as
  UTF-8 bytes, `fsl-semantics/src/model/key.rs:80-84`). The ordinal is stable
  within one domain-package identity and version only, and domain keys SHALL NOT be
  compared across domain packages. A population record has no node of its own
  (FR-094; the one node FR-380 emits for a bounded population a `reaches`
  walks is a `Population<T>[N]` type node, not the record), so its domain is
  named by the object type plus the population, as a model member is
  (ADR-012 §15.4). A `reaches` over the context population
  adds no second domain.
- The context population SHALL be the one population that covers `T`,
  whether or not the package authors a bound on it (FR-380): `T` itself, or a
  proper supertype of `T`, is one of its member types, by conformance (FR-084's `allInstances<T>` reads this way, not by
  exact identity). If no population covers `T`, then the clause's extent
  names no population domain for it. If `T` conforms to a member type of two
  or more populations, then the extent cannot name exactly
  one population, and the checker SHALL refuse `ambiguous_declaration`/
  `ambiguous-name` at the clause's `on`, naming those populations in
  ascending `DeclarationKey` order.
- When `T` is a member type of several populations, the population a run's
  context object belongs to SHALL be the one the selection's `self` names
  (FR-106: `Current`'s `self`, or the invocation's `self`).

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-104-AC-1 | Over the ConfigVersion package (FR-103-AC-1), `ParentOrder` (`present(self.parent) implies deref(value(self.parent)).versionNumber < self.versionNumber`), `NoCycle` (`not reaches(self, self, parent)`) and `post VersionAdvances using v on Config::ConfigVersion::attemptUpdate { (result implies convert<Integer>(self.versionNumber) = pre(self.versionNumber) + 1) and (not result implies self.versionNumber = pre(self.versionNumber)) }` each check, with kind `Invariant`, `Invariant` and `Postcondition`; `self` is `Reference<Config::ConfigVersion>`, `self.versionNumber` is `Int[0, 1000]` and `self.parent` is `Option<Reference<Config::ConfigVersion>>`. `ParentOrder`'s reads are all `current`; in each equality of `VersionAdvances` the left read is `post` and the right `pre`, `result` is `Boolean`, the first equality compares two `Integer` operands (the `convert<Integer>` of the `Int[0, 1000]` post read and the `Integer` sum) with no range obligation, and the second compares two `Int[0, 1000]` operands. Written without the conversion, `result implies self.versionNumber = pre(self.versionNumber) + 1` refuses `undefined_expression`/`unproved-range` at `pre(self.versionNumber) + 1`, whose interval `[1, 1001]` leaves `Int[0, 1000]` and which neither `result` nor any precondition of `attemptUpdate` bounds; guarded as `result implies (pre(self.versionNumber) < 1000 and self.versionNumber = pre(self.versionNumber) + 1)` it checks with the sum typed `Int[0, 1000]`. FR-056's `value-type/v1` scalar reader is verified against this exact bound over the shared `ConfigVersion` fixture, which declares `self.versionNumber` as the bound `VersionNumber` scalar. | Test (TC-459) |
| FR-104-AC-2 | `post R using v on Config::ConfigVersion::attemptUpdate { result }` checks with `result: Boolean`. `result` in an invariant, and in a `pre` clause of `attemptUpdate`, each refuse `wrong_snapshot`/`wrong-anchor` at `result`. | Test (TC-459) |
| FR-104-AC-3 | `on Config::Missing` and `on Config::ConfigVersion::missing` refuse `missing_declaration`/`missing-name` at the missing name; an invariant body `self.versionNumber` refuses `ill_typed`/`non-boolean-root`; a second clause named `ParentOrder`, and a function named `ParentOrder` beside the clause, each refuse `ambiguous_declaration`/`ambiguous-name` at both declarations. | Test (TC-460) |
| FR-104-AC-4 | `pre(self.versionNumber)` in an invariant refuses `wrong_snapshot`/`forbidden-pre-read`; `pre(result)` in a postcondition refuses `wrong_snapshot`/`forbidden-pre-read`; `reaches(self, self, versionNumber)` refuses `ill_typed`/`operator-ineligible`; `reaches(x, y, parent)` in a function body refuses `ill_typed`/`operator-ineligible`; an unguarded `deref(value(self.parent)).versionNumber < 5` refuses `undefined_expression`/`unproved-presence` at the `value`. | Test (TC-460) |
| FR-104-AC-5 | The ConfigVersion unit with `ParentOrder`, `NoCycle` and `VersionAdvances` yields exactly four `operation-contract` records: one per clause, keyed by its `claim` occurrence, and one for `attemptUpdate`'s frame, keyed by the frame's own occurrence. Each has extent `Unbounded` with one domain, the `config_history` population, of kind population and boundable by `Cardinality`, keyed by the `ConfigVersion` object type node and `config_history`'s declaration ordinal. The same unit without `VersionAdvances` yields exactly two, with no frame record. Over the package with a second, unbounded population `archive` of `ConfigVersion`, each clause refuses `ambiguous_declaration`/`ambiguous-name` at its `on`, naming `archive` and `config_history`. Two operations of equal frame content (both an empty `modifies`/`creates`/`deletes`) each still keep their own frame record, whether their own records differ or coincide. | Test (TC-461) |
| FR-104-AC-6 | Checking the same unit twice, and checking it with its clauses in another order, gives each clause the same node identity and the same requirement record keys. Two clauses with equal kind, anchor and body and different names share a node identity and differ in their `claim` occurrence (ordinals in source order). | Test (TC-461) |
| FR-104-AC-7 | In postconditions of `attemptUpdate` over a package whose frame modifies `parent`: `present(pre(self.parent)) implies deref(value(self.parent)).versionNumber > 0` refuses `undefined_expression`/`unproved-presence` at `value(self.parent)`; `pre(present(self.parent) implies deref(value(self.parent)).versionNumber > 0)` checks; `let v = self.versionNumber in pre(v) = 1` and `let s = self in pre(s.versionNumber) = 1` each refuse `wrong_snapshot`/`forbidden-pre-read` at the `pre`; `let s = pre(self) in s.versionNumber = 1` checks with its read `pre`. | Test (TC-459) |
| FR-104-AC-8 | Over a package that adds operation `probe(target: ConfigVersion)` on `ConfigVersion` with no result and an empty frame: the postcondition `deref(target).versionNumber = 1` checks with its read `post`; the precondition `deref(target).versionNumber = 1` checks with its read `pre`; the postcondition `pre(deref(target).versionNumber) = 1` checks with its read `pre`; the postcondition `pre(target) = target` refuses `wrong_snapshot`/`forbidden-pre-read` at the `pre`. | Test (TC-459) |
| FR-104-AC-9 | Under `filament.model.complete/v1`, `reaches(self, target, parent)` on a `ConfigVersion` subtype with its inherited `parent: Option<Reference<ConfigVersion>>` field checks with `self` retained as the subtype reference and `target` as the base reference, without erasing the operand identity FR-043 evaluates; a target type not conforming to the edge owner refuses `ill_typed`/`operator-ineligible`. The subtype/base operands under any other admitted model selection refuse `ill_typed`/`operator-ineligible` by the exact-type rule. | Test |
| FR-104-AC-10 | Over the ConfigVersion package (TC-458's) with a process `Flow` (identity field `x`, field `n: Integer`) that declares operation `go` whose frame is `modifies [Flow/n]` and a closed population of `Flow`, `pre P using v on Config::Flow::go { self.n < 3 }`, `post Q using v on Config::Flow::go { self.n = pre(self.n) + 1 }` and `invariant I using v on Config::Flow at current { self.n >= 0 }` each check, `self` being `Reference<Config::Flow>` and `self.n` an `Attribute` of type `Integer`; `P`'s read is `pre`, `Q`'s reads are `post` and `pre`, `I`'s read is `current`. `pre M using v on Config::Flow::missing { true }` refuses `missing_declaration`/`missing-name` at `missing`. | Test (TC-459, TC-460) |
| FR-104-AC-11 | Over the ConfigVersion package with `bound HistoryBound on Config::config_history [8]` (FR-380), `NoCycle` yields an `operation-contract` record whose one domain, the `config_history` population keyed as in FR-104-AC-5, is a `Population(Some(8))` domain with available finite bound `Cardinality{8}` and is not listed among the unbounded domains, so a clause whose only domains are bounded has extent `Bounded`; the population covering `ConfigVersion` is still the one `config_history`, and a second population `archive` of `ConfigVersion` with or without a bound of its own still refuses `ambiguous_declaration`/`ambiguous-name` at each clause's `on`. Without the `bound` declaration the record is FR-104-AC-5's. | Test (TC-1054) |
| FR-104-AC-12 | Extend TC-459 step 7's fixture package with an object type `Counter { tally: Int[0,3]; next: Int[0,3]; }` and an operation `bump` declared on it. `self.tally < 3 and self.next = self.tally + 1` checks as `pre G using v on Config::Counter::bump` and as `invariant I using v on Config::Counter at current`; with `record Pair { tally: Int[0,3]; }`, `function f using v(earlier: Pair, later: Pair, n: Integer): Boolean pure { ... }` with body `earlier.tally < 3 and later.tally = earlier.tally + 1` checks. With `self.tally < 3 and` or `earlier.tally < 3 and` removed, each refuses `undefined_expression`/`unproved-range` at the sum. `later.tally = earlier.tally` checks; `later.tally = -earlier.tally` and `later.tally = n` each refuse `ill_typed`/`type-mismatch` at the comparison. | Test (TC-1084) |
| FR-104-AC-13 | With `type P = Decimal[-99, 99; 2, 2; nearest-even];` and `type R = Decimal[0, 1000; 1, 1; exact];`, `function c using v(a: P, b: P): Boolean pure { a + b = b + a }` checks with each sum typed `P`, as do the bodies `a * b = b * a`, `a - b = a - b` and `a + decimal(1, 2) = b`, the last with the literal typed `P`. With `b: R`, `a + b = b + a` refuses `ill_typed`/`type-mismatch` at the first `a + b`. `let s = decimal(1, 2) + decimal(2, 2) in s = a` refuses `ill_typed`/`ambiguous-literal` at the sum. Evaluating `c` with `a = decimal(1, 2)`, `b = decimal(2, 2)` returns `true`, and with `a = decimal(99, 2)`, `b = decimal(1, 2)` it is refused `decimal_out_of_domain`/`outside-domain`. With `type W = Decimal[-198, 198; 2, 2; nearest-even];`, `function w using v(a: P, b: P): W pure { convert<W>(a) + convert<W>(b) }` evaluated at `a = decimal(99, 2)`, `b = decimal(1, 2)` returns `decimal(100, 2)`, while the body `convert<W>(a + b)` at the same values is refused `decimal_out_of_domain`/`outside-domain`. `function d using v(a: P): P pure { a / decimal(8, 2) }` checks with `a / decimal(8, 2)` typed `P`, as does `function e using v(a: P): Boolean pure { a / decimal(8, 2) = a }`, whose quotient takes `P` from the equality's other operand; evaluated at `a = decimal(1, 2)` (exactly 0.125, a tie at scale 2) `d` returns `decimal(12, 2)` under `nearest-even`, and `function d2 using v(a: P): P pure { a / decimal(2, 2) }` at `a = decimal(5, 2)` (2.50) is refused `decimal_out_of_domain`/`outside-domain`. `function f using v(a: P, b: P): P pure { a / b }`, `function g using v(a: P, b: P): Boolean pure { a / b = a }` and `function h using v(a: P, b: P): Boolean pure { let s = a / b in s = a }` (the quotient's position supplies no expected type) each refuse `undefined_expression`/`unproved-nonzero` at `a / b`, the quotient being typed `P` (never `ambiguous-literal`) and the parameter divisor no nonzero fact. The body `-a = b` checks with `-a` typed `P`, and with `b: R` the body `a / b = a` refuses `ill_typed`/`type-mismatch` at `a / b`. | Test (TC-1084) |
| FR-104-AC-14 | A protocol repeat's `visible` and guard slots type an eligible body-produced attempt binder in the scope FR-218 supplies, using its most recently completed iteration value and retaining the producing role. | Test (TC-1268) |
| FR-104-AC-15 | `spine::check` accepts `StateClauseExecutionPoints`; the native `CheckBindings.clauses` vector is projected only after its existing complete/no-extra validation, without weakening that contract. A supplied exact authored clause name retains its accepted point unchanged; an absent entry has no point, and none is inferred. An unknown or non-clause key refuses `missing_declaration`/`missing-name` at the check unit's source-start region before lowering or identity minting; duplicate `CheckBindings` names/identities refuse at the native check source-start region. Existing clause/function ambiguity takes precedence. An `invariant` or `constraint` accepts only initialization/handler; a `pre` accepts only pre and a `post` only post. For a pre/post clause, the accepted point's operation name equals the resolved operation member from its authored `on M::T::op`. Every inapplicable variant or mismatched operation name refuses `invalid_model_binding`/`malformed-declaration` at the clause-name span with no checked clause or node identity. A point-bearing pre/post clause is excluded from derived state-transition eligibility; an unbound clause retains FR-105-AC-16's eligibility rule. | Test (TC-475) |
| FR-104-AC-16 | The FSpec TC-185 D25 expressions are FSL source (QSL-1394), each built by S2 as `DecimalValue` operands wherever an operand may stand (FR-091-AC-57). With `type P = Decimal[0, 1000; 2, 2; exact];`, `type R = Decimal[0, 1000; 1, 1; exact];` and parameters `p: P`, `r: R`: `function e1 using v(): P pure { let v = decimal(15, 1) + decimal(225, 2) in v }` refuses `ill_typed`/`ambiguous-literal` at the sum, because a `let` binding supplies no expected type; `function e2 using v(): Boolean pure { decimal(15, 1) = decimal(150, 2) }` refuses `ill_typed`/`ambiguous-literal` at its first literal `decimal(15, 1)`, because neither operand fixes a type; both refuse before any charge. `function e3 using v(p: P): P pure { p + decimal(15, 1) }` checks with the literal typed `P` (target scale 2); `function e4 using v(p: P, r: R): P pure { p + r }` refuses `ill_typed`/`type-mismatch` at the sum; `function e5 using v(p: P, r: R): P pure { p + convert<P>(r) }` refuses `undefined_expression`/`unproved-range` at `convert<P>(r)`, because `R` admits values through `100.0`, outside `P`'s maximum `10.00`; `function e6 using v(): P pure { decimal(15, 1) + decimal(225, 2) }` checks with both literals typed `P` by the declared result. Repeating e5 with only `r`'s declared type changed to `Decimal[0, 100; 1, 1; exact]` checks: coefficient bounds `[0, 100]` at scale 1 denote values `[0, 10.0]`, all members of `P`'s `[0, 10.00]` at scale 2, so the range-narrowing membership obligation is proved from the declared domain without rounding or loss. | Test (TC-1084) |
| FR-104-AC-17 | A qualified field edge `M::Order::trail` resolves to the declared `trail` field and `M::Order::next` to the declared relationship end, including a subtype receiver. An unknown qualifier or member, including an unknown member on a foreign qualifier, refuses `missing_declaration`/`missing-name` retaining the full edge name before conformance is tested. A qualifier to which the source does not conform refuses `ill_typed`/`operator-ineligible`, without selecting a same-spelled member of the source. Unqualified edges retain their existing resolution. | Test |
| FR-104-AC-18 | Over a model `M` whose object type `Meter` declares operations `adjust(by: P, step: P, steps: Sequence<P>[0,3])` and `reset(by: P)`, `P` a declared `Decimal` type of scale 2: `pre A using v on M::Meter::adjust { M::Meter::adjust::by >= 0.00 }` checks, the qualified name typed `P` and read as `adjust`'s parameter `by`, the literal `0.00` typed `P`; the same body as a `post` checks. `pre S1 using v on M::Meter::adjust { M::Meter::adjust::step >= 0.00 }` and `pre S2 using v on M::Meter::adjust { step >= 0.00 }` lower to one node id. In a `post` on `adjust`, `pre(M::Meter::adjust::by) >= 0.00` refuses `wrong_snapshot`/`forbidden-pre-read` at the `pre`, as `pre(step)` does. Each of these refuses `missing_declaration`/`missing-name` at the name: `M::Meter::adjust::nope >= 0.00` in a `pre` on `adjust`; `M::Meter::reset::by >= 0.00` in a `pre` on `adjust`; `M::Meter::adjust::by >= 0.00` in `invariant I using v on M::Meter at current`. `pre B using v on M::Meter::adjust { by >= 0.00 }` refuses `invalid_syntax`/`unexpected-token` at `by` at S1. In a `pre` on `adjust`, `let step = M::Meter::adjust::by in M::Meter::adjust::step >= step` checks with the qualified name lowered to `adjust`'s `step` `value`/`parameter` node and the bare `step` to the `let` binder. In both `pre` and `post` on `M::Meter::adjust`, `forall(step in steps: step >= M::Meter::adjust::step)` checks. The bare `step` in the predicate resolves to the quantifier binder; the qualified `M::Meter::adjust::step` resolves to the operation parameter, and the two reads lower to distinct identities. With an object type `Gauge` that is a subtype of `Meter` and inherits `adjust`, `pre G1 using v on M::Gauge::adjust { M::Gauge::adjust::by >= 0.00 }` checks, while `M::Meter::adjust::by >= 0.00` in a `pre` on `M::Gauge::adjust`, and `M::Gauge::adjust::by >= 0.00` in a `pre` on `M::Meter::adjust`, each refuse `missing_declaration`/`missing-name` at the name. `M::Meter::adjust::by >= 0.00` in `constraint K using v on M::Meter at current` refuses `missing_declaration`/`missing-name` at the name. In a unit whose source declares an object type `Dial` with operation `turn(by: P)` (FR-569), `pre T using v on Dial::turn { Dial::turn::by >= 0.00 }` checks with the name read as `turn`'s parameter `by`. | Test (TC-3083) |
| FR-104-AC-19 | The postcondition `result` of an operation whose result is Boolean checks as a Boolean root, and a Boolean comparison such as `self.n = self.n` checks; a clause whose root is any other type refuses `ill_typed`/`non-boolean-root` (FR-104-AC-3). | Test (TC-029) |
| FR-104-AC-20 | When a bounded-only operation-contract checker refuses a rule that reads an unbounded `Integer` parameter or field, the `requires-bound` diagnostic detail names that parameter or names a field as `Type.field`, and gives the suggested source type `Int[lo, hi]`; an unbounded parameter `n: Integer` in `0 <= n and n <= 10` is named `n`, and an unbounded field declared by `M::Counter` and read by the effective rule is named `M::Counter.value`. Population and Integer-field remedies remain separate when both apply. The claim's source identity is retained. Finite extents and refusals without an unbounded Integer read retain their existing result and precedence. | Test |

## Dependencies

- FR-102 (forms), FR-103 (operations), FR-380 (the authored population
  bound), FR-062 and FR-097 (requirement records and extent), FR-088 (clause identity), FR-057 (the
  `operation-contract` kind).
- FSpec `state-contract.md` ("Operation anchors, aliases and captures",
  "Finite graph extension"), FR-043, FR-010 and FR-153.

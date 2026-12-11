---
id: FR-400
title: "Separate the checked terms the evaluator reads from the checker"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-262
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-060
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-059
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-096
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-150
    type: references
  - target: ix://agent-ix/filament-specification/FR-322
    type: depends_on
  - target: ix://agent-ix/filament-contract-ir/FR-019
    type: depends_on
---
# FR-400: Separate the checked terms the evaluator reads from the checker

## Description

The S6a evaluator reads checked terms: checked expression bodies, the checked
graph's functions, dispatch tables, clause records and the identities and
locations they carry. Those types are defined in `fsl-semantics`' `check`
module, beside the checker that builds them, so anything that evaluates a
checked term has to depend on the checker. [FR-262](FR-262-evaluate-values-and-calls-at-any-depth.md)
requires that separation to come before the no_std evaluator and to keep
checking authority, source locations, declaration identities, model
correspondence and proof closure intact. This requirement states the
boundary.

The checked terms SHALL live in the crate `filament-checked`, in the repository
`agent-ix/filament-eval`, at [ADR-011](../decisions/ADR-011-stage-dag-and-dependency-architecture.md)
§6.1 layer C: a shared leaf above SV, K and W and below FSL layer 3, RT and
CG. The checker (`fsl-semantics-check` `check`, with the definition admission for the integer division law)
SHALL be the only code that constructs a checked term. The evaluator SHALL read checked terms from
`filament-checked` and SHALL NOT reach the checker to evaluate one. Everything
the separation moves keeps its meaning, its identities and its locations: a
checked package, an evaluation and a refusal record are the same before and
after the move.

## Inputs

- The checked-term types and accessors that `fsl-semantics` defines in
  `check`, `library`, `model` and `value` and that the evaluator and the
  simulation read, listed under Behavior.
- The dependency tables and resolved graphs of the FSL workspace and the
  backend repositories, and the FSL crates' `use` trees, read by the
  existing layering checks (TC-390's table check, `xtask`'s import graph,
  `tools/arch-lint`'s API-surface rules under FR-060, and FR-059's direction
  check).

## Outputs

- The crate `filament-checked` holding the moved types, with a `construct`
  module behind its `construct` feature.
- `fsl-semantics`, `fsl-package`, `fsl-eval`, `fsl-route`, `fsl-replay` and
  every other caller repointed at `filament_checked::` paths in the same change
  that moves an item, with no re-export at the old path.
- One added FR-060 API-surface rule, T12-G.

## Behavior

### Crate and dependencies

1. `filament-checked` SHALL be a crate of the repository `agent-ix/filament-eval`,
   which depends only on repositories below it. Its `[dependencies]` SHALL
   name only `filament-semantic-value` (SV), `filament-exact` (K), `filament-walk`
   (W), `filament-canonical`, `serde` and `thiserror`, each without `std`, and
   `ix-trace-rs`, the procedural-macro crate of the trace attributes. It
   SHALL NOT depend on any crate of the FSL repository, in any dependency
   table, so FSL's dependency on it closes no repository cycle (FB-11).
2. `filament-checked` SHALL be `#![no_std]` with `alloc`, with a `std` feature
   that is on by default, and SHALL forbid unsafe code.
3. Its test-only fixtures (`CheckedBody::fixture`, `CheckedBody::from_nodes`,
   `DeclarationKey::fixture` and any other moved fixture) SHALL sit behind
   its own `test-support` feature, which only a `[dev-dependencies]` entry
   enables.
4. FSL SHALL take it as a git dependency at `branch = "main"`, as it takes
   `filament-walk`.

### What moves into `filament-checked`

A type moves when the evaluator or the simulation reads it from a checked
package. The types below move from the `fsl-semantics` module named with
each.

- **Expression terms** (`check::ir`): `Node`, `NodeId`, `Slot`, `NodeKind`,
  `CheckedBody`, `CheckedNode`, `CheckedLiteral`, `CaseArm`, `RecordSlot`,
  `RecordField`, `check::ir::Visit`, `Arithmetic`, `Connective`,
  `IntegerDivisionOperator`, `OrderedKind`, `CollectionLoss`,
  `CollectionProperty`, `DispatchCandidate` and `check::ir::DispatchTable`,
  with the types a `NodeKind` names: `check::navigation::EndSide`,
  `check::lowering::AuthoredBound`, and `value::definition::AdmittedIntegerDivision`.
- **Roots**: `CheckedExpression`, `CheckedGraph` (its evaluation-visible
  content, below), `FunctionState`, `CallableFunction`, the
  evaluation-visible part of `Signatures`, a scope view, and
  `check::ExpressionRecord` (a graph identity, a `CheckedExpression` and its
  checking limits).
- **Scope view**: what `fsl-eval` reads through `scope()`. That is the SV
  type environment, the enum member index, the operation table, the
  dispatch operations (`check::DispatchOperation`, which
  `NodeKind::Dispatch` indexes), the imported checked graphs with the
  identities each library exports (Imported graphs, below), and whether the
  package admitted an IEEE profile. The admitted IEEE profile itself
  (`AdmittedIeeeProfile`, which wraps a `value::definition::DefinitionReference`,
  and the declared-float
  selection) and `AdmittedImport` with its `ImportView` stay in the
  checker's `Scope`, which `fsl-package`'s emitter reads.
- **Admitted operations**: `model::operation`'s `OperationTable` and
  `OperationDeclaration` and `model::domain_package`'s `OperationEffect`,
  plain data over `DeclarationKey` and K types that the scope view
  carries.
- **Clause records the evaluator and simulation read**:
  `CheckedTypeInvariant`, `TypeSlot`, `TemporalClauseNode`,
  `CheckedTemporalClause`, `TemporalClaim`, `CheckedFormula`, `FormulaNode`,
  `FormulaNodeId`, `CheckedInterval`, `Activation`, `UnaryTemporal`,
  `BinaryTemporal`, `TemporalProfile`, `ModelTimeBinding`,
  `CheckedStateClause` with `check::observation::Observations` and
  `model::clause_observation::Observation`, `CheckedOperationFrame`,
  `ClauseOperation`, `OperationSelection`, `PopulationDomain`, `CheckedRow`,
  `CheckedRefinement`, `CheckedTerminal`, `TerminalDeclaration`,
  `CheckedTerminalPredicate`, `CheckedStateGraphClaim`, `StatePredicate`,
  `CheckedPopulationBound`, `CheckedProtocol` with its member types
  (`ProtocolNodeId`, `ControlStep`, `CheckedScheduling`, `AccessClass`,
  `CheckedChannel`, `CheckedObligations` and every other type a
  `CheckedProtocol` field holds), `CheckedHyperClause` with
  `check::hyper_clause::Visit`, `HyperForm`, `CopyGenerator` and `CopyGroup`,
  `CheckedProbabilisticModel`, `Reward` and `Workload`.
- **Identities**: `check::node_key::Operator`, the semantic-graph
  projection (below),
  `identity::ModelCorrespondence` and `CheckedTypeNode`, the occurrence map
  (`check::family::OccurrenceMap`), `OperationKey` (moved out of
  `check::abstraction`, whose declaration forms stay), `check::Capability`,
  `model::domain_package::DomainPackageRef` and `model::key::DeclarationKey`
  as a value. The other `check::node_key` terms (`BodyTerm`,
  `ApplicationTerm`, `LeafTerm`, `AggregateTerm`, `FrameTerm`,
  `AbstractionTerm`, `MemberTerm`, `NodeRef`, `NodeTag` and
  `check::node_key::Operation`) do not move: the evaluator reads none of them.
  `SemanticGraph` and `SemanticNode`, whose nominal nodes hold
  `value::enumeration` and `value::unit` preimages, stay with the checker for
  emission. `Operator` moves as a plain value with no label method: the
  functions that give its wire name and semantic form stay in
  `check::node_key`, each an exhaustive `match`, and give the same labels.

`CheckedGraph` splits. Its evaluation-visible content moves: functions,
dispatch tables, the scope view, the occurrence map (which holds each
parameter's occurrences), model correspondence, type nodes, the semantic-graph
projection, effective limits, model selections (`DomainPackageRef`), every
clause record above, operation frames, model objects, object types and nodes,
population domains, keys and bounds, and declaration keys. The source spans of
parameter occurrences stay with the source-region tables. The identity limits
are an input of checking that no checked graph retains. The rest stays in
`fsl-semantics` in a checker-side record that holds the moved `CheckedGraph`:
the source reference, the source-region tables, the `abstraction`
declaration forms and model names it checks, the full `SemanticGraph`, the
requirement records `fsl-route` reads (`RequirementRecord`), and any other
field that is read only by checking, routing, emission or rendering. A field
read by both the checker and the evaluator moves.

That rule applies field by field. A checker-side record that holds a value the
evaluator reads gives up that field and keeps the rest:

- `CheckedHyperClause` carries the subject models by alias, and its
  fairness-preserving copy group, which the checker derives at admission on
  both the source and the package route and passes to `construct`.
- `CheckedModelRelation` carries the execution aliases.
- `CheckedRefinement` carries the step spellings and the v2 emission identity,
  or which of its three emission errors holds.
- The probabilistic claim carries the claim occurrence and the profile.
- The time source carries its model, unit, nodes, tick key and kind. Its
  `span` and tick-operation span stay in a checker-side table.
- The graph holds, as tables: each claim occurrence's population
  `DeclarationKey`s or the fault of reading them (the requirement records
  stay); each time unit's scale, or that the unit is unknown, has no time
  dimension or is unreadable (`TimeUnitCause` stays a check refusal); the
  own-field names; the model object and owner key tables; each node's
  predicate roles (`PredicateRole`); and the terminal keys.
- The graph offers the hyper condition, safety, match-site and formula-node
  reads and the step relation, which read only moved data. `operation_text`,
  `STUTTER_TEXT` and `decodable_argument` move to C's `model::hyper`.

Four values the evaluator reads are not fields of a moved record. The domain
package sources, the clock declaration table and `ModelSelections` are `model`
values, which FB-14 lets the evaluator name; it takes them from
`fsl-package`'s `CheckedPackage`, beside the graph. The selected exact
identities are Contract IR rows, which AC-1 keeps out of `filament-checked`;
they move from the checker-side record to `CheckedPackage`. `CheckedPackage`
exposes the moved graph as `checked()` and the checker-side record as
`checker_record()`, which no shipped `fsl-eval` module calls
([FR-060](FR-060-check-fsl-api-surface-boundary.md) T12-H).

### The semantic-graph projection

The projection is what the evaluator reads of `lowering::SemanticGraph`. For
each semantic node it holds, under the node's `NodeKey`: whether the node is a
`value` node; the `Operator` of its body when the body is an application; and
the parameter keys when the node is a function. It holds every semantic node
of the graph and no other, in the semantic graph's key order.

### Graph lookups and work charges

A lookup in the moved graph SHALL charge its caller exactly what the same
lookup charged before the move, in the same order. `filament-checked` defines
the budget the keyed lookups charge:

```rust
pub trait GraphBudget {
    type Error;
    fn work(&mut self, units: u64) -> Result<(), Self::Error>;
    fn compare(&mut self, left: &NodeKey, right: &NodeKey, count: u64)
        -> Result<(), Self::Error>;
}
```

`compare` receives the keys, because the caller's charge depends on their
structure. In FSL an adapter in `model` maps `work` to `FootprintBudget::work`
and `compare` to `admit_node_comparisons`. The sequences are:

- **Projection lookup.** `work(1)`; then, over the held keys in order,
  `work(1)` before each advance, including the one that finds no further key,
  and `compare(held, key, 1)` for each held key. The walk does not stop at the
  sought key.
- **Point among a location's occurrences.** `work(1)` before each advance over
  the rows, including the last; a projection lookup of each row's node; the
  first application row is the answer, else the first row.
- **Point at a location.** The location-match admission of the queried
  location; `work(1)`; over the recorded locations in ascending order,
  `work(1)` before each advance, including the last, and the
  location-equality charge of each candidate; then, when the location has
  occurrences, the point among them, and otherwise no point.
- **Every point.** `work(1)`; `work(1)` before each advance over the recorded
  locations, including the last; the point among each location's occurrences.
- **Checked-body authentication, protocol keys and joins** keep their work and
  comparison closures and their sequences.

The first denied call's error is returned unchanged, and the lookup makes no
further call.

### Imported graphs

The scope view SHALL hold each admitted import as its checked graph and the
`NodeKey`s its library exports, and no `LibraryName`. `imported_graphs()` and
`imported_graph(callee)` are the only reads of them. `imported_graphs()` SHALL
yield each imported library once, in the importing unit's qualifier order,
keeping the first qualifier's entry of a library admitted under two.
`imported_graph(callee)` SHALL return the graph of the first admitted import,
in qualifier order, whose exports contain `callee`. Each entry SHALL share the
graph that the imported unit's checker-side record holds, not a copy, so both
carry one graph identity. A graph identity is a process-local token under the
rules of the body identity below: a clone keeps it, and it is no part of any
structural identity.

### Closure of the moved values

The values a moved type carries SHALL close within `filament-checked`, SV, K
and W. Each moved record, not only `CheckedGraph`, SHALL follow three rules,
applied recursively to the types its fields hold:

1. **Source positions and forms stay with the checker.** A field holding an
   F `Span`, a `fsl-forms` `DeclarationSpans` or `ExpressionSpans`, or a
   `fsl-forms` syntax tree is not part of the moved record. It goes to a
   checker-side table in `fsl-semantics`, keyed by the record's identity:
   its node key, or its declaration index where it has no node key. A
   nested member with no node key of its own (a protocol's
   `CheckedChannel`, relationship or requirement, a fairness premise) is
   keyed by its enclosing record's key and its declaration-order index within
   that record, so every span of `CheckedChannel`, `CheckedRelationship` and
   `CheckedRequirement` has a key. This
   covers `CheckedTemporalClause`'s and its fairness premises' spans,
   `FormulaNode::Holds`'s span, `TemporalClaim`'s punctual span,
   `CheckedStateGraphClaim`'s and `CheckedHyperClause`'s spans,
   `CheckedStateClause`'s `DeclarationSpans` and `CheckedHyperClause`'s
   `match_expression`. The moved record keeps its SV `ExpressionLocation`s.
2. **Plain values from F or layer 2 move to SV.** A plain value type that a
   moved record carries and that `fsl-foundation` or `fsl-forms` defines
   moves down into SV in the same change and leaves no copy or re-export
   behind. The known set is
   `AbsenceMode`, `OccurrenceKey`,
   `IdentityLimits`, `DomainKey`, `DomainKind`, `MemoryModelName`,
   `TemporalInterval`, `TimedInterval`, `ProfileSelection` and
   `DefinitionRef` from F, and `StateClauseKind` and the protocol premises
   `AccessOrdering`, `ChannelCapacity`, `ChannelDelivery`, `ChannelOverflow`,
   `LossSelector`, `ProtocolNodeKind`, `TemporalOperator`, `TemporalNodeId`,
   `FairnessKind` and `FairnessGranularity` from layer 2.
   `fsl-foundation` keeps using the values it gives up, so it gains a normal
   dependency on SV (ADR-011 F row, X-2); SV depends on no FSL crate, so the
   edge closes no cycle.
3. **Values from layer 3 move to C.** A type that a moved record carries
   and that `fsl-semantics` defines moves into `filament-checked`, as the lists
   above name. This includes
   `value::definition::DefinitionReference` wherever a moved record carries
   it; the layer table and admission that produce a `DefinitionReference`
   stay in `value::definition`. A layer-3 type that cannot move this way (one that names a
   checker-only type) is not carried by the moved record; its field stays in
   the checker-side table of rule 1.

### What stays with the checker

These stay in `fsl-semantics` and are not checked terms:
`PackageDeclarations` and its `check`, `check_expression` and
`check_with_cancel` entries; `AdmittedImport`, `ImportView`, `AdmittedModel`,
`AdmittedIeeeProfile`, `CheckContext`, the family checker modules and
`check::refusal`'s causes; `FamilyContract`, `ScopeStack`, `DiagnosticSink`
and the family marker types `ValueFunctionFamily` and
`ProtocolClauseFamily`, which implement `FamilyContract` and therefore stay
in the trait's crate; the `check::node_key` terms other than `Operator`, and
`value::member::Member`, which only those terms carry; the name-resolution
index of `Scope`; the full
`SemanticGraph`; and source-region resolution, which moves from
`CheckedGraph::region` to the checker-side record. `SCALAR_LIMITS_UNLIMITED`
stays a `fsl-semantics` test fixture. The S6a result vocabulary
(`FamilyOutcome`, `FamilyResult`, `EvalOutcome`) does not move in this
slice; S0 moves it to `filament-eval`
([FR-401](FR-401-host-the-evaluation-interface-in-the-filament-eval-leaf.md)),
and `FamilyKind` stays in `family`. The
runtime evaluation cause `WrongSnapshotCause` leaves `check` in whichever of
S1 and S2 lands first: when the S1 slice has not moved it, X-13 moves it from
`check::refusal` to SV's `call` module, where the checker's `CheckCause` and
`fsl-eval`'s runtime snapshot cause both name it, and the S1 slice then
moves nothing for it.

The `RewardEvaluator` port and `RewardEvaluationFailure`
([FR-185](FR-185-declare-random-parameters-workloads-and-rewards.md)) move
from `check` to `fsl_semantics::model::reward`, so `fsl-eval` implements the
port without naming `check`; they cannot move to `filament-checked`, because
the failure carries `fsl-foundation` types. The port takes the
`filament_checked::CheckedGraph`. `check` builds that graph with one
`construct` call before the reward sign check and wraps the same shared graph
in the checker-side record. A later write to a moved field rebuilds the graph
through `construct`; it never mutates it.

Two `check` modules are runtime analyses over checked terms and `model`
items, not checking: the footprint derivation (`check::footprint`, with its
own `check::footprint::Operation`) and the observation walk
(`Observations::of` in `check::observation`). The simulation calls the
footprint derivation at run time. It SHALL move to layer-3 `model`, which
may read `filament-checked`, so the evaluator reaches it without naming
`check`. The `Observations` type moves to C with `CheckedStateClause`, which
carries it; the walk that builds it is a constructor in C's `construct`
module, called from `check`.

A method of a moved type that mints a kernel identity or names a layer-3
type does not move: only
`model` calls the `EffectiveId` and `PopulationId` constructors (ADR-011
§6.1, FR-060 T12-C and T12-D). `DeclarationKey` moves as a value with no
method that mints or encodes an identity. The effective-declaration preimage,
`model::key::EffectiveDeclarationPreimage` with its derivation facts (`Fact`,
`RuleRef`), is read by no evaluator or simulation path and stays in
`model::key`, so its two identity-side methods stay with it as `model`
methods: `EffectiveDeclarationPreimage::identity`, which mints the
preimage's `EffectiveId`, and
`EffectiveDeclarationPreimage::validate_derivation`, which returns
`model::refusal::ModelRefusalCause`. The preimage form of a
`DeclarationKey` that those preimages encode (`{package, node}`)
is a `model` function over the moved `DeclarationKey`, not a
`filament-checked` method.

### Runtime model-admission dependencies

The evaluator's model admission stays in layer-3 `model` and `value`, which
sit below `check` and do not call it: `model::object_environment`
(`ObjectEnvironment`, `ObservedRead`, `ReadLog`), `model::population`
(`PopulationBinding` and the `admit_*` admission), `model::observation` and
`model::clause_observation`'s functions, `model::state`, `model::normalize`,
`model::domain_package`, `model::accounting`, the admission side of
`model::operation`, `model::refusal`, `value::model_query`
(`evaluate_lookup`, `evaluate_all_instances`), `value::supplied` and
`value::{divide, modulo}`. This slice does not move them. A later slice
moves a runtime admission function that needs only the meter and the object
environment to the evaluation core; one that needs a checker type stays in
`fsl-semantics`.

After this separation, the shipped modules of `fsl-eval`'s `value`,
`simulation`, `automaton`, `hyper`, `temporal`, `fairness` and
`model_subject` SHALL name no `fsl_semantics::check` item except the two
family marker types `ValueFunctionFamily` and `ProtocolClauseFamily` and the
package-admission items that
[FR-060](FR-060-check-fsl-api-surface-boundary.md) T12-H allows, by whatever
`fsl_semantics` path it names them, and
SHALL name no `fsl_forms` item. `#[cfg(test)]` code may still build checked terms through
`fsl-semantics`' checker.

The import-direction check that enforces this paragraph SHALL judge a path by
the module that defines the item it reaches, not by the path's spelling. It
SHALL follow `pub use` re-exports (with renames, nested groups and globs),
`type` aliases that name a path, the module's own `use` aliases, `extern crate`
renames and `package =` dependency renames, across the FSL crates, to that
module. A glob import is judged by every item it brings in. The check
reads the modules reachable from each crate's `lib.rs`, including files
brought in by `include!`, and leaves out `#[cfg(test)]` and `test-support`
items.

The check reads written source paths, so the requirement above does not reach:
an item or re-export that a macro generates; a method call, field access or
inferred type that reaches a checker item without writing its path; a checker
type that appears only in the type arguments of a `type` alias; a file included
by a computed path or in expression position; and a module file named through
`cfg_attr`. The signature of an item defined outside the checker, a glob
re-export of the checker and the checker-side record and its accessor are
[FR-060](FR-060-check-fsl-api-surface-boundary.md) T12-H's.

A checker item still reached from the evaluator is allowed only by an entry
that names its defining path, the ticket that removes it, the exact number of
references to it and an expiry date. An entry that has expired, or whose number
of references differs in either direction, SHALL fail the check.

### Source locations

A checked term SHALL carry its source position as the SV
`filament_semantic_value::location::ExpressionLocation` it carries before the move;
evaluation, losses, refusals and call-site locations use that value
unchanged. Resolving a `Location` to a `SourceRegion` SHALL stay a
checker-side step over the checker-side record, which keeps the spans and
the `SourceMap` embedding. The method `Evaluation::refusal_record` SHALL
become a free function in `fsl-eval` over the evaluation and a region
resolver, a function from `Location` to an optional `SourceRegion`, and
SHALL return the same FR-096 record; its callers (`fsl-replay`'s spine and
the tests) pass the checker-side record's resolver, so `fsl-eval` names no
checker-side type. For every
`Location`, the resolved `SourceRegion` is the one `CheckedGraph::region`
returned before the move, so FR-096 refusal records and FR-262's location
and loss behaviour are unchanged.

### Canonical read projections

`filament-checked` SHALL own one operation vocabulary for stored expression
nodes and borrowed reads: the existing `NodeKind` SHALL become
`NodeKind<Child = NodeId, Literal = CheckedLiteral>`. Every `NodeId` operand
position SHALL use `Child`, including positions nested in vectors, options,
`RecordSlot<Child = NodeId>` and `CaseArm<Child = NodeId>`; the `Literal`
variant SHALL carry the `Literal` parameter. All other variants, metadata,
admitted evidence and operand ordering SHALL keep their existing meaning.
Each binding site SHALL carry the declared name of every slot it binds beside
that slot: `CaseArm` one name per payload binder in position order, `Let`
and `Query` the name of their slot, `Fold` the names of its accumulator
and element slots, and `Seq` the name of its index slot. A slot the checker
binds for itself (FR-397's IEEE ordering operand) carries the name the
checker gave it (`#ieee_operand`). The place binders a timed model's producer creates for a clock bound with no source binder (FR-230 "Writing selected and family constraints", named `<field>#<depth>`) sit on timed nodes, not on a checked-term binding site, so they are not checker slots of this list. An in-process read SHALL take the name from the source
identifier, or, for the checker's own slot, the name the checker gave it, and a reader-backed read from the `name` of the binder's
`value`/`parameter` node (FSpec FR-322, FSpec FR-440), so both reads give a
consumer such as FR-931's canonical printer the same names. The name is
metadata of the binding site: evaluation and charging still read slots only.
This parameterization changes representation, not the set of operations.
There SHALL be no parallel `TermOperation` enum or operation catalog.

The shared read result SHALL be the plain descriptor
`NodeRead<'a, Child>` with these exact public fields:

```rust
pub struct NodeRead<'a, Child> {
    pub operation: NodeKind<Child, &'a filament_exact::Value>,
    pub value_type: &'a filament_exact::ValueType,
    pub location: &'a filament_semantic_value::location::Location,
}
```

A read SHALL substitute owner-qualified handles for every child position
and borrow the admitted literal's `Value`, checked `ValueType` and `Location`.
Non-child metadata and admitted evidence MAY be cloned from the witnessed
input into the descriptor; this SHALL NOT mint evidence or change identity.
An in-process read SHALL project its stored `NodeKind` into this same generic
enum, and a reader-backed read SHALL project retained typed admitted data
into it. The evaluator SHALL match this single enum for both reads, with
unchanged operation execution and charge points.
Every cost-relevant metadata field SHALL survive this projection unchanged,
including `NodeKind::Attribute.derefed`: a borrowed operation SHALL distinguish
an explicit dereference from a bare field read with the same result. If the
admitted representation lacks that fact, then it cannot supply a lossless
`NodeRead`; FR-390's view admission SHALL report the missing charge semantics
before yielding a view. No projection SHALL invent the fact from erased
source information or treat the missing fact as equivalent execution.

`NodeRead` and the parameterized operation descriptors are plain read data,
not `Node`, `CheckedBody`, `CheckedGraph` or an admission witness. Constructing
a descriptor SHALL confer no authority to evaluate it. Only the sealed,
witness-bound input contract of
[FR-390](FR-390-evaluate-a-protocol-node-expression-from-a-checked-package.md)
SHALL supply these reads to S6a. No read projection SHALL construct a checked
term, call `construct`, validate an unchecked term or duplicate checking.
The descriptor types SHALL require only `core`, `alloc` and the existing
layer-C dependencies, and SHALL name no FSL or IR type.

### Checking authority

A checked term is a value whose existence claims that the checker or the
library binding admitted it: `Node`, `CheckedBody`, `CheckedExpression`,
`CheckedGraph`, `ExpressionRecord`, the scope view, every moved clause record, `Observations`,
`OperationSelection`, the semantic-graph projection, `ModelCorrespondence`,
`CheckedTypeNode`, the occurrence map and
`AdmittedIntegerDivision`. The moved plain value types (the node ids, the
operator and premise enums (`Operator` among them), both `Visit` types,
`Capability`, `DeclarationKey`, `OperationKey`, `DomainPackageRef`,
`DispatchOperation` and the admitted-operation data) claim nothing and keep
the visibility they have before the move. No code other than the checker
SHALL construct a checked term:

1. Every field of a checked term SHALL be private to `filament-checked`, so a
   struct literal or a field write from another crate fails to compile, and
   no accessor SHALL return a mutable reference into one. A moved checked
   term whose fields are `pub` before the move (such as `CheckedProtocol`
   and its member types, which `fsl-eval` reads field by field) SHALL expose
   read accessors in their place.
2. The only constructors of a checked term SHALL be the functions of
   `filament-checked`'s `construct` module, compiled only under its
   `construct` feature.
3. In FSL, only `fsl-semantics-check` SHALL enable `construct`. FR-060 rule T12-G
   SHALL allow calls into the `construct` module only from `fsl-semantics-check`'s
   `check` and its descendant modules, and in addition from `value::definition` for `AdmittedIntegerDivision`,
   with no debt list.
4. FR-059's direction check SHALL report, as an FB-05 violation, a resolved
   IR, RT or CG dependency on `filament-checked` with its `construct` feature
   enabled. A backend reads checked terms and never builds one.
5. Every `compile_fail` check that guards a moved type SHALL move with it
   and keep failing to compile, each with its `no_run` pair that compiles.
   These are TC-244 row 1's `CheckedGraph` struct literal (`check/mod.rs`)
   and `Node` checks (`check/ir.rs`), the `OperationSelection` checks
   (`check/state_clause.rs` and `check/mod.rs`'s `resolve_operation`), and
   and the `ImportView` checks in `library`.

No item SHALL be re-exported from its old `fsl_semantics::` path. Each
change that moves an item repoints every caller at once (ADR-011 §7.2). The
move MAY land in steps, in this order: expression terms; clause records;
`CheckedGraph`; each step leaves the workspace green.

### What a moved record offers

A moved record SHALL offer every value and read that the checker and the
evaluator took from the `check` type it replaces. Facts that only the
checker reads (refusals, normal forms, source regions, slot names, lowering
metadata) stay in checker-side tables.

**Body identity.** A `CheckedBody` SHALL carry a process-local identity: an
allocation-backed token, not a counter, minted by `construct` and passed
to the body's constructor, so that the checker can key its tables by it
before it publishes the body. Outside `construct`, only the `test-support`
body fixtures mint one. A clone keeps the token. A table finds an entry by
the token's lookup key, whose order differs between runs: no output SHALL
follow that order. The token is
no part of a body's equality or `Debug` text and no part of any structural
identity.
A fact keyed by body identity and `NodeId` SHALL NOT depend on a node's
location, because bodies that share a token may be relocated differently.

**Aggregate comparison.** `CheckedAggregate` carries `filament-checked`'s one
five-way comparison enum, the one its clock constraints carry; the checker
converts the `fsl-forms` comparison to it. Closure rule 2 does not move the
`fsl-forms` type.

**Hyper identity equality.** A moved `HyperIdentity` compares the model
aliases, the object parameters (name, alias and object type), the quantifier
prefix, both `match` conjunctions' normal bytes, the `align skip`
operations, the body bytes and the package-form steps. An object parameter's
overlapping populations are a checker-side fact and no part of it.

**Debug text.** A moved record whose `Debug` text goes through the shared
node table before the move SHALL write the same keys as table references,
and the fields it keeps in the order that text writes them. The text is not
identical: checker-only fields do not exist in the moved record. A field
that text writes with its keys in full MAY stay so; FR-400-AC-61 builds such
fields with no key.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-400-AC-1 | `filament-checked`'s manifest names only `filament-semantic-value`, `filament-exact`, `filament-walk`, `filament-canonical`, `serde`, `thiserror` and `ix-trace-rs` as normal dependencies, each but `ix-trace-rs` with default features off, and names no FSL crate in any table. In FSL, TC-390's table check asserts that `fsl-semantics-check` is the only crate that enables `filament-checked`'s `construct` feature; a fixture manifest in which `fsl-eval` enables it fails the check, naming the crate and the table. | Test |
| FR-400-AC-2 | The import-direction check reports, in the shipped (non-`#[cfg(test)]`) modules of `fsl-eval`, no `fsl_forms` item and no item defined in `fsl_semantics_check::check`, by any `fsl_semantics` or `fsl_semantics_check` path, other than `ValueFunctionFamily`, `ProtocolClauseFamily` and the package-admission items of FR-060 T12-H; `fsl-eval` names `WrongSnapshotCause` at `filament_semantic_value::call`. A fixture shipped `fsl-eval` module that imports `fsl_semantics::check::PackageDeclarations` or `fsl_semantics_check::check::PackageDeclarations` is reported with its file and line. | Test |
| FR-400-AC-3 | Run on the FSL tree, rule T12-G reports `passing`. A fixture call to a `filament_checked::construct` function from `fsl-eval`, `fsl-package` or `fsl-semantics`' `model` reports `failing` with the call site's file, line and module, and so does an `AdmittedIntegerDivision` constructor call from `model`. FR-059's check reports an RT graph whose `filament-checked` dependency enables `construct` as one FB-05 violation, and the same graph without the feature as clean. | Test |
| FR-400-AC-4 | In FSL, outside `filament-checked`, a struct literal of `CheckedGraph`, `CheckedBody`, `Node` or `OperationSelection` and a write to a `Node` field each fail to compile, and each paired `no_run` block naming the same type compiles. In `agent-ix/filament-eval`'s own gate, a doctest of `filament-checked` built with default features, where `construct` is off, shows that a call to a `construct` function fails to compile; FSL cannot run that clause, because feature unification turns `construct` on for its workspace. | Test |
| FR-400-AC-5 | No `fsl_semantics::` path to a moved item resolves: `fsl_semantics::check::CheckedBody`, `fsl_semantics::check::CheckedGraph`, `fsl_semantics::CheckedGraph`, and `fsl_semantics::model::key::DeclarationKey` each fail to compile from another crate, and no F or layer-2 path names a value that moved to SV. | Test |
| FR-400-AC-6 | **RETIRED (kernel identities are structural keys, not minted by hashing; there is no minting constructor to forbid).** | Test, retired |
| FR-400-AC-7 | After the move, `fsl-eval`'s suite, the FR-262 tests and FSL's checked-package conformance invocation `FSPEC_DIR=<FSpec repository> cargo test -p fsl-package --lib checked_v2` pass without edits to their expected values. | Test |
| FR-400-AC-8 | Before the first move step, a test over a fixture unit with a function, a dispatch table, a `model` selection, a state clause and a protocol compares, for equality between `origin/main` and the working tree: every node's `Location`, every `NodeKey` and `DeclarationKey`, every model-correspondence entry, the `SourceRegion` each `Location` resolves to, and the code, cause and locus of the FR-096 refusal record of a refusing evaluation of that unit. After each move step, the same test passes. | Test |
| FR-400-AC-9 | `filament-checked` builds for `thumbv7em-none-eabi` with default features off, and its manifest forbids unsafe code; no normal or build dependency in FSL enables its `test-support` feature. | Test |
| FR-400-AC-10 | After the move, `fsl_semantics::model::key::EffectiveDeclarationPreimage::identity` resolves from another crate. | Test |
| FR-400-AC-11 | A stored `NodeKind` and its `NodeRead` projection match the same exhaustive generic enum: every variant, nested operand position, literal value, metadata/evidence identity, checked type and location are preserved. A probe variant makes both evaluator paths non-exhaustive. No parallel operation enum exists; the layer-C read descriptors compile without `std`, FSL or IR dependencies. | Test |
| FR-400-AC-12 | Constructing a `NodeRead` or a parameterized operation descriptor cannot create a checked term or an admitted FR-390 view: passing a descriptor to the public evaluator as a checked input fails to compile. Existing checked-term constructor and mutation rejection checks remain failing, with their positive pairs compiling. | Test |
| FR-400-AC-13 | For FR-931-AC-13's leaves, the in-process read and the reader-backed read of each `case`, `let` and nested `case` binding site give equal declared names in equal positions (outer arms `Circle` `[r]`, `Rect` `[w, h]` and `[_, h]`, `Empty` `[]`; inner arms `Circle` `[x]`, `Rect` `[a, b]`, `Empty` `[]`; `let` `k`); evaluating each leaf gives the same outcome and charges with every binder renamed. | Test (TC-3039) |
| FR-400-AC-14 | For each effective declaration produced by an admitted row of FSpec TC-195, `EffectiveDeclarationPreimage::identity` returns the FR-150 structural pair `{owner_effective_type, original}` unchanged in the checked-package/v2 `model_correspondence` reader result; it emits no digest. Literal checks include N01: type `A` has `{owner_effective_type: null, original: {package: "test/orders", node: "ix://test/orders/A"}}`, type `B` has `{owner_effective_type: null, original: {package: "test/orders", node: "ix://test/orders/B"}}`, and member `(B, A/x)` has `{owner_effective_type: {owner_effective_type: null, original: {package: "test/orders", node: "ix://test/orders/B"}}, original: {package: "test/orders", node: "ix://test/orders/A/x"}}`; N02: type `D` has `{owner_effective_type: null, original: {package: "test/orders", node: "ix://test/orders/D"}}` and member `(D, A/x)` has `{owner_effective_type: {owner_effective_type: null, original: {package: "test/orders", node: "ix://test/orders/D"}}, original: {package: "test/orders", node: "ix://test/orders/A/x"}}` exactly once, with inherit facts linked to `(B, A/x)` then `(C, A/x)`. | Test |
| FR-400-AC-15 | For FSpec TC-195 N01's type `B`, the unmutated facts `qualify` ordinal `0` then `inherit` ordinal `1` pass `EffectiveDeclarationPreimage::validate_derivation`; swapping those fact rows while retaining their ordinals refuses as `UnsortedDerivation` with position `0` and ordinal `1`. | Test |
| FR-400-AC-16 | A preimage with `owner_effective_type: null`, original key `{package: "test/orders", node: "ix://test/orders/A/x"}`, and two facts at ordinals `0` and `1`, both `rule: {identity: "filament.model.normalize.qualify/v1"}`, both `inputs: [{package: "test/orders", node: "ix://test/orders/A/x"}]`, and both `parent: null` refuses as `DuplicatePath{earlier: 0, later: 1}`. | Test |
| FR-400-AC-17 | After the move, `fsl_semantics::model::key::EffectiveDeclarationPreimage::validate_derivation` resolves from another crate. | Test |
| FR-400-AC-18 | `filament_checked` does not expose `EffectiveDeclarationPreimage`. | Test |
| FR-400-AC-19 | `filament_checked` does not expose `Fact`. | Test |
| FR-400-AC-20 | `filament_checked` does not expose `RuleRef`. | Test |
| FR-400-AC-21 | `filament-checked`'s `DeclarationKey` has no `identity` method; a call to it from another crate fails to compile. | Test |
| FR-400-AC-22 | `filament-checked`'s `DeclarationKey` has no `validate_derivation` method; a call to it from another crate fails to compile. | Test |
| FR-400-AC-23 | No `filament-checked` item names `ModelRefusalCause`. | Test |
| FR-400-AC-24 | A clone of a `CheckedBody` answers that its identity is the same token as its source's, and the two give equal lookup keys. | Test |
| FR-400-AC-25 | Two bodies constructed from equal nodes with two separately minted identities compare equal and print equal `Debug` text, while their identities answer that they differ and give unequal lookup keys. | Test |
| FR-400-AC-26 | From a crate that does not enable `construct`, a call to `filament_checked::construct::body_identity` and a call to `BodyIdentity::mint` each fail to compile, and the paired block that reads `CheckedBody::identity` compiles. | Test |
| FR-400-AC-27 | A generic bound of `PartialOrd`, of `Ord` and of `Hash` on `BodyIdentity` each fails to compile from another crate. | Test |
| FR-400-AC-28 | A body and a relocated copy of it, constructed with one identity token and different node locations, give equal lookup keys, so a fact recorded under that key and a `NodeId` before relocation is read through either body. | Test |
| FR-400-AC-29 | For every `NodeKind` variant, a checked node's child iterator taken from the front yields the children `try_for_each_child` visits, in that order, taken from the back yields them reversed, and reports their exact remaining count, including when the two ends are consumed alternately. Its allocation bound is NFR-141-AC-6. | Test |
| FR-400-AC-30 | Over a body that holds a node unreachable from its root, the location traversal and the node traversal of a `CheckedBody` each visit every node once in index order with `len + 2` work calls of one unit (one before the iterator is taken, one before each advance); when any work call fails, the traversal returns that error and visits no further node. | Test |
| FR-400-AC-31 | A `CheckedExpression` returns the formed units it was constructed with. | Test |
| FR-400-AC-32 | A `CheckedProtocolNodeKeys` returns every run-tree node key, channel key, role key, terminal key and expression binding (location and binders) it was constructed with. | Test |
| FR-400-AC-33 | A `CheckedControl` constructed with any of the `ProtocolNodeKind` variants returns that same variant, `Effect` and `Commit` included. | Test |
| FR-400-AC-34 | `CheckedControl::step` returns the event step for `Effect`, `Event` and `Commit`, and for every other `ProtocolNodeKind` the step of the same construct. | Test |
| FR-400-AC-35 | A `CheckedModelRelation` returns the component reads it was constructed with: for each location, the execution index and observation. | Test |
| FR-400-AC-36 | A probabilistic-claim `CheckedPredicate` admitted from a package returns the claim occurrence it was constructed with, and a source or clock-reading predicate returns none. | Test |
| FR-400-AC-37 | A clock-reading `CheckedPredicate` returns its clock parts in order, each with its optional data predicate and its clock constraints, and has no body and no package node; a predicate over the discrete state returns no clock parts. | Test |
| FR-400-AC-38 | On a thread with a 512 KiB stack, a `CheckedPredicate` whose clock parts' data predicates nest 100,000 deep is cloned, compares equal to its clone, compares unequal to a nest that differs only at the deepest level, formats with `Debug` and drops. | Test |
| FR-400-AC-39 | `CheckedStateClause` and `CheckedOperationClause` each return a borrowed map from location to observation that holds exactly the observations they were constructed with. | Test |
| FR-400-AC-40 | Two `HyperIdentity` values that differ only in the universal `match` conjunction bytes compare unequal, and so do two that differ only in the existential ones. | Test |
| FR-400-AC-41 | A probabilistic-claim `CheckedPredicate` read as a `StatePredicate` answers its own body, claim occurrence, package node and slot count. | Test |
| FR-400-AC-42 | A `CheckedOperationClause` read as a `StatePredicate` answers its body and slot count, and no claim occurrence, package node or package expression. | Test |
| FR-400-AC-43 | A `CheckedTimedPredicate` read as a `StatePredicate` answers its body, package expression and slot count as constructed. | Test |
| FR-400-AC-44 | A `CheckedTemporalClause` returns, by formula node index, each window aggregate's kind, window, minimum count and comparison it was constructed with; a duration window returns its bounds and unit node. | Test |
| FR-400-AC-45 | A `CheckedTemporalClause` returns the property form it was constructed with, including none. | Test |
| FR-400-AC-46 | A `CheckedTemporalClause` that has a time binding (or a role unit) returns the FR-234 timed property form of its formula and activation, with one case for each of `TimedInvariant`, `BoundedWindow` (with its horizon), `TimedSafety` and `TimedLiveness`; a clause with neither returns none. The form follows the time binding, not the profile: the same clause under two profiles returns the same form. | Test |
| FR-400-AC-47 | `filament-checked` declares one five-way comparison enum, and both its clock constraints and its window aggregates carry that type. | Test |
| FR-400-AC-48 | A checked temporal clause node answers that an atom reads a capture exactly when its `holds` condition, or its aggregate's value, filter, predicate or threshold expression, reads a local in a capture slot (the captures follow the `over` slot and the trigger binder's slot, when there is one). | Test |
| FR-400-AC-49 | A checked temporal clause node returns the indices of the captures its `holds` conditions read, ascending and each once, and as its captured read the first of them, or none. | Test |
| FR-400-AC-50 | A checked temporal clause node returns as dead exactly the captures that its `holds` conditions read and whose every read there is a direct operand of an equality or inequality whose other operand reads a step identity and no capture; one other read of a capture keeps it out. | Test |
| FR-400-AC-51 | A hyper `ObjectParameter` returns the model alias it was constructed with, and two parameters that differ only in alias compare unequal. | Test |
| FR-400-AC-52 | A `CheckedRefinement` returns the concrete model's object types it was constructed with, in order. | Test |
| FR-400-AC-53 | A checked time source reference returns the time source kind, with a tick source's operation and period, and the optional tick operation declaration key it was constructed with. | Test |
| FR-400-AC-54 | A checked probabilistic claim returns its subject as the model alias and the domain package reference it was constructed with. | Test |
| FR-400-AC-55 | A claim subject answers that it owns an operation, a workload or an alias and package pair exactly when both the alias and the package identity equal its own; the same alias on another package is not owned. | Test |
| FR-400-AC-56 | A `Workload` returns the identity of the domain package its model alias is bound to, also when it carries no model declaration key. | Test |
| FR-400-AC-57 | With the `std` feature, a `CheckedProtocolBinderKey` named `x`, at level 0, with no introducing node and one key (package `pkg`, one text segment `k`, ordinal 1) as both its node and its semantic type, formatted through `node_table::scoped`, writes exactly `WithNodes { value: CheckedProtocolBinderKey { name: "x", level: 0, introducing: None, node: #0, semantic_type: #0 }, nodes: {#0: pkg:["k",]:1} }`, and its own `Debug` writes exactly `CheckedProtocolBinderKey { name: "x", level: 0, introducing: None, node: NodeKey(pkg:["k",]:1), semantic_type: NodeKey(pkg:["k",]:1) }`. | Test |
| FR-400-AC-58 | The whole public API of `BodyIdentity` is `Clone`, `ptr_eq`, `lookup_key` and a `Debug` that writes exactly `BodyIdentity`; its field is private, so reading it from another crate fails to compile. | Test and Inspection |
| FR-400-AC-59 | The whole public API of `BodyLookupKey` is `Clone`, `Copy`, `Eq`, `PartialEq`, `Ord`, `PartialOrd` and a `Debug` that writes exactly `BodyLookupKey`; its field is private, so reading it from another crate fails to compile. | Test and Inspection |
| FR-400-AC-60 | From another crate, a write to the `identity` field of a `CheckedBody` fails to compile, and so does assigning a new token through the reference `CheckedBody::identity` returns. | Test |
| FR-400-AC-61 | With the `std` feature, each record named here is built with one key in every field listed for it and no node or occurrence key anywhere else, and the pair of the record with itself is formatted through `node_table::scoped`: the `value` part writes each listed field, in the listed order, as `#0` and holds no `NodeKey(`, and `nodes` holds one entry. `CheckedAttempt` (`anchor`, `frame`, `contracts`); `CheckedFunction` (`identity`); `CheckedFunctions` (each function's `identity`); `CheckedJoinPolicy::Predicate` (`function`); `CheckedParallel` (`policy`); `CheckedModelRelation` (`identity`); `CheckedOperationFrame` (`anchor`, `frame`); `CheckedOperationNodes` (`anchor`, `frame`); `CheckedProtocolBinderKey` (`node`, `semantic_type`); `CheckedProtocolNodeKeys` (`clause`, `nodes`, `channels`, `roles`, `compensations`, `terminal`, `binders`, `expressions`); `CheckedProtocol` (`attempts`, `compensation_operations`, `node`); `CheckedRefinement` (`populations`, `concrete_protocol`, `abstract_protocol`, `abstract_subject`, `concrete_subject`); `CheckedPopulationRow` (`order_key`); `CheckedStateClause` (`identity`); `CheckedTemporalClause` (`clock_binding`); `CheckedTemporalClauseNode` (`clause`, `identity`, `over`); `CheckedTypeNode::Composite` (`node`, `declaration`); `TypeSlot::Composite` (its key); `CheckedTypeInvariant` (`applies_to`); `CheckedTaskSet` (`unit_node`, `dimension_node`); `CheckedTaskSets` (`task_sets`); `CheckedTimeSourceRef` (`model_node`); `CheckedTimedModel` (`model_node`, `place_nodes`); `CheckedVariantType` (`node`); `OccurrenceMap` (each entry's node). | Test |
| FR-400-AC-62 | For every semantic node of the FR-400-AC-8 fixture unit, the projection answers the same value-node flag, application `Operator` and function parameter keys as the `SemanticGraph` node, holds no other key, and lists its keys in the semantic graph's order. | Test |
| FR-400-AC-63 | A projection lookup in a graph of `n` semantic nodes makes `n + 2` calls of `work(1)` and `n` calls of `compare(held, key, 1)`, interleaved as under Graph lookups and work charges, with the same log for a present and an absent key. | Test |
| FR-400-AC-64 | Over the corpus, a recording budget's log of `(operation, keys, count)` for the point-at-a-location lookup, the point among occurrences and the walk over every point equals the log recorded from `origin/main` before the move and committed as a fixture. | Test |
| FR-400-AC-65 | For each of those lookups, a budget that denies its `k`-th `compare`, and one that denies its `k`-th `work`, receives its own error back unchanged and no later call, at the same step as before the move. | Test |
| FR-400-AC-66 | In a unit that imports one library under two qualifiers, `imported_graphs()` yields that library once, at the first qualifier's position, and the sequence of package names and the diagnostic work charged over it equal those before the move. | Test |
| FR-400-AC-67 | When two imported libraries export one callee, `imported_graph(callee)` returns the graph of the first in qualifier order; for a callee no import exports it returns none. | Test |
| FR-400-AC-68 | The graph that the scope view returns for an import and the `checked()` graph of the imported unit's checker-side record carry the same graph identity; a clone of a graph keeps its identity, and two graphs constructed separately from equal content have different ones. | Test |
| FR-400-AC-69 | A `CheckedHyperClause` returns the subject models it was constructed with. | Test |
| FR-400-AC-70 | For every hyper clause of the corpus, on the source route and on the package route, `CheckedHyperClause::fairness_preserving_copy_group` returns the group recorded from the checker's derivation on `origin/main`, and `filament-checked` has no public item that builds a `CopyGroup` without `construct`. | Test |
| FR-400-AC-71 | A `CheckedModelRelation` returns the execution aliases it was constructed with. | Test |
| FR-400-AC-72 | A `CheckedRefinement` returns the step spellings and the v2 emission identity, or the emission error, it was constructed with, for each of the three errors. | Test |
| FR-400-AC-73 | A checked probabilistic claim returns the claim occurrence and profile it was constructed with. | Test |
| FR-400-AC-74 | A checked time source returns the model, unit, nodes, tick key and kind it was constructed with, and no source span. | Test |
| FR-400-AC-75 | For each claim occurrence, the graph returns the population `DeclarationKey`s or the fault it was constructed with. | Test |
| FR-400-AC-76 | For each time unit, the graph returns the scale it was constructed with, or which of unknown, no time dimension and unreadable holds. | Test |
| FR-400-AC-77 | The wire name and semantic form of every `Operator` variant are unchanged: the canonical-label test passes with an unedited expected file. | Test |
| FR-400-AC-78 | S3 passes the reward evaluator a `filament_checked::CheckedGraph` whose identity is the one the returned checker-side record's `checked()` graph carries; `fsl_semantics::model::reward::RewardEvaluator` resolves from another crate and no `fsl_semantics::check` path to it does. | Test |
| FR-400-AC-79 | Over a fixture tree in which `fsl-semantics` defines items in `check`, the import-direction check reports, each with its file, line and defining path, a shipped `fsl-eval` reference to one of them through a `pub use` re-export in another module, through a renamed re-export, through a `type` alias, through a glob re-export, through a glob import of a module that re-exports it, and through an `fsl-eval` `use ... as` alias of the crate or of a module, including one inside a nested `use` group. The same holds for a reference through an `extern crate ... as` rename at the `fsl-eval` crate root and through a `package =` dependency rename. A re-export of an item defined outside `check`, and the same references in `#[cfg(test)]` code, give none. | Test |
| FR-400-AC-80 | An allowance for a defining path covers the references to that item and what is under it, and no other, and records their number. With exactly that many it suppresses them. With more or with fewer, including none, or past its expiry date, the check fails; with more, the references are reported. Two references on one line count as two. | Test |

## Dependencies

- [FR-262](FR-262-evaluate-values-and-calls-at-any-depth.md) Ownership and
  admission: the separation this requirement states.
- [FR-060](FR-060-check-fsl-api-surface-boundary.md): the API-surface check
  that evaluates T12-G.
- [FR-059](FR-059-check-backend-dependency-direction.md): the backend
  direction check that refuses a backend enabling `construct`.
- FSpec FR-150 defines effective-declaration identities as structural pairs
  `{owner_effective_type, original}`; its TC-195 N01/N02 model cases give
  literal chain and diamond examples. FSpec FR-322-AC-553 defines the closed
  `model_correspondence` body: one literal-type table and members containing
  only `{type_ref, value}`. The literal kind is determined by the referenced
  table entry. Contract IR FR-019 owns the shared typed representation used by
  the FSL writer and strict reader; neither side defines a mirror shape.
  FSpec TC-234 I06 records that the former effective-declaration vectors and
  their hash were withdrawn; this requirement uses the current structural
  criteria and does not require their publication.
- [FR-096](FR-096-stage-limits-refusal-records-and-readers-carry-a-locus.md):
  the refusal-record locus the checker-side record keeps.
- [ADR-011](../decisions/ADR-011-stage-dag-and-dependency-architecture.md)
  §6.1 layer C, FB-05, FB-14 and §7.3 X-13.
- [FR-185](FR-185-declare-random-parameters-workloads-and-rewards.md): the
  reward evaluator port.
- [FR-226](FR-226-state-the-code-link-preconditions-of-a-weak-memory-verdict.md)-AC-13 and AC-16:
  the diagnostic work charges the graph lookups keep.
- AD-001 slice S2 (IR-586). S0 (IR-583) and S1 (IR-585) move the evaluation
  vocabulary (FR-401),
  and S6 (IR-590) builds the no_std evaluator on this boundary.

---
id: FR-390
title: "Evaluate a protocol node's expression from a checked package at S6a with shared accounting"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-024
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-012
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-027
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-090
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-100
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-106
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-107
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-218
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-285
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-381
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-383
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-400
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-569
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-091
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-141
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-142
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-143
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-149
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-441
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-016
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-049
    type: references
  - target: ix://agent-ix/filament-specification/FR-322
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-464
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-465
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-466
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-056
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-057
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-058
    type: depends_on
  - target: ix://agent-ix/filament-semantic-value/FR-130
    type: depends_on
---
# FR-390: Evaluate a protocol node's expression from a checked package at S6a with shared accounting

## Description

S6a SHALL evaluate one expression of one protocol node of a `CheckedPackage`:
an activation guard, a capture initializer, a retry relation, a recovery
predicate, a trigger guard, a control's constraint, guard, visible entry or
`related` end, a finish or terminal condition, a role's lifetime or a channel's
key. The expression is the term the package holds in the node's body (FSpec
FR-464, FR-465, FR-466). The caller supplies the value of every binder and
every captured value the expression reads, and an observation when a supplied
value names a model object. Evaluation reads the package and the supplied
values and nothing else.

A capture is a frozen value. The protocol evaluates a registration capture when
the obligation registers and an activation capture once when it activates
(FSpec FR-466), and a protocol capture once when the protocol starts; each
result is fixed from then on (FR-218). The evaluator models this one way: a
capture slot is a call that evaluates the capture's initializer from the
supply of its own stage and returns the capture's value; every later slot (a
trigger guard, a retry relation, a recovery predicate, a constraint) takes the
captured values it reads as part of its supply, and the evaluator never
recomputes a capture it is given.

A consumer evaluates one expression per call: it evaluates a compensation's
registration capture at registration, its activation capture at activation, and
then its trigger guard, retry relation and recovery predicate as the protocol
reaches them, each as its own call. The calls that the caller gives one
`Meter` accumulate their charges in it, so a compensation's work is accounted
once across them (FR-255's ten `filament.value.accounting/v1` counters). A call
that passes a fresh meter is accounted alone.

## Use case

A protocol runtime holds the checked package of a refund protocol. When a
payment effect occurs it evaluates the refund's registration capture from the
payment record and keeps the captured total. When a shipment fails it
evaluates the activation capture from the failed shipment. Later it asks
whether the trigger guard holds, whether the retry relation admits a second
attempt after a first, and whether the refunded amounts satisfy the recovery
predicate, each time supplying the two attempts or the refunded record and the
captured values it kept. The retry and recovery calls see the total as it
was registered, whatever the payment record holds by then, and receive a
Boolean, an undefined result with its cause, or an incomplete result that
names the counter or the value that stopped the evaluation.

## Inputs

- One admitted evaluation view of either an in-process `CheckedPackage` or
  the complete package admitted by the contract reader from the v2 protocol
  nodes FR-383 emits (FSpec FR-464), as the bridge below defines. An
  `ImportView`, a free-standing term and a decoded wire graph are not inputs.
- A `ProtocolSlot { node, member, index }`:
  - `node` is the node key of a `protocol` node;
  - `member` is the name of the node's body binding that holds the expression,
    as the slot table below lists it;
  - `index` is the position within a list member, and is present exactly for
    such a member.
- A `ProtocolSupply<'a> { binders, observation }`:
  - `binders`: the supplied sources, each a binder node key paired with a
    `ProtocolSuppliedValue`. It contains the existing `SuppliedValue` (a value
    of FR-106's closed value grammar or `Unavailable(cause)`) and a sequence of
    `ProtocolReferenceOccurrence` entries. Each occurrence pairs a path rooted
    at that binder, expressed with
    `filament_semantic_value::admission::PathStep`, with the exact checked
    population declaration `NodeKey` that the caller used to construct that
    reference. The path identifies one reference occurrence in the supplied
    value: the root reference has an empty relative path; a reference inside a
    record, a present option or a sequence has the corresponding field,
    option-value or index steps. This is provenance for the value already
    supplied, not a second value, object identity or population-membership
    claim. A captured value is supplied under its capture's binder key;
  - `observation`: `Option<&'a filament_semantic_value::admission::ObservationAdmission<fsl_package::observation::AdmittedProtocolObservation<'a>>>`,
    using FSV's existing generic directly as FR-106 defines. Its `Admitted`
    arm carries a current-snapshot authority for the evaluated view and the
    protocol's selected model; its other arms retain the original admission
    result. It is required exactly when a supplied source value contains a
    reference, including a nested reference. It carries no raw snapshot,
    provision or caller-constructed `Observation`.
  `ProtocolSuppliedValue` and `ProtocolReferenceOccurrence` are FSL
  layer-5 supply wrappers around the existing supplied value and shared path
  vocabulary. They SHALL NOT change `ObjectReference` identity, create a
  second admission result/carrier, contain raw snapshot or call inputs, or
  infer a population from object presence or from a model/type match. The
  checked `NodeKey` in each occurrence selects the intended population even
  when several declarations have the same normalized universe and effective
  member type. A caller SHALL be able to construct a supplied value with the
  existing typed `SuppliedValue` and its occurrence entries; the wrapper
  exposes no mutable admitted authority. Admission rechecks every supplied
  node against the selected view, so constructing an occurrence does not
  grant it authority.

The public FSL layer-5 input types SHALL be:

```rust
pub struct ProtocolReferenceOccurrence {
    pub path: Vec<filament_semantic_value::admission::PathStep>,
    pub population: filament_exact::NodeKey,
}

pub struct ProtocolSuppliedValue {
    pub value: fsl_eval::value::SuppliedValue,
    pub references: Vec<ProtocolReferenceOccurrence>,
}

pub struct ProtocolSupply<'view> {
    pub binders: Vec<(filament_exact::NodeKey, ProtocolSuppliedValue)>,
    pub observation: Option<&'view filament_semantic_value::admission::ObservationAdmission<
        fsl_package::observation::AdmittedProtocolObservation<'view>,
    >>,
}
```

`path` is relative to the source value root and uses the shared typed field,
option-value and index steps; `population` is the checked declaration node
key in the selected model. An empty path therefore describes a root
reference. `value` is the existing FSL supplied-value type; these wrappers add
only the occurrence-to-declaration association and do not define a new value
grammar, result type or checker. `ProtocolSupply` remains the sole supply
accepted by `evaluate_protocol_slot`.

The public entry remains the S6a protocol-slot method, with the existing
failure and meter types:

```rust
pub fn evaluate_protocol_slot(
    &self,
    slot: &fsl_eval::value::ProtocolSlot,
    supply: &fsl_eval::value::ProtocolSupply<'_>,
    meter: &mut filament_exact::Meter,
) -> Result<fsl_eval::value::ProtocolSlotEvaluation, filament_eval::CallFailure>;
```

- A `Meter` (FR-107).

The slots of a protocol node:

| Node | `member` | Stage (FSpec FR-464) | `index` |
| --- | --- | --- | --- |
| clause | `activation.guard` | `protocol-activation` | none |
| clause | `captures` | `protocol-capture` | the capture's position |
| role | `replication.until` | `role-lifetime` | none |
| channel | `ordering.key` | `channel-key` | none |
| compensation | `registration_captures` | `registration-capture` | the capture's position |
| compensation | `trigger.guard` | `trigger-guard` | none |
| compensation | `activation_captures` | `activation-capture` | the capture's position |
| compensation | `retry.relation` | `retry` | none |
| compensation | `recovery.predicate` | `recovery` | none |
| `choice` | `cases.guard` | `run` | the case's position in label order |
| `choice`, `repeat` | `visible` | `run` | the entry's position |
| `repeat` | `guard` | `run` | none |
| `check` | `condition` | `run` | none |
| `send`, `receive`, `attempt`, `effect`, `event` | `related.from`, `related.to` | `run` | the `related` record's position |
| `send`, `receive`, `attempt`, `effect`, `event`, `commit` | `constraint` | `run` | none |
| `finish` obligation | `constraint` | `finish` | none |
| `terminal` obligation | `condition` | `terminal` | none |

A `repeat`'s `proof.invariant` and `proof.variant` are not slots of a step:
S3 checks and records them (FR-218), no protocol step evaluates them, and the
protocol model checker reads them only to discharge the repeat's invariant
and termination obligations over the explored subject (FR-730).

## Outputs

`Result<ProtocolSlotEvaluation, CallFailure>`:

- `ProtocolSlotEvaluation::Evaluated`, holding FR-090's `Evaluation`. The
  `Evaluation` is `Completed` with a Boolean for a guard, relation, predicate,
  condition or constraint; with the term's value for a capture (the capture's
  frozen value, of its declared type), a `visible` entry, a `related` end or a
  key; or `Undefined`, `Refused` or `Incomplete`, or a family result, as
  FR-107 and FR-100 map them.
- `ProtocolSlotEvaluation::Unavailable`, holding the binder supplied as
  `Unavailable`, its cause and the location of the read that met it as an
  `Option`: for a view backed by a reader (a checked-package v2 view), the read's
  leaf takes its location from its own admitted node (FSpec FR-322-AC-310), and
  the location is `None` when the admitted wire carries no leaf location for
  that read; FSL never invents one. Category incomplete.
- `CallFailure::Admission(Box<CallAdmissionFailure>)` for a selection or
  supply refused or left incomplete before S6a. `CallAdmissionFailure` is the
  one closed `Refused`/`Incomplete` result owned by filament-eval; each variant
  carries the original shared FSV `AdmissionRecord` and the checked-package
  locus, including a population node where completeness fails, as shared
  FR-130 requires. No FSL-owned mirror call-admission record or fault type is
  introduced, and nothing is charged.
- `CallFailure::Fault(InternalFault)` for an S6a invariant break, as FR-107.

Exit statuses are FR-285's `Category::exit_code` of the outcome's category and
FR-100's outcome mapping, unchanged: a completed value 0, an undefined result
10, a refusal 20, an unsupported construct 21, an incomplete result 22.

## Behavior

### The arm

- The `ProtocolClause` arm of the S6a seam SHALL serve this evaluation with the
  one call to its `evaluate` hook that FR-107 gives it. `S6aFamilyKind` gains
  no variant, and the seam matches the arm with no `_` arm.
- `CheckedPackageEvaluation` SHALL gain `evaluate_protocol_slot(&self, slot:
  &ProtocolSlot, supply: &ProtocolSupply, meter: &mut Meter) ->
  Result<ProtocolSlotEvaluation, CallFailure>`.
- The evaluator SHALL be the one S6a evaluator over the package's terms. It
  holds no second interpreter and reads no serialized form: a package the
  contract reader returns for FR-383's emitted nodes gives the same
  `ProtocolSlotEvaluation` and the same charge log as the checked package that
  was emitted.

### API contract

The result of `evaluate_protocol_slot` is `Result<ProtocolSlotEvaluation,
CallFailure>` with exactly these success shapes: `ProtocolSlotEvaluation::Evaluated`
and `ProtocolSlotEvaluation::Unavailable`; a selection or supply refused or
left incomplete before S6a is `CallFailure::Admission(Box<CallAdmissionFailure>)`,
and an S6a invariant break is `CallFailure::Fault(InternalFault)`. The protocol
slot is selected only by this call: `run_clause` and FR-312's request carry no
protocol slot.

### One admitted checked-term view

FSL SHALL define one sealed `fsl_eval::value::CheckedTermView` contract in
layer 5. Its concrete layer-4 input carrier SHALL be
`fsl_package::evaluation_view::AdmittedEvaluationView<'a>`, with private variants
that borrow either `&'a CheckedPackage` or the successful I2 read's retained
admitted package, source map, effective limits and admitted dependency closure.
The reader variant MAY retain plain kernel values/types and read descriptors
projected from that witness; it SHALL retain no newly constructed checked term.
The in-process entry SHALL be `CheckedPackage::evaluation_view(&self) ->
AdmittedEvaluationView<'_>`; the successful I2 read SHALL expose
`evaluation_view(&self) -> Result<AdmittedEvaluationView<'_>, ViewFailure>` over its retained
`Arc<filament_contract_model::CheckedPackageV2>`. The reader-result entry and its
IR variant SHALL exist only with `std`. The view contract and in-process
variant SHALL introduce no IR or `std` dependency into the no_std path.

The reader's retained admitted package is the witness: a caller SHALL NOT
construct the reader variant from `CheckedSemanticGraphV2`, `CheckedTerm`,
`ImportView`, bytes, or a deserialized value. A refused, limited, cancelled or
faulted I2 read SHALL yield no view. The view SHALL retain the reader's exact
identity, source-map and dependency associations for its entire lifetime.
Exposing the successful reader result does not change I2 admission or its
existing staged refusal vocabulary.

Under `std`, `fsl-package` SHALL expose its existing checked-package v2 read
operation and the successful `V2Read` carrier, with its fields private.
`V2ReadOutcome` SHALL remain
`Result<Staged<V2Read>, StageFailure<V2ReadRefusal>>`. The read operation's
evidence input SHALL be an FSL-owned read-evidence wrapper. It SHALL pair the
existing IR `CheckedPackageEvidence` used for I2 admission with the authentic
selected-identity rows produced by FSL's model-selection identity stage
(QSL-1377). Those rows SHALL be retained from the selected model through the
checked package and its emission, and SHALL accompany that emission's bytes
when they are read. The wrapper SHALL NOT derive, reconstruct or infer any
identity row from package bytes, decoded nodes, display names or source text.

After I2 successfully admits the package, FSL SHALL join the retained producer
rows to that exact admitted package using IR's `SelectedExactIdentities`
projection. The resulting identity witness SHALL remain associated with the
successful `V2Read` for its lifetime. `V2Read::evaluation_view(&self)` SHALL
remain a no-argument reader-result entry. If the successful read has no
producer rows, contains a row that does not identify an admitted identity, or
contains a row for a different model/package, evaluation-view creation SHALL
return the typed `ViewFailure::Unsupported` with respectively
`MissingIdentityWitness`, `UnknownIdentityWitness` or
`ForeignIdentityWitness` at the deterministic package-wide locus. Each case
SHALL yield no partial view, SHALL charge no evaluation meter, and SHALL leave
the successful I2 read and its staged result intact. A failed I2 read retains
its existing staged result. This exposes the existing admission result; it
does not add a second reader.

The protocol-slot selector SHALL be owned by `fsl-package` and SHALL run
behind `AdmittedEvaluationView`. The layer-5 sealed
`fsl_eval::value::CheckedTermView` resolver SHALL translate the requested
layer-5 slot into fsl-package's own public, plain-data typed slot descriptor.
The descriptor SHALL be fsl-package's input type, not a shared layer-C type;
it SHALL contain selection data only, confer no authority, and include no
layer-5 type. The resolver SHALL delegate that descriptor to the view and
SHALL NOT perform a second selection or mint a handle. The single
fsl-package selector SHALL validate the descriptor against the exact admitted
view and apply the selection and source-ordering rules below. Its result
SHALL contain the opaque root handle and ordered plain-data source
descriptors; the layer-5 resolver SHALL forward those as
`SelectedProtocolTerm` without selecting again or constructing a handle.

`SelectedProtocolTerm` SHALL have private fields and read accessors for the
selected expression handle and ordered source descriptors. Each descriptor
SHALL expose the admitted binder's `NodeKey`, level, `ValueType` and read
location. `TermHandle<'a>` SHALL be an opaque fsl-package-owned value tied to
the exact borrowed `AdmittedEvaluationView` and owning body. Its fields and
constructor SHALL be private to the fsl-package module that owns
`AdmittedEvaluationView`; its opaque type MAY be named and borrowed through
public read interfaces. That view SHALL mint a handle only after validating
the typed descriptor and the selected expression against its admitted owner.
Operand handles SHALL retain that same owner; dependency calls SHALL resolve
within the exact admitted closure. A handle SHALL be unavailable from an
integer, `NodeKey`, `CheckedNode`, decoded graph, free-standing term or
another view. `ProtocolSlot`, `SelectedProtocolTerm`, source descriptors and
`CallFailure` SHALL remain layer-5 inputs and results; layer 4 SHALL import
none of those layer-5 types.

The fsl-package descriptor SHALL not be a mintable authority or a
checked-term construction capability. The public API SHALL expose no
constructor for a `TermHandle`; it SHALL expose handles only as results of the
fsl-package view's validated single selector. This module-privacy boundary
SHALL be verified with external-crate compile-fail probes from both fsl-eval
and an unrelated consumer for direct `TermHandle` construction and for
attempted construction from a `NodeKey`, `CheckedNode`, decoded graph,
free-standing term or another view. An API-surface inspection SHALL confirm
that fsl-eval's sealed resolver only delegates the fsl-package descriptor and
cannot mint a handle or invoke a second selector. This design SHALL use no
unsafe handoff and SHALL not enable checked-term construction.

The layer-4 view SHALL expose
`read_node<'v>(&'v self, handle: &TermHandle<'v>) ->
Result<filament_checked::NodeRead<'v, TermHandle<'v>>, InternalFault>`.
The canonical result and its operation vocabulary SHALL be exactly
[FR-400](FR-400-separate-checked-terms-from-the-checker.md)'s `NodeRead` and
generic `NodeKind`, including their borrowed literal, type and location.
Every child position of the returned `NodeKind` SHALL contain a handle of
that same view and owning expression body; call metadata SHALL retain the
exact admitted callee identity and closure association. `SelectedProtocolTerm`
SHALL expose `root(&self) -> &TermHandle<'_>` and
`sources(&self) -> &[ProtocolSource]`; `ProtocolSource` SHALL expose
`binder(&self) -> &NodeKey`, `level(&self) -> usize`,
`value_type(&self) -> &ValueType` and `location(&self) -> &Location`.
An unavailable literal or type projection SHALL prevent creation of the view,
never become a late partial `NodeRead` or a successful default value.
This is a read projection of admitted data; it SHALL neither build a
`CheckedBody`, `Node` or another checked proof nor call `construct`. The
in-process and reader projections SHALL be consumed by the existing S6a
`Machine`, using the same operation execution, function and dispatch lookup,
model reads and family-result mapping. The bridge SHALL add no interpreter,
family-dispatch table, checking pass, source recompilation or serialized-term
execution path. The sealed `CheckedPackageEvaluation` seam SHALL evaluate
`AdmittedEvaluationView` as well as `CheckedPackage`; the latter SHALL
delegate slot evaluation through its view to the same `ProtocolClause` hook.

View creation, term projection and slot/supply admission SHALL charge no
evaluation counter. Once evaluation starts, the same caller meter SHALL reach
the existing machine unchanged. Admission failures SHALL retain their code,
cause and node/member/binder locus with no charge; an impossible foreign
handle or broken admitted projection SHALL be an `InternalFault`, never a
successful value or a new admission authority.

The bridge SHALL preserve ADR-011 §6.1's layer edges and ADR-016's execution
arrows: byte admission and typed projection live in layer 4, execution lives
in layer 5, and the shared checked-term vocabulary stays below both. It SHALL
NOT enable `filament-checked/construct` outside FR-400's existing allowlist or
place IR types in `filament-checked`, `filament-eval` or the no_std evaluation closure.

### Typed projection admission and upstream dependencies

Reader view creation SHALL resolve all expression, callable and binder types,
literal payloads, operation members and location associations in the admitted
closure before yielding a view. Resolution SHALL be fallible: IR's general
value-type vocabulary SHALL NOT be presumed to represent every kernel
`ValueType`. The view SHALL use the existing kernel `ValueType` as its only
evaluation type vocabulary, with no FSL-owned type mirror, guessed identity
or fallback to an unchecked or serialized interpretation.

Reader view creation SHALL take its selected identity witness from a required
`EvaluationWitnessSupplier`, supplied to `read_evaluation_emission` with no
optional default. The supplier runs after the I2 read admitted the package and
returns the complete native `SelectedExactIdentities`, or none. The read SHALL
validate the supplied identities against the admitted package with the native
whole-witness validation (`validate_and_rebind`) under the pass's native budget,
and SHALL NOT trust a caller-written package tag. Creation SHALL report a
supplier with none as `MissingIdentityWitness`, identities the package
contradicts (another package's, or rows that conflict with its declarations) as
`ForeignIdentityWitness`, and identities that do not cover or resolve in the
package as `UnknownIdentityWitness`, each at the `Package` locus before any node
is projected; an exhausted native allowance is a limit refusal, never a witness
reason. The source route's supplier is the identity rows its emission carries.

`ViewFailure` SHALL be the layer-4 closed enum
`Unsupported(UnsupportedView)`, `Limit(LimitExceeded)` or `Fault(InternalFault)`.
`UnsupportedView` SHALL carry the catalog pair
`unknown_required_feature`/`unsupported-feature`, the owning package identity,
a typed locus and one typed reason. The locus SHALL be either
`Package` (the package-level locus, with no node key or source location) or
`Node { key: NodeKey, location: Location }`. A call surface that reports a
`CallAdmissionLocus` reports `CallAdmissionLocus::Package` for the `Package` locus
and `CallAdmissionLocus::Node` for the `Node` locus; no witness refusal is reported
at a `Node` or `Binder` locus. `MissingIdentityWitness`,
`UnknownIdentityWitness`, `ForeignIdentityWitness`, `MissingEqualityWitness`,
`UnknownEqualityWitness` and `ForeignEqualityWitness` SHALL use the `Package`
locus because producer-row validity is package-scoped and has no affected
node. `MissingTypeRepresentation`, `MissingLiteralProjection`,
`MissingOperationProjection`, `MissingLocationProjection`,
`MissingBindingProjection` and `MissingChargeSemantics` SHALL use the affected `Node` locus. When more than
one projection is unsupported, view creation SHALL report the first by
ascending package identity, then locus order (`Package` before `Node`), then
ascending node key for `Node` loci, then this reason order:
`MissingTypeRepresentation`, `MissingIdentityWitness`,
`UnknownIdentityWitness`, `ForeignIdentityWitness`, `MissingEqualityWitness`,
`UnknownEqualityWitness`, `ForeignEqualityWitness`,
`MissingLiteralProjection`, `MissingOperationProjection`,
`MissingLocationProjection`, `MissingBindingProjection`,
`MissingChargeSemantics`. The three
equality-witness reasons are those of the equality rows the producer issues for a
`==` or `!=` application (FR-531 "The equality file"): a package read by a consumer
that holds no source raises them for a slot whose walk reaches an equality
application and no other, the walk being the slot walk and the bodies of the
functions it calls (FR-533 "Equality slots"), including each candidate body and
effective precondition in the reached applications' dispatch tables. A missing
sibling table SHALL NOT mask these package refusals or extend the walk to
unrelated declarations. Over one
supply the three reasons are mutually exclusive: `MissingEqualityWitness` when no
equality rows are supplied; `ForeignEqualityWitness` when the supplied rows were
produced for another package (the rows' package name differs from the package's; rows of a different package with the same name are not detected), decided before any row is joined, so foreign rows are
never `UnknownEqualityWitness`; `UnknownEqualityWitness` when the rows are the
package's own and the row of a reached application is absent or Contract IR does not
admit it. The identity-witness reasons are decided the same way and before the
equality-witness reasons. Producer-row
validation SHALL be checked after successful I2 admission and before node
projection; any package-locus identity-witness refusal SHALL yield no partial
view or meter charge and SHALL leave the successful I2 read intact.
This is evaluation-input admission before S6a, category unsupported, exit 21;
it SHALL yield no partial view and SHALL leave the successful I2 read intact.
Foreign selected-model dispatch bodies and effective guards use the admitted
checker-authored term locations from FSpec FR-322. Missing coverage refuses
at strict package admission, before a view exists.
View creation SHALL accept no `Meter`; it SHALL neither create, replace nor
charge the caller's evaluation meter. Once a view exists, `read_node` SHALL
return a complete canonical read or an invariant `InternalFault`, never a
late unsupported projection. Projection storage and traversal SHALL remain
within the retained I2 resource ceilings; exhaustion SHALL yield no view and
return `ViewFailure::Limit` with the existing I2 limit vocabulary, never
`Unsupported`. A failed I2 read itself retains its existing staged result.

The upstream dependencies are tracked as IR-1193 (public typed literal,
binding-name and operation/member reads), IR-969 (checked-term placement),
IR-1194 (semantic-type and exact identity joins), QSL-1377 (selected-model
identity-row production), and STD-611 (lossless
bare/explicit-dereference semantics). FR-400 owns the canonical checked-term
read vocabulary. The projections require protocol slot and binder
identities/levels/types, exact source occurrences and callable/dispatch closure
associations. IR's `expression::ValueType` is separate from the canonical
evaluation target `filament_exact::ValueType`; neither a type-name match nor a
structural `CheckedNodeId` is an admitted identity conversion. IR-1194 must
supply exact `NodeKey`/`EffectiveId` associations for Composite and Reference
and `UnitId` identities for Quantity. Evaluator reach is decided as follows:

- Native `String`, `UUID` and `Timestamp` are runtime values. A slot may
  receive them from a literal, supplied binder, field read or function result,
  including inside an Option, Collection, Record, Tuple or Union payload.
  Equality and inequality use the existing FSL FR-056 and FSpec FR-149
  relations. This adds no ordering, arithmetic, normalization, coercion or
  literal grammar.
- A Dimension is declaration/type metadata, not a runtime value. It is
  reachable only through a Quantity type: the reader SHALL join the exact
  admitted unit identity to `filament_exact::UnitId` and retain the declared or
  compound unit identity required by FSpec FR-142. Dimension equivalence and
  conversion continue to follow FSpec FR-142; a dimension name or matching
  exponent vector is not an identity witness.
- An Alias is transparent type syntax, not a runtime value or a distinct
  evaluator type. Projection SHALL resolve its admitted target and use that
  target's canonical type and identity. It SHALL NOT create an alias wrapper,
  compare alias names, or use a name match to join distinct targets.
- A Union is a runtime composite value. Projection SHALL preserve its exact
  declared union identity, active member identity and positional payload;
  each payload is projected recursively. Case evaluation selects by the
  admitted member identity as FR-322 specifies. A member's spelling, ordinal
  or matching payload shape is not an identity witness.

These decisions select values the protocol evaluator SHALL reach; they do not
broaden the operators or conversions those values support. The reader SHALL
project each listed kind through the canonical evaluation types and exact
identity joins. Missing or inconsistent projections follow the typed
`ViewFailure` behavior above, before a view or meter charge exists; they do not
make a listed kind outside the evaluator surface. Nested Option and Collection
types require the same joins recursively. These tracker references record
dependencies, not new API signatures.

The reader projection SHALL preserve every evaluation- and charge-relevant
operation flag, including `NodeKind::Attribute.derefed`. A bare object-field
read and an explicit `deref` of the same reference SHALL retain FR-107's
distinct charge logs through emission, admission and `NodeRead`, even when
their completed values are equal. If the admitted representation has erased
that distinction, then view creation SHALL return `MissingChargeSemantics`
with no partial view; the required AC-11 comparison remains unmet. The bridge
SHALL NOT infer explicitness from source spans, source text, a guessed flag,
recompilation or an otherwise identical semantic graph. STD-611 and the owning
IR contract determine the lossless encoding; this requirement prescribes no
new wire field, operation or mode.

For AC-11 and TC-1073, the upstream extensions SHALL at least cover Boolean,
bounded Integer, the Receipt/Attempt/Flag/Tick record types with exact member
and declaration identities, Node's object type, and Reference<Node> with its
exact model/object identity, as TC-1070 fixture E defines. A type that FSL emits and evaluates
remains subject to complete AC-11 parity: an unsupported projection of such a
type SHALL count as an unmet dependency, not a passing parity case or a scope
reduction. Unrelated IR types that FSL cannot evaluate MAY return the typed
unsupported admission above. A source-backed call or JSON inspection SHALL
NOT stand in for reader-backed parity. Projection MAY traverse already
admitted typed data, but SHALL NOT repeat admission or give a free-standing
decoded term checked authority.

### Composed roots from the reader

A slot's root MAY be any admitted application of the wire: every operation
FR-400's `NodeKind` defines, among them a connective, `not`, a comparison, any
arithmetic, a conditional, a `let`, a field read, a dereference, a case, a
presence test, a collection query and a record or tuple constructor. The reader
variant of `read_node` SHALL return the canonical FR-400 `NodeRead` for the
selected root and for every node reachable from it through the admitted
`dependencies`, each child position holding a handle of the same view and
owning slot. The existing S6a `Machine` SHALL walk those handles; a root is
never evaluated by a special case of the machine that is keyed on the root's
kind, and the machine holds no second walker for the reader.

Every operation identity that FSpec FR-322 admits for an expression node and
that FR-400 gives a `NodeKind` SHALL project to that kind. No `NodeKind` variant
is outside the reader's surface, and a variant FR-400 later adds is covered by
the exhaustive match of FR-400-AC-11.

A reader `NodeRead` SHALL be derived from the admitted wire alone: the node's
operation identity, mode, laws, member and leaves (FSpec FR-322), its
`equality_decisions` and `dispatch_tables` sidecar rows, its argument terms and
its admitted result type. A reader view SHALL NOT consult the source
package's `CheckedBody`, its node locations, its slot frame or its
`reads_local` answers to build, order or complete a `NodeRead`. The source
package MAY select the slot descriptor and name its binders, as the single
selector does, but never supplies a node's operation, children, type or
location.

The slot is identified by its `ProtocolSlot { node, member, index }`, the control
node, the slot kind and the ordinal of the slot in the member's list in the node's
own order; no source span is part of that identity. The slot descriptor the
selector returns SHALL carry the slot's root node key and the slot's
type-declaration origin name (its site name, FR-383), and the reader SHALL take both
from it. The source span that FR-383's registry writes into the site name of a
`visible` entry is an alias of the slot under which the source route finds its
rows, not a second identity: a package read by a consumer that holds no source
resolves those origins from the package alone, by the
rule of FR-533 "Slot naming on the bytes route", and the two routes select the same
slot for the same triple. FR-383 gives every slot of a package its own site name, so
an application held by two slots has rows of two origins and the reader separates
them by name.

The reader SHALL walk each slot as FR-383's *slot walk* defines it, computed from
the admitted wire alone: positions in the operand order of each node's
`NodeKind` (never the order of the `dependencies` array), a node reached through
two parents walked once per parent, every branch and arm walked whether or not an
input evaluates it, and a `Local` or literal a leaf. A handle SHALL identify a
position of that walk within a view and slot, not only a node, so two handles of
one shared node may read two different `Location` values.

The `Location` of a reader `NodeRead` for an application is the semantic
location of the visited term, read from the `protocol_locations` row FR-383
emits for it. The reader SHALL pair the visit numbered `k` of an application in
the slot's walk with the row at index `k` of the rows of that application whose
origin name is the slot's, taken in ascending (occurrence ordinal,
`term_ordinal`) order and counting only rows of that origin (FR-383 defines the
occurrence ordinal and that `term_ordinal` runs across origins). The `Location`
of a read that is not an application (a literal, a `Local` or other reference, a
`let` or a conditional) is the one its own admitted node carries (FR-383
assumption A1, FSpec FR-322-AC-310 to AC-312). A location SHALL NOT
be taken from the source package, from a source region, or defaulted.

View creation SHALL pair every slot of every protocol node of the package, and
for each application and slot the row count SHALL equal the visit count of the
slot's walk; the reader neither truncates nor pads. If a visit has no row at its
index, or a row of a slot's origin names an application the slot's walk does not
visit or an index beyond the application's visits, view creation SHALL return
`ViewFailure::Unsupported` with `MissingLocationProjection` and no view. The
locus is `Node` with the key of that application and its own admitted node
location. The evidence is the package identity, the origin name, the
application's node key, the visit number or row index, the count of rows and of
visits in that slot, and the producer-defect classification
`invalid_package`/`invalid-value` with the pointer
`/checked_term_data/protocol_locations/<index>/location/origin` of the slot's
origin's first row for that application, or `/checked_term_data/protocol_locations` when
the origin has none. Because view creation is package-wide, this refusal leaves
no view of the package, as every other unsupported projection does. A row set the
FSpec FR-322 reader itself refuses (a missing predecessor ordinal, a duplicate
key, a foreign or non-application node) is refused at I2 admission under
FR-322-AC-291, before view creation is attempted.

The identity-to-`NodeKind` map SHALL be total over the operation identities
FR-322 admits for expression nodes. An identity FR-322 admits with no FR-400
`NodeKind` would be a skew between the two specifications, not a reachable
input: no test vector exercises `MissingOperationProjection`, because no package can reach it, and AC-41 is its only check. It remains the typed `ViewFailure::Unsupported`
reason at that node's locus for such a skew, carrying the package identity, the
node key, the node location and the operation identity, before a view or meter
charge exists. Every operation identity FSL emits for a slot expression SHALL
project, and an unsupported result for one of them is an unmet dependency under
AC-11 and AC-15.

### Source-declared operation calls from the reader

FSL has no slot-expression syntax that applies an operation to arguments. A
slot reaches an operation only through the operation reference of a protocol
node: the anchor named by `by <role> on <Type>::<operation>` of a `compensate`
and by `attempt <name> by <role> on <Type>::<operation>` (TC-1070 fixture E,
`M::Node::step`). The reader view evaluates a slot of such a node only when it
can resolve that anchor. This is the construct this section calls an operation
call. An operation is model-owned when a selected domain package document
declares it (FR-056, FR-094: its anchor's context is the package's `model`
node) and source-declared when the unit's own source declares the type and the
operation with an `object` declaration (FR-569: the `state`/`operation_anchor`
node's context is a `model`/`object_type` node that carries a `declaration` and
the unit's `SourceOwner`, FR-105). Evaluating a slot of a protocol node that reaches a
source-declared operation anchor is supported on the reader route and the bytes
route (FR-533) exactly as on the source route: the slot gives the value and
the charge log the source route gives. It is not a typed refusal.

**Source-operation identity row.** A source-declared operation anchor names no
model operation member, and FR-400's operation vocabulary resolves an anchor
only through one, so the reader view cannot recover a source-declared operation
from the wire alone. FSL therefore SHALL produce, at the model-selection
identity stage with the QSL-1377 rows, one source-operation identity row for
each source-declared `state`/`operation_anchor` node of the emission, distinct
from the selected-declaration, selected-field, source-record and source-union
rows. A row carries four fields: the `structural_node` of the anchor, the
`source_authority` of the declaring source unit, the `source_identity` (the
operation name as the source declares it, qualified by its declaring source
type) and the `anchor_id`, the full anchor id of the node, never a prefix, a
display name or a span. The row's key is (`source_authority`,
`source_identity`); a source-declared operation never shares a key with a
model-owned operation, whose identity the selected-declaration rows carry. The
rows are retained from the emission to the checked package and written to, and
read from, the `source_operations` member of the identity file (FR-531 "The
identity file", FR-517). No row is derived from package bytes, decoded nodes,
display names or source text.

**View creation and order of refusals.** After I2 admits the package, view
creation SHALL admit the source-object rows of the package's source-declared
object types (FR-569 "Source-object identity rows") with the source-operation
rows, in the one `Package`-locus step and with the same three reasons, and
SHALL join each source-operation row to its anchor node by `anchor_id`
and `structural_node`, and SHALL project the anchor to the callable and dispatch
closure the source route reaches. Refusals follow FR-390-AC-67's order, package
locus before node locus. At the `Package` locus, view creation SHALL classify
each supplied row by FR-569's three rules, in order: a row whose
`source_authority` is the authority of no `SourceOwner` of the package is
`ForeignIdentityWitness`, whatever its other fields hold (it wins over
`UnknownIdentityWitness` for the same row, FR-531-AC-5); otherwise a row
naming a node the package does not hold or that is not a
`state`/`operation_anchor`, or whose `source_identity` disagrees with the
anchor's body, is `UnknownIdentityWitness`; and, once every supplied row is
classified, a source-declared anchor that a protocol node of the package
reaches and that no admitted row names is `MissingIdentityWitness`. A rejected
row never counts as naming its anchor, and the reason reported is the first
of AC-67's reason order among those that arise. Each yields no partial view
and no meter
charge. Only when every row is admitted does the `Node`-locus projection run,
where the missing IR witness kind below is reported. The reader variant of
`read_node` then evaluates by the one `Machine`, with the same operation
execution, function and dispatch lookup as the source route.

**Dependency on IR; behavior until it lands.** IR owns the FR-352 witness kind
and the strict-reader read of it; this requirement edits neither. Until IR
supplies a witness kind that accepts a source-declared operation anchor
alongside a model-owned one, and the `ReadIdentityRows` leg that carries the FSL
row to it, view creation for a package holding a source-declared operation
anchor reached by a protocol node reports `ViewFailure::Unsupported` with
`MissingSelectedJoin` at the `Node` locus of that anchor reference. View
creation is package-wide (above), so that package gets no view and none of its
slots evaluates on the reader or bytes route; the source route is unaffected.
A package with no source-declared operation anchor, such as TC-1070's fixture
E, is unaffected. S4 emits every unit that declares a source object type per FR-995 and FR-996, so the rows, view creation and refusals of this section apply to such a package, and the source route evaluates it too. This is not a ruling
that source-declared operations are outside the view. Slots of model-owned
operations (QSL-852, TC-142, TC-1070 to TC-1073) do not depend on this row.

### Charge points and their order

Within one call the evaluator charges, in this order: the nodes of the slot's
expression in evaluation order (left to right, short-circuited operands
skipped), a read of a supplied source being one node; `model.navigate` for each
field read of an object and `model.deref` for each dereference, as FR-107
states, which occur only in a slot that may read model state; and the existing
S6a result-retain charges when the expression reaches their charge points.
Returning a forwarded scalar or a literal constant adds no result-retain
point: its `result_units` usage is zero by S6a when no existing retain point
was reached. Protocol slots add no counter or charge point. Admission charges
nothing. A capture slot charges its initializer's nodes in its own call and no other call charges
them. Across calls on one meter the charges accumulate in call order, each
call's charges depending on its own package, slot and supply only. Tests assert
these relations and the boundaries measured by a call's usage `U` (exact `U`
completes, `U` less one stops naming the counter, calls on one meter add), and
never an absolute count.

### Selection and supply admission

Admission runs before S6a, charges nothing, and stops at the first failing
check with its one record:

1. If `node` names no node of the package, then admission SHALL refuse
   `missing_declaration`/`missing-name` at the node. If it names a node whose
   tag is not `protocol`, then admission SHALL refuse `invalid_model_binding`/
   `malformed-declaration` at the node.
2. If the node's operator has no `member` in the slot table, or the member is
   optional and absent in the node (a `terminal` obligation of mode `any` holds
   no `condition`), or the member is a list member and `index` is absent or out
   of range, or the member is not one and `index` is present, then admission
   SHALL refuse `missing_declaration`/`missing-name`, naming the member and, for
   an index defect, the index.
3. The slot's **sources** are the binders its expression reads: the
   `value`/`parameter` nodes of its dependency closure (FSpec FR-464's closure
   through `dependencies`, stopping at a binder node and at a function node). A
   protocol, registration or activation capture the expression reads is such a
   binder, so its captured value is a source. A capture slot's own binder is not
   a source of that slot. The closure is static, so a read that a short-circuit
   would skip still makes its binder a source. A binder the expression
   introduces itself is not a source: the binder of a `let` (the binder is
   in scope in its body, not in the bound value), of a collection query
   (`map`, `filter`, `forall`, `exists`, `count`, `sum`; the binder is in scope
   in its body, not in its source collection) and of a `case` arm (in scope in
   the arm's body). The wire identifies it by structure: an application of one of
   those operations holds a `binding` of the introduced name (for a `case` arm,
   an aggregate of the arm's binder references), and a `value`/`parameter`
   node reached through that scope is the introduced binder when its name is the
   bound name (for a `case` arm, when it is one of the arm's binder
   references). Sibling scopes of one name share the one binder node, as the
   two `sum` queries of a `Partial` recovery predicate do. A node reached
   outside every such scope is a source. The checker refuses a binder whose name is already readable
   (`AmbiguousName`), so a source and an introduced binder of one slot never share
   a name, and a scope never nests another of the same name. A binder level is the count of binders readable where its construct is
   entered (FR-383), relative to the slot, so no level orders or identifies an
   introduced binder. A binder the body never reads is introduced and is no
   source. The contract reader admits a `case` arm binder in its arm body;
   that binder is not a source of the protocol slot. Its scope does not extend
   to the scrutinee or another arm.
   A key supplied for an introduced binder is a key that is no
   source of the slot and is refused under rule 4.
4. If one binder key is supplied twice, then admission SHALL refuse
   `invalid_runtime_input`/`duplicate-member` naming the binder. If a supplied
   key is not a source of the slot, which includes a binder the expression does
   not read, a binder of another template or of another protocol, and a key that
   names no binder, then admission SHALL refuse `invalid_runtime_input`/
   `unknown-member` naming the first such key in ascending (level, node key)
   order. If a source is not supplied, then admission SHALL refuse
   `invalid_runtime_input`/`missing-member` naming the first missing source in
   ascending (level, node key) order. The three checks run in that order.
5. For each supplied binder with a value, in ascending (level, node key) order,
   admission SHALL check the value against the binder's `semantic_type` in this
   order: a value whose shape does not fit refuses `invalid_runtime_input`/
   `wrong-value-kind`; a record or reference of a type that is in the model but
   does not conform refuses `invalid_runtime_input`/`wrong-value-kind`, and a
   reference to a population of another model or universe refuses
   `foreign_reference`/`foreign-universe`, as FR-100 states for a call's
   argument; a payload that is not in the type's domain refuses
   `invalid_runtime_input`/`invalid-value`. Each refusal names the binder. A
   captured value is checked against its capture's declared type.
   Admission SHALL then match the supplied value's reference occurrences to
   that binder's `ProtocolReferenceOccurrence` entries in FR-106 value-walk
   order. Every occurrence SHALL have exactly one entry at its exact nested
   path. An omitted path SHALL refuse `invalid_runtime_input`/`missing-member`;
   a repeated path SHALL refuse `invalid_runtime_input`/`duplicate-member`;
   an entry whose path is extra or does not end at a reference SHALL refuse
   `invalid_runtime_input`/`unknown-member`; and an entry whose declaration
   does not name a population in the exact selected model, whose effective
   member type does not conform to the reference target, or whose normalized
   universe/effective target type disagrees with the declaration SHALL refuse
   with the existing `invalid_model_binding`/`wrong-model-selection` or
   `invalid_runtime_input`/`wrong-value-kind` respectively. A genuinely
   foreign reference model retains `foreign_reference`/`foreign-universe`.
   The declaration identity is checked even for an empty population, an
   unlisted population, or a key absent from the snapshot; object presence
   SHALL NOT supply or repair provenance. A source that is `Unavailable` has
   no reference occurrences and SHALL have no occurrence entries. These
   checks introduce no catalog code or cause.
6. If a supplied value contains a reference and `observation` is none, then admission
   SHALL return `Incomplete` with `unavailable_observation`/
   `missing-required-artifact`, naming the first such binder in the source
   order above. When observation admission is required, the call SHALL inspect
   the supplied typed result after checks 1 through 5: `Refused` and
   `Incomplete` retain their respective failure kinds and the entire original
   FSV admission record; `Fault` returns the original `InternalFault` through
   `CallFailure::Fault`; no non-admitted arm yields an authority. For
   `Admitted`, admission SHALL verify the authority's association with this
   evaluated view and the protocol's selected model using FR-106's retained
   provenance, never infer it from the objects that happen to be present.
   A wrong model retains `invalid_model_binding`/`wrong-model-selection`.
   Admission SHALL use each occurrence's exact checked population declaration
   as the initial population provenance for that supplied reference. It SHALL
   combine those supplied-value facts with the authority's parsed object
   fields, relationship extents, population manifest and normalized model
   associations, and reuse FR-106 checks 7 and 8 for exactly those initial
   populations and their recursive required closure. It SHALL NOT derive an
   initial population from a normalized universe/effective-type pair or a
   matching object key. A
   required incomplete population returns `Incomplete` with
   `incomplete_population`/`incomplete-scope` naming its population node and
   retaining the full FR-106 record, even if the referenced object is present.
   An unrelated incomplete population has no effect. Only after completeness
   succeeds SHALL FR-106 check 8 decide absent targets in complete populations
   as `dangling_reference`/`absent-target-in-complete-population`. These checks
   operate on the authority's retained admitted facts, read no bytes, perform
   no expression evaluation and leave the caller's meter unchanged.

A source supplied as `Unavailable` is admitted by checks 4 and 5 without a
value; check 6 does not apply to it.

### Evaluation

- The evaluator SHALL evaluate the slot's expression term over the supplied
  values, with the charges FR-107 and FR-100 state for the same expression
  nodes under the ten accounting counters of FR-255, and SHALL add no counter
  and no charge point. A completed value is retained and charged only at the
  existing S6a retain points of its expression. A forwarded scalar or literal
  constant that reaches none has zero `result_units` by S6a; returning it from
  a protocol slot does not add a retain charge.
- A capture slot SHALL evaluate its own initializer from its stage's supply and
  return the value as the capture's frozen value. The evaluator SHALL NOT
  retain it, and no other slot recomputes a capture: a slot that reads a capture
  reads the value the caller supplied for it. So two calls of a later slot that
  differ only in the object the registered record now names give the same
  result.
- A capture initializer is total in FR-104's sense: it carries no undischarged
  range, nonzero or presence obligation (FR-381). A dispatched call whose
  selected precondition is false is not such an obligation (FR-301), so an
  initializer that makes one evaluates to `FamilyResult::Undefined` with reason
  `precondition-false`, and the slot's result is that undefined result.
- Evaluation order is the term's: left to right, with `and`, `or` and `implies`
  skipping the right operand when the left decides (FR-107).
- If evaluation reads a binder supplied as `Unavailable`, then the evaluator
  SHALL stop and return `Unavailable` with that binder and the location of the
  read (`None` for a reader-backed view whose admitted wire carries no leaf
  location for the read, FSpec FR-322-AC-310), keeping the charges already made. An `Unavailable` binder that
  evaluation does not read has no effect on the result.
- If the meter denies a charge, then the evaluator SHALL return
  `Outcome::Incomplete` naming the counter, `resource_exhausted`/
  `insufficient-next-charge`, with no value and no partial value, and the meter
  keeps what the evaluation consumed before the denial.
- A family result is mapped as FR-090 and FR-100 map it.
- A package holds no capture that reads itself, a capture written later or
  another template's capture: S3 refuses each (FR-381) and the contract reader
  refuses a package whose nodes hold one (FSpec FR-464), so the evaluator is
  never given one.

### Shared accounting and determinism

- For `filament.value.accounting/v1`, the evaluator SHALL retain no state
  between calls except the caller's meter.
  Calls that pass the same `&mut Meter` accumulate their charges in it; calls
  that pass fresh meters are accounted separately. The charge a call makes
  depends on the package, the slot and the supply alone, never on an earlier
  call, so the total of several calls is the sum of their charges whatever
  order they run in.
- On v1, the same package, slot, supply and meter budget SHALL give the same
  `ProtocolSlotEvaluation` and the same charge log.
- The evaluator SHALL read no path, environment variable, clock or search
  location.

### Successor accounting across slots

When a consumer selects `filament.value.accounting/v2` for a protocol
scope, the checked entry SHALL accept a borrow of the caller's v2 account.
All reached slots of that scope reborrow that same account in the protocol's
canonical order. Slot projection, supplied-value admission and frame
preparation keep their owning limits. Nested function calls and checked
traversals pay only for events under the selected policy. The v2 checked
session owner SHALL retain any suspended slot continuation. The native or
admitted-reader resume entry SHALL use that saved continuation and the
same account, with the paid prefix and ordinal intact. A new slot entry
cannot resume a suspended slot. Given the same admitted state, input,
account and cancellation observation, both entries are deterministic.

A work denial in a slot reports its first denied descriptor, configured
bound, paid prefix and attempted increment under the selected policy. It
returns no slot value. Native checked and admitted-reader projections use
the same checked occurrence when recorded by both. If the admitted reader
has no source occurrence at a boundary, use its admitted route position.
A fresh retry begins with a new explicitly selected account. These rules
extend the protocol boundary for v2. The earlier `Meter` contract and exact
charge-point sequence continue to govern v1.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-390-AC-1 | Over the refund protocol of TC-1070, each slot of the table evaluates to the value TC-1070 gives: the activation guard, the three capture stages, the trigger guard, the retry relation and the recovery predicate of two templates (each with the trigger ready, expecting false), the constraints of an `effect`, a `commit` and the `finish`, and the `related` ends, `visible` entry and case guards of a `choice`. | Test (TC-1070) |
| FR-390-AC-2 | A capture is a frozen value: a capture slot returns the value its initializer gives from its stage's supply, and a later slot reads only the value the caller supplies for it. A retry relation or recovery predicate called with the total registered as 5 sees 5 when the record the registration read now holds 9, and with 9 supplied sees 9. | Test (TC-1070) |
| FR-390-AC-3 | An empty supply refuses `invalid_runtime_input`/`missing-member` naming the lowest source of the slot; a supplied binder the expression does not read, including the forward binder at a retry, refuses `unknown-member`. | Test (TC-1070, TC-1071) |
| FR-390-AC-4 | A node that does not exist, a node of another tag, a member the operator lacks, an index out of range, a missing index and a surplus index each refuse before any charge with the code, cause and locus TC-1071 lists. | Test (TC-1071) |
| FR-390-AC-5 | A duplicate, an unknown and a missing source refuse in that order, each naming the binder; a binder of another template is unknown, and the order among several is ascending level. | Test (TC-1071) |
| FR-390-AC-6 | A value of the wrong shape, a record of another type, a value outside its type's domain, a reference to another model's population and a dangling reference each refuse with the code and cause TC-1071 lists; no observation with a reference, and an incomplete population, return `Incomplete`; an observation FR-106 refuses is refused with its record. | Test (TC-1071) |
| FR-390-AC-7 | A source supplied `Unavailable` and read returns `Unavailable` naming the binder and the read, with the charges already made; the same source in a call whose short-circuit never reads it completes. | Test (TC-1072) |
| FR-390-AC-8 | A capture initializer whose dispatched call has a false precondition gives the capture slot an `Undefined` result with reason `precondition-false`, category undefined, exit 10; the same slot with the precondition true completes. | Test (TC-1072) |
| FR-390-AC-9 | With usage `U` from a completed call, a meter with every charged counter at exactly its measured usage completes; with each charged counter in turn one below its usage and the others at theirs, the call returns `Incomplete` naming that counter with no value; a zero `work_units` returns `Incomplete`; a fresh meter completes the same call with the same value. Forwarded scalars and literal constants with no existing retain point have zero `result_units` by S6a; tests assert those zero usages independently of the charged-counter boundary loop. | Test (TC-1073) |
| FR-390-AC-10 | One meter passed to a compensation's registration capture, activation capture, trigger guard, retry relation and recovery predicate in turn accumulates exactly the sum of the calls' charges; a `work_units` budget of that sum completes all of them and one below it returns `Incomplete` `work_units` at the last call; the calls in another order give the same total. | Test (TC-1073) |
| FR-390-AC-11 | Running one call twice gives equal results and charge logs; a call over the package the contract reader returns for FR-383's emitted nodes gives the same result and charge log as over the checked package that was emitted; a refused call leaves the meter as it was. | Test (TC-1073) |
| FR-390-AC-12 | A package whose capture initializer reads itself, a later capture or another template's capture is refused at S3 (FR-381) and no package is built; a package mutated in its bytes so an activation capture's initializer reads its own binder, or another template's capture binder, is refused by the contract reader with `missing_declaration`/`missing-name` (`read` `forward` and `foreign`), and no evaluation call is possible. | Test (TC-1074) |
| FR-390-AC-13 | With the S6a probe variant of FR-107-AC-6 added, the build fails with E0004 at exactly the checked-in S6a seam list: the arm serving state clauses and protocol slots is the one `ProtocolClause` arm. | Test (TC-1074) |
| FR-390-AC-14 | A consumer can obtain a view from an in-process package and from a successful I2 reader result. The fsl-package view's validated single slot selector returns an opaque `TermHandle` tied to that exact view. External-crate compile-fail probes from fsl-eval and an unrelated consumer prove they cannot construct a `TermHandle` directly or from a `NodeKey`, `CheckedNode`, decoded graph, free-standing term, `ImportView`, raw bytes, integer or another view. API-surface inspection confirms the handle constructor is private to fsl-package and fsl-eval's sealed resolver delegates only the plain-data slot descriptor, with no duplicate selector or handle construction path. A refused, limited, cancelled or faulted read exposes no evaluation view. | Test |
| FR-390-AC-15 | For every TC-1070 slot, AC-11 compares the in-process view with a view obtained by emitting and actually admitting that package's bytes: the complete result (including value, unavailable binder, catalog code/cause, location and losses) and every ordered charge-log entry are equal. Repeat for unavailable and short-circuited supplies, each AC-9 counter boundary, and AC-10's shared-meter sequence; each selection/supply refusal has the same locus and leaves its meter unchanged. No fixture recompiles source to produce the reader-side evaluation. | Test |
| FR-390-AC-16 | Inspection finds one fsl-package slot selector behind `AdmittedEvaluationView` and one existing machine/ProtocolClause execution path for both input variants, using FR-400's single generic `NodeKind` read vocabulary and no checked-term reconstruction, new `construct` caller, duplicate fsl-eval selector or second family dispatch. The fsl-package descriptor is its own public plain-data input type and grants no mint authority; fsl-eval's sealed resolver delegates that descriptor and never constructs a `TermHandle`. fsl-package imports no layer-5 selection type. With `std` off the in-process view compiles without IR; the reader-result entry is absent, and the existing no_std closure acquires no dependency on IR or `std`. | Inspection |
| FR-390-AC-17 | An admitted IR type without a kernel representation yields `ViewFailure::Unsupported` before any view exists, with `unknown_required_feature`/`unsupported-feature`, the affected package and `Node` locus containing its `NodeKey` and `Location`, and `MissingTypeRepresentation`; missing, unknown or foreign QSL-1377 producer rows yield `MissingIdentityWitness`, `UnknownIdentityWitness` or `ForeignIdentityWitness`, respectively, at the deterministic `Package` locus after successful I2 admission and before node projection. Each identity-witness refusal yields no partial view or meter charge and leaves successful I2 admission intact. A missing literal, operation or binding projection yields its corresponding typed reason at the affected `Node` locus. A projection-resource limit yields `Limit`, no partial view. A handle from another owner returns an invariant fault rather than a node. | Test |
| FR-390-AC-18 | Reader views resolve Boolean, bounded Integer, record/composite and Reference<Node> identities of TC-1070 fixture E to the exact kernel values/types of the in-process view, including recursively nested Option/Collection values used by a slot. AC-11/15 fail if a required FSL-emitted type is reported unsupported; unsupported cases cannot replace any required result/log comparison. | Test |
| FR-390-AC-19 | A bare `view.total` read and an explicit `deref(view).total` read over the same observation retain their respective in-process charge logs through emitted-package admission and `NodeRead`, including FR-107's explicit-dereference charge distinction. If the representation erases that distinction, view creation returns `MissingChargeSemantics` before a view or meter charge exists, and AC-11 remains unmet; equal completed values or an unsupported result cannot pass the required parity comparison. | Test |
| FR-390-AC-20 | TC-1071 row 20 uses a successful immutable observation authority in the typed result; although `n5` exists, `nodes` incomplete returns `CallFailure::Admission` with category incomplete, the population locus and the unchanged FSV FR-106 record. An unrelated incomplete population does not alter the successful call. The meter is unchanged on either admission failure. | Test |
| FR-390-AC-21 | TC-1071 row 21 supplies the `Refused` result of FR-106 current-snapshot admission for another model and returns the original `invalid_model_binding`/`wrong-model-selection` record without a foreign-reference replacement. `Incomplete` preserves its kind/record and `Fault` preserves its `InternalFault`; none supplies successful authority or charges the meter. | Test |
| FR-390-AC-22 | A malformed slot, duplicate source, unknown source, missing source and wrong-shaped value combined with a refused observation result return the corresponding check-1-through-5 failure before the observation result is inspected. With those defects absent, a reference-valued source and no observation returns the existing unavailable-observation record; a present failed result returns its original arm. All failures leave the caller's existing meter unchanged, and TC-1071 row 22 charges only its successful evaluation. | Test |
| FR-390-AC-23 | TC-1070's E-P procedure carries one exact population declaration for every root and nested reference occurrence in a supplied source, including record, present-option and sequence paths. Its `Receipt.peer: Reference<Other>` is present in the supplied forward `Receipt` despite the selected initializer reading only `forward.total`; `Other` is not a direct protocol context, while `otherNodes` and `otherSpare` both declare `Other`. A missing, duplicate, extra or non-reference path refuses with the existing cause and typed path before observation inspection; a declaration from another model refuses `invalid_model_binding`/`wrong-model-selection`; wrong normalized identity/type refuses with its existing cause. A ghost key explicitly attributed to an empty `otherSpare` marked incomplete, or to an unlisted `otherSpare`, returns `incomplete_population`/`incomplete-scope` at that declaration node even if a matching object is present in `otherNodes`; the same ghost against a complete empty `otherSpare` returns `dangling_reference`/`absent-target-in-complete-population` for `otherSpare`. An unrelated incomplete population leaves the call admissible. Completing the seeded population then exposes any dangling reference in the recursive reference-field or relationship-end closure in FR-106 walk order. Every refusal/incomplete result retains the original shared FR-106 `AdmissionRecord`, and the meter is unchanged. | Test (TC-1070) |
| FR-390-AC-24 | In an admitted reader-backed protocol slot, String equality compares exact scalar sequences; UUID and Timestamp equality compare their canonical payloads; these values do not coerce across kinds. `<`, `<=`, `>` and `>=` on these three native kinds remain refused at type checking under FR-056. Nested native values use these same relations and preserve the pre-emission result and ordered charge log after package admission. | Test |
| FR-390-AC-25 | A Quantity reader projection preserves its exact declared or compound `UnitId`; two declared units of one dimension remain distinct Quantity types, and only an explicit FR-142 conversion yields the selected target unit type. A dimension name or matching exponent vector alone never selects a unit identity, and a Dimension is not admitted as a standalone runtime value. | Test |
| FR-390-AC-26 | An alias to String, UUID, Timestamp, Quantity or Union resolves to the target's effective type and behavior without a runtime wrapper or alias-name identity. | Test |
| FR-390-AC-27 | A Union reader projection preserves the exact declared union identity, active member identity and positional payload recursively. A case evaluates only the arm selected by exact member identity and binds that member's payload in order; spelling, ordinal and matching payload shape never select an arm. The emitted-and-admitted package yields the same value, outcome and ordered charge log as the source checked package. | Test |
| FR-390-AC-28 | Over the emitted-and-admitted package of TC-1070 fixtures E and L, every composed-root slot evaluates through the reader view and gives the value, the outcome category and the ordered charge log of the same call over the checked package: the trigger guard (rows 4, 5), the retry relation (rows 8 to 11, 15, 16), the recovery predicate (rows 12 to 14, 17 to 19), the `effect` constraint (row 20), the `commit` and `finish` constraints (rows 21, 22), both `related` ends (rows 29, 30), the `visible` entry (row 31) and the case guards (rows 32, 33). | Test (TC-1070, TC-1073) |
| FR-390-AC-29 | In the reader view of fixture E, `read_node` returns a complete `NodeRead` for every position of the walk of each slot of AC-28, and for the retry relation of `Refund` it returns two handles for the one `earlier.tally` application. | Test (TC-1070) |
| FR-390-AC-30 | A reader view whose source package holds, for a slot, the real `CheckedBody` of a different slot of the same package (taken through the checked package's existing API, with no new `construct` caller) returns for that slot the same `NodeRead` values, value and charge log as the unaltered view. | Test (TC-1070) |
| FR-390-AC-31 | The `Location` of each of the two `earlier.tally` handles of the retry relation of `Refund` equals the `Location` of the term at that position in the in-process checked clause (the first, in `earlier.tally < 3`; the second, in `earlier.tally + 1`), and the two differ. | Test (TC-1070) |
| FR-390-AC-32 | Evaluating the retry relation of `Refund` with `earlier` unavailable halts at the first `earlier.tally` visit, and the reader result carries the `Location` of the term in `earlier.tally < 3`, equal to the in-process result. | Test (TC-1070) |
| FR-390-AC-33 | With the `Location` values of the two retry-origin `earlier.tally` rows swapped (ordinals and keys unchanged, so I2 admits the package), the two handles of the retry relation read the swapped locations. | Test (TC-1070) |
| FR-390-AC-34 | In the package of AC-33, the halt of AC-32 reports the location of the term in `earlier.tally + 1`. | Test (TC-1070) |
| FR-390-AC-35 | With the retry-origin `earlier.tally` row keyed to occurrence 1 removed (the occurrence-0 row remains, so I2 admits it), view creation returns `ViewFailure::Unsupported` with `MissingLocationProjection` at the `Node` locus of the `earlier.tally` application, carrying the retry origin of `Refund`, visit number 1, two visits, one row and the pointer to the remaining row's `location/origin`. | Test (TC-1070) |
| FR-390-AC-36 | In the package of AC-35 no slot of the package has a view, and no meter was charged. | Test (TC-1070) |
| FR-390-AC-37 | With one retry-origin row for `earlier.tally` inserted directly after the occurrence-1 `earlier.tally` row, keyed to occurrence 1 at `term_ordinal` 1, the next consecutive ordinal of that group (I2 admits it), view creation returns `MissingLocationProjection` at the `Node` locus of the `earlier.tally` application, carrying row index 2, two visits and the pointer to the `Refund` origin's first `earlier.tally` row's `location/origin`, before any view or meter charge. | Test (TC-1070) |
| FR-390-AC-38 | With one retry-origin row added for the application `order >= 0` of fixture E's `Applied` constraint, at `term_ordinal` 1, the next consecutive ordinal after that group's one ordinal-zero row (I2 admits it), view creation returns `MissingLocationProjection` at the `Node` locus of that application, carrying the retry origin of `Refund`, row index 0, zero visits and the pointer `/checked_term_data/protocol_locations/<index of the added row>/location/origin`, before any view or meter charge. | Test (TC-1070) |
| FR-390-AC-39 | With the `term_ordinal` of the retry-origin `earlier.tally` row keyed to occurrence 1 changed from 0 to 1 (a group with no ordinal-zero row), the FSpec FR-322 reader refuses at I2 admission with `invalid_package`/`invalid-value` at `/checked_term_data/protocol_locations` (FR-322-AC-291), and no view creation is attempted. | Test (TC-1070) |
| FR-390-AC-40 | With a retry-origin `earlier.tally` row duplicated (same key, next to the original), the FSpec FR-322 reader refuses at I2 admission with `invalid_package`/`conflicting-definition` at `/checked_term_data/protocol_locations/<index of the duplicate>` (FSpec vector PL-R1-duplicate-term, FR-322-AC-291), and no view creation is attempted. | Test (TC-1070) |
| FR-390-AC-41 | The reader covers each admitted expression operation in the writer catalog and every reader identity belongs to that catalog, subject to TC-3311's stated exclusions. The test `missing_dispatch_table_refuses_by_name_instead_of_using_the_declared_body` reaches `MissingOperationProjection` at view creation for a known operation without its table. TC-3311 checks that the selected guard and body retain their checked locations. | Test (TC-3311) |
| FR-390-AC-42 | Over fixture E-C of TC-1070, slots rooted at a `let`, a conditional and a case evaluate through the reader view to the value and ordered charge log of the checked package, and each position's `Location` equals that of the checked package's term. | Test (TC-1070) |
| FR-390-AC-43 | Over fixture E-C, slots rooted at a dereference and at integer arithmetic (add, negate and divide) and an explicit widening coercion evaluate to the value and ordered charge log of the checked package, with equal `Location` values. | Test (TC-1070) |
| FR-390-AC-44 | Over fixture E-C, slots rooted at a presence test with its value read, a collection size and containment test, and a record or tuple constructor with a field read evaluate to the value and ordered charge log of the checked package, with equal `Location` values. | Test (TC-1070) |
| FR-390-AC-45 | In `Composed.let` a `let` binder reference is not a visit of the bound application: `m.count` has one visit and one row. | Test (TC-1070) |
| FR-390-AC-46 | In `Composed.if` the arm the input does not select still holds its visits and rows, and its handles read the checked package's `Location` values. | Test (TC-1070) |
| FR-390-AC-47 | In `Composed.case` the arms the input does not select still hold their visits and rows, and their handles read the checked package's `Location` values. | Test (TC-1070) |
| FR-390-AC-48 | In `Composed.if`, `m.count` under two parents has two visits, two rows of its origin and two handles with their own `Location` values. | Test (TC-1070) |
| FR-390-AC-49 | Relabelling the node ids of fixture E-C's package (row keys, identities and ascending `dependencies` recomputed) so that the ascending-id order of a slot's reachable nodes differs from their walk order changes no handle's `Location`. | Test (TC-1070) |
| FR-390-AC-50 | Inspection finds that the reader variant of `read_node` and the pairing take the slot root and origin only from the slot descriptor, and build no `NodeRead` from a `CheckedBody`. | Inspection |
| FR-390-AC-51 | Inspection finds the reader's `NodeKind` match exhaustive with no wildcard arm. | Inspection |
| FR-390-AC-52 | In fixture E the handle of `target >= 0` in `Refund`'s retry relation reads the retry-origin row (occurrence 1, `term_ordinal` 0), whose `Location` equals the checked package's `Location` of that term. | Test (TC-1070) |
| FR-390-AC-53 | In fixture E the handle of `target >= 0` in `Refund`'s trigger guard reads the trigger-guard-origin row (occurrence 0, `term_ordinal` 0), whose `Location` equals the checked package's `Location` of that term. | Test (TC-1070) |
| FR-390-AC-54 | In the package of AC-52 with the `Location` values of those two rows swapped (I2 admits it), the two handles read each other's locations. | Test (TC-1070) |
| FR-390-AC-55 | In fixture E-C the handle of `order >= 0` in `Picked`'s constraint reads the `Picked`-origin row (occurrence 1, `term_ordinal` 0). | Test (TC-1070) |
| FR-390-AC-56 | In fixture E-C the handle of `order >= 0` in `Tried`'s constraint reads the `Tried`-origin row (occurrence 0, `term_ordinal` 0). | Test (TC-1070) |
| FR-390-AC-57 | In fixture E-C with the `Tried`-origin row of `order >= 0` removed (the occurrence-1 `Picked` row remains alone in its group, so I2 admits it), view creation returns `MissingLocationProjection` at the `Node` locus of that application, carrying the `Tried` constraint's origin name, visit number 0, one visit, zero rows and the pointer `/checked_term_data/protocol_locations`. | Test (TC-1070) |
| FR-390-AC-58 | In the package of AC-57 the `Picked` constraint's visit of `order >= 0` is not reported unpaired. | Test (TC-1070) |
| FR-390-AC-59 | In fixture E-C, the handle of each `Local` read (`x`, `b`, `c`) reads the `Location` of its own admitted node, equal to the checked package's `Location` of that term, and no `protocol_locations` row names it (FR-383 assumption A1). | Test (TC-1070) |
| FR-390-AC-60 | In fixture E-C, the handle of each literal reads the `Location` of its own admitted node, equal to the checked package's `Location` of that term, and no `protocol_locations` row names it (FR-383 assumption A1). | Test (TC-1070) |
| FR-390-AC-61 | In fixture E-C, the handle of the `let` node of `Composed.let` reads the `Location` of its own admitted node, equal to the checked package's, and no row names it. | Test (TC-1070) |
| FR-390-AC-62 | In fixture E-C, the handle of the conditional node of `Composed.if` reads the `Location` of its own admitted node, equal to the checked package's, and no row names it. | Test (TC-1070) |
| FR-390-AC-63 | In fixture E-C, the handle of the case node of `Composed.case` reads the `Location` of its own admitted node, equal to the checked package's, and no row names it. | Test (TC-1070) |
| FR-390-AC-64 | The `Unavailable` result's read location is `Some(location)` for a view backed by the in-process checked package, and for a reader-backed view `Some(location)` when the read's leaf node carries a location of its own (FSpec FR-322-AC-310) and `None` when the admitted wire carries none for it; FSL supplies no location the wire did not. Over TC-1072 row 1 read through each backing, the first two give the read of `activated` located and the third gives `Unavailable` naming the binder and the cause with `None`. | Test (TC-1072) |
| FR-390-AC-65 | For every slot of TC-1070 fixtures E, E-C and L the source route's selected descriptor and the bytes route's agree on the triple (node, member, index), the root node key and the origin; the bytes route's descriptor carries no span, and in fixture L `Decide.visible[0]` and `Decide.cases.guard[1]`, which share the root `got.ready`, select distinct origins. | Test (TC-1070) |
| FR-390-AC-66 | The bytes route reports `MissingIdentityWitness`, `ForeignIdentityWitness`, `UnknownIdentityWitness` and the three equality-witness reasons as `CallAdmissionLocus::Package`, and the in-process reader view reports the same three identity-witness reasons as the `Package` locus of `UnsupportedView`; neither reports a `Node` or `Binder` locus for them. | Test (TC-1070) |
| FR-390-AC-67 | View creation reports the first unsupported projection by package identity, then locus (`Package` before `Node`), then node key, then reason. A package with a `MissingTypeRepresentation` at a `Node` locus and a `ForeignIdentityWitness` reports `ForeignIdentityWitness`; with `MissingLiteralProjection` at a `Node` locus and `MissingEqualityWitness` reports `MissingEqualityWitness`; with `ForeignIdentityWitness` and `MissingEqualityWitness` (both `Package`) reports `ForeignIdentityWitness`, the reason order breaking the tie; with `MissingIdentityWitness` and `MissingEqualityWitness` reports `MissingIdentityWitness`. The three equality-witness reasons never co-occur over one supply: over a slot that reaches an equality application, a supply with no equality rows reports `MissingEqualityWitness` alone; rows of another package report `ForeignEqualityWitness` alone, also when those rows hold no row of the application; and the package's own rows with the row of the reached application removed report `UnknownEqualityWitness` alone. The equality-witness reasons are at the `Package` locus and charge nothing. | Test (TC-1070) |
| FR-390-AC-68 | Over recipe **R**'s `Full` recovery predicate (`sum(receipt in recovered.receipts: receipt) = target and not activated`), the slot lists the sources `target`, `activated` and `recovered` and not `receipt`, on the bare route; the same holds with the `sum` replaced by a `let` binder bound to it, with two nested collection queries of distinct names, with each of `forall`, `exists`, `filter` and `map`, and with a binder the body never reads (alone and nested), none of those binders being a source. The genuine `case Shape::Circle(sum<M::Total>(receipt in recoveredFull.receipts: receipt)) { Empty: targetFull; Circle(r): r; }` form in `Full`'s recovery predicate is admitted by the strict reader, its arm binder `r` is not a source on either route, and source and bare routes return equal Boolean outcomes and ordered charge logs for matching, mismatching, empty and activated supplies. A supply that adds a key for the introduced binder refuses `invalid_runtime_input`/`unknown-member` before any charge, and the predicate evaluates to the value its text states over a supply of the three sources. A query binder named as a readable source is refused by the checker as `AmbiguousName`. | Test (TC-1071, TC-1333) |
| FR-390-AC-69 | Over the emitted-and-admitted package of TC-1070 fixture E, a supplier that returns no identities gives `MissingIdentityWitness`; a supplier that returns the identities of a different admitted package, whether a second read of the same bytes or another fixture's package, gives `ForeignIdentityWitness`; a supplier that returns the package's own identities with a field row removed gives `UnknownIdentityWitness`; each at the `Package` locus of `UnsupportedView`. | Test (TC-1070) |
| FR-390-AC-70 | Source-operation identity rows. S4 over fixture E carries no source-operation row. Over E-S (TC-1070's fixture E with `Node` and `step` declared by the unit's own `object Node`, FR-569) the emission carries one source-operation row for the `step` anchor (`source_authority` the unit's, `source_identity` `Node::step`, `anchor_id` the full id of the `state`/`operation_anchor` node, `structural_node` that node), and over S one for the `bump` anchor (`Order::bump`); neither is among the selected-declaration rows; each is written to `identities.json` `source_operations` and read back equal (FR-531-AC-8) | Test (TC-1407, TC-1408) |
| FR-390-AC-71 | Reader evaluation of a slot of a protocol node that reaches a source-declared operation anchor. Passes now: the slots `Refund.retry` and `Refund.recover` of E-S, evaluated with the supplies of TC-1407 vectors S1 to S3, evaluate on the source route, and the slots of fixture E give on all three routes the results they gave before. Waits on QC-30 and on IR's FR-352 witness kind (the dependency above): the same E-S slots give on the in-process reader route and on the bytes route the value and the charge log the source route gives | Test (TC-1407) |
| FR-390-AC-72 | Witness refusals for source-operation rows, each at the `Package` locus of `UnsupportedView` with no partial view and no meter charge. Waits on QC-30, over E-S and over TC-1408 fixture S (with `Order::bump` in place of `Node::step`): a supplier that omits the `step` row gives `MissingIdentityWitness` (E-S only: S's anchor is reached by no protocol); a row whose `source_identity` is `Node::halt`, or whose `structural_node` is a `state_clause` node, gives `UnknownIdentityWitness` and no other reason; the package's complete rows plus the row of a second emission under another source authority give `ForeignIdentityWitness` and no other reason, also when that foreign row also names the `halt` operation. A refusal of this AC precedes any `MissingSelectedJoin` of AC-73. | Test (TC-1407, TC-1408) |
| FR-390-AC-73 | The source route evaluates every slot of E-S, and view creation over fixture E is unaffected and its slots evaluate. With every row admitted and no IR witness kind in the lock, view creation over E-S returns `ViewFailure::Unsupported` with `MissingSelectedJoin` at the `Node` locus of the `step` anchor reference of `Refund` and creates no view, so no slot of E-S evaluates on the reader or bytes route | Test (TC-1407) |
| FR-390-AC-74 | Over a `repeat` with an invariant and a variant, the checked `repeat` records both and carries no proof result for either, and the checked package exposes no slot for `proof.invariant` or `proof.variant`. | Test (TC-663) |
| FR-390-AC-75 | Over the emitted-and-admitted TC-1070 fixture E with its `Refunds` activation guard replaced by each guard of TC-1070's Rational reader vectors R1 to R4, the guard completes the same `true` value, outcome, losses and charge log through the reader view as through the checked package: R1 reads the bounded `Rational` literals `rational(1, 2)`, `rational(0, 1)` and `rational(1, 1)` and holds only if `0 < 1/2 < 1`, so a literal truncated to an integer fails it; R2 divides two `Rational` operands to the non-integer `1/2`; R3 divides the integer operands of `1 / x` under the expected type `Rational[0, 1; 1, 9]` to the non-integer `1/2`; R4 is the integer `div` of `7 div 2 = 3` and `-7 div 2 = -3` under the truncating law. R2 and R3 share the catalog identity `filament.op.rational.div` and are told apart by operand type. This bounds the vectors to that one slot and these four expressions and does not extend AC-28's listed slots. | Test (TC-1070) |
| FR-390-AC-76 | Two ordered slots that each complete under a v2 allowance when run with fresh accounts deny at the second slot's first unpaid checked location when they share that allowance. Denial returns no second value, keeps the first slot's spend, and reports its descriptor and ordinal. Raising the bound to the exact sum completes. | Test |
| FR-390-AC-77 | The checked source and admitted reader routes with identical location information give the same exact and one-short v2 results and first denied descriptors. A fresh retry of the denied slot begins from zero and can complete within the original allowance. | Test |

## Dependencies

- [FR-107](FR-107-evaluate-state-clauses-at-s6a.md): the `ProtocolClause` arm,
  the `Meter`, the charges of an expression's nodes and the clause evaluator
  this requirement extends to a protocol slot;
  [FR-090](FR-090-return-a-family-outcome-or-a-typed-family-refusal.md):
  the `Evaluation` shape.
- [FR-106](FR-106-admit-snapshots-and-invocations.md): the value grammar and the
  snapshot admission the supplied observation uses;
  [FR-100](FR-100-run-a-named-function-through-the-spine.md): the argument
  admission, the outcome mapping and the exit statuses.
- [FR-255](FR-255-name-the-setting-that-raises-a-reached-limit.md): the ten
  accounting counters and their setting names.
- [FR-381](FR-381-check-protocol-captures-activation-and-compensation-recovery-at-s3.md):
  the names each stage may read and the capture order that S3 checks;
  [FR-218](FR-218-check-every-protocol-control-construct-at-s3.md): the checked
  protocol and its frozen captures.
- [FR-383](FR-383-emit-a-checked-protocol-as-v2-protocol-nodes.md): the emitted
  protocol nodes and their read-back.
- FSpec FR-464, FR-465, FR-466 (the protocol node bodies, the stages and the
  slots that bar model state), FR-322 (the checked package), FR-056, FR-057,
  FR-058 (compensation registration, commit, retry and recovery).
- IR FR-352 (Contract IR; IR-1213, QSL-1398): the capability kind that
  witnesses an operation anchor for the reader. IR owns it and today witnesses
  only model-owned operation anchors. Source-declared operation calls
  (FR-390 "Source-declared operation calls from the reader", QSL-1400) require
  IR to add a witness kind that accepts the FSL source-operation identity row
  (`source_authority`, `source_identity`, `anchor_id`) and its strict-reader
  join; FSL edits no IR file. QSL-852 AC-11 does not depend on it.
- [FR-531](FR-531-evaluate-from-a-checked-package-read-from-its-bytes-alone.md)
  and [FR-517](FR-517-write-a-checked-package-handoff-directory-from-source-in-process.md):
  the `source_operations` and `source_objects` members of `identities.json`
  (`identities/5`).
- [FR-569](FR-569-declare-object-types-populations-and-operations-in-fsl-source.md):
  the source `object` declaration that declares a source-declared operation,
  and the source-object identity rows.

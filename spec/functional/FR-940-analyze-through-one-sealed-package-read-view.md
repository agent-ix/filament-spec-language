---
id: FR-940
title: "Analyze a checked package through one sealed read view over source-built and byte-read packages"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-087
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-531
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-630
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-850
    type: specifies
  - target: ix://agent-ix/filament-spec-language/FR-281
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-322
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-391
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-397
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-825
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-375
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-377
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-485
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-397
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-230
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-488
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-532
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-163
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-173
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-181
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-174
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-631
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-200
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-212
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-201
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-1051
    type: references
---
# FR-940: Analyze a checked package through one sealed read view over source-built and byte-read packages

## Description

When an analyze request selects a `package` (FR-850), the analysis engines
(FR-281) SHALL read the package they analyze only
through `fsl_package::AnalysisView`, a sealed read trait implemented for
exactly two types: `AdmittedPackageRead`, the strict reader's admitted
read-back of an in-process `CheckedPackage`'s own S4 emission, and the
`BarePackage` (FR-531) over a `CheckedPackageV2` the strict reader admitted
from bytes. Both hold an admitted `CheckedPackageV2`; a `CheckedPackage`
holds none (its emission is an optional `OnceLock<Emission>` of bytes), so its
byte-table facts reach analysis only through its admitted read-back. An analyze request that selects a `package` (FR-850)
analyzes its `BarePackage` through this view. A request that selects a
`program` compiles the source and reads the admitted package facts of its own
S4 emission (`read_evaluation_package`) through the same view. Both selections
use the shared front end and package evaluator forms specified by "Single
front-end completion". No value read from bytes becomes a `CheckedPackage`.
FR-621's complete retained emission graph is the scoped source exception for
identity conversion, exact declaration identity lookup and automatic untimed
source witness replay. It supplies no `AnalysisView` or other byte-table
facts; an item requiring an unavailable fact retains its typed cause.

### Decision: one package-backed front end preserves source capabilities

Source compilation and package admission are different intakes to one
analysis front end. A source-checked evaluator argument is a legacy API
shape, not a reason to retain a second analysis implementation. The
producer and reader must carry its required facts before that family's
shared package-backed path can replace its checked-graph builder.

Analysis from source is never narrowed by this replacement. An explicit-state,
invariant, weak-memory or frame item does not become `unsupported` because
its package projection is missing. Missing producer or reader coverage is
unfinished migration work. This does not authorize fabricated package facts,
admission or a fallback from selected package bytes to source.

Both selections reach the package evaluator forms below with the same
verdict, record, counterexample and replay required by FR-850. An evaluator
reads a selected package or the compiled package's own read-back only after
the strict reader admitted it. A genuine reader refusal stops the run before
an engine executes; inability to complete whole-unit emission retains the
separate source-availability contract in "A refused read of the compiled
package" and AC-61.

### Decision: a typed read view, not an exception to R-10

FR-087 R-10 says checked typestate is built only by S3 and S4, so that every
`CheckedPackage` is a package that passed the checker. Two ways reconcile it
with analysis from package bytes: a narrow named constructor that turns an
admitted v2 package into a `CheckedPackage`, or a read view that the engines
take instead of `CheckedPackage`. The view is chosen.

A `CheckedPackage` holds its S3 `CheckedGraph`: the source arena, the
checked bodies and the source-side names and spans. The v2 bytes do not carry
these (FR-531 "What the bytes do not carry"), so a `CheckedPackage` built from
bytes would have to invent them or leave them empty. Either way it would be a
`CheckedPackage` that never passed S3, which is what R-10 exists to rule out,
and every later reader of a `CheckedPackage` would have to ask which kind it
holds. The view needs no such value. FR-531 already lists every fact
evaluation reads from a package's bytes and requires the in-process route to
read the same bytes column, so one value exists per fact. The view is that
table as a trait. The engines read only those facts, so analysis gives the same
result on both routes because both routes read the same bytes.

## Inputs

- On the source route: the `AdmittedPackageRead` that
  `read_evaluation_package` returns for the `CheckedPackage` S4 built for the
  request's program: its emission's bytes read back by the strict reader.
- On the package route: the `BarePackage` over the `CheckedPackageV2` that the
  strict checked-package reader admitted from the `checked-package.json` of
  the FR-517 handoff directory the request's `package` selection names
  (FR-850 "Admission"), with the request's domain packages bound to its model
  selections and, through `BarePackage::with_supply`, the identity rows
  `ReadIdentityRows::read` admitted from that directory's `identities.json`
  and the equality rows `ReadEqualityRows::read` admitted from its
  `equality.json` when present. These rows are the identity witness the
  reader projection (`BarePackage::world()`, the bare walker and observation
  admission) reads; they come from the handoff files only, never from the
  package bytes (FR-531). Printing a clause's atom text (FR-931 "The lowering
  input") is not evaluation: it reads names and term structure from the
  package's own nodes, needs no identity row and builds no world.

## Outputs

```rust
// fsl_package, behind `std`
pub trait AnalysisView: sealed::Sealed {
    fn package(&self) -> &CheckedPackageV2;
    fn identity(&self) -> &LibraryName;
    fn model_selections(&self) -> Vec<DomainPackageRef>;
    fn dependencies(&self) -> DependencyClosure<'_>;
    fn claim_name(&self, name: &str) -> Option<ClaimOccurrence>;
    fn value_function(&self, name: &str) -> Option<ValueFunction>;
    fn claim_names(&self) -> ClaimNameRows<'_>;
    fn requirement_items(&self) -> &[RequirementItemRow];
    fn value_validity_records_of(&self, owner: &CheckedNodeId) -> &[usize];
    // ... one accessor per fact row of FR-531 "What the entry derives from
    // the bytes", each reading `package()`.
}
impl AnalysisView for AdmittedPackageRead<'_> { /* reads `admitted()` */ }
impl AnalysisView for BarePackage<'_> { /* reads the admitted package */ }
```

`sealed::Sealed` is private to `fsl_package`, so no other type implements the
view. The engines take `&dyn AnalysisView` or a type parameter bounded by it,
and `FR-621`'s outcome document is unchanged.

## Behavior

### Single front-end completion

The completed analysis front end SHALL resolve and dispatch both `program`
and `package` selections through one implementation over admitted package
facts. The shared implementation comprises explicit and default item
selection, generated occurrence selection, capability negotiation, subject
construction, evaluator selection and application of the caller's limits.
The relevant families are value validity and operation contracts, model
check, protocol, loop proofs, probability, hyper, refinement, timed, hybrid,
replay, conformance, simulation, schedulability, composition and synthesis.
An implementation that retains a checked-graph semantic builder for any of
these analysis families has not completed this migration.

When a `program` selection enters this front end, source intake SHALL compile
the authored input before producing its admitted package facts. When a
`package` selection enters it, package intake SHALL admit the supplied bytes
without compiling source. Both intakes retain the existing `AnalysisView`
implementations and admission authorities; this requirement grants no new
constructor, package format or exception to FR-087 R-10.

When an engine consumes a shared package fact, the front end SHALL obtain it
through `AnalysisView` or that fact's existing admitted package projection.
When an engine consumes an expression or predicate, both selections SHALL
use its package evaluator form. A retained public checked-source entry may
adapt its arguments to that same admitted input; it is not an alternative
implementation of the analysis decision. Pure representation readers,
source compilation and evidence checking remain distinct responsibilities.
FR-621's retained identity graph remains available for its declared identity
conversion and witness replay. It supplies no engine input fact and is not
an alternative front end.

When a migration removes a family's checked-graph builder, its package
producer and reader SHALL carry every fact needed by its currently available
source items, including the source-only entries of the
[FR-531 capability inventory](./FR-531-evaluate-from-a-checked-package-read-from-its-bytes-alone.md).
A missing producer or reader contract prevents that removal; it does not
authorize an additional `unsupported` result, a default grant, an invented
source fact or a bytes-to-checked conversion.

When an unrelated declaration prevents whole-unit S4 emission, a migrated
family SHALL retain the runnable item's source result and the unrelated
declaration's original typed refusal, as AC-61 requires. That family needs
genuine package facts admitted by their owning producer and reader contract
before its checked-graph builder can be removed. A retained identity graph,
an empty package, omitted evidence or a fabricated admission is not such an
input. This requirement defines no partial-package wire form. If the current
package contract cannot represent that input, the family's migration is
incomplete; the existing source capability is retained. A genuine strict
reader refusal still follows "A refused read of the compiled package" and
stops the run before an item executes.

When either intake prepares an engine input, the front end SHALL retain the
original prepared model, world, clock and reference owners and the caller's
finite native limits and cancellation. An adapter grants no fresh allowance and does
not repeat normalization. Compilation, emission and reader admission remain
bounded by their existing stage limits. Expression evaluation retains
[FR-531's package evaluation semantics](./FR-531-evaluate-from-a-checked-package-read-from-its-bytes-alone.md),
including the named bound, required amount and typed stop on denial.

When a diagnostic or evidence record names a consuming use, the front end
SHALL preserve its admitted occurrence, selected source region and available
location. Source provision may supply authenticated display text; semantic
execution of a `package` selection requires no source text. A byte expression
with no captured location retains `None`, while a checked-source call with
its genuine location retains that location, as AC-63 requires. Neither
location is fabricated or erased to make the records appear equal.

When an analysis result is checked, the front end SHALL preserve
[FR-1051's independent checker boundary](./FR-1051-keep-each-certificate-checker-on-a-declared-trusted-base.md).
Shared admission and fact readers do not make a replay or synthesis checker
call its producer's analysis as its oracle. This migration removes duplicate
front-end decisions, not independent evidence validation.

When a family's source entry is redirected to the shared implementation,
that family SHALL preserve the existing positive, refusal, incomplete,
source-deleted, replay and caller-bound cases before its superseded semantic
builder is removed. The migration adds no package capability by merely
renaming a pending cause or making the source route return the same
unsupported result.

A selected payload-bearing model variant SHALL use its authenticated joined
`model_unions` row as its package model-input form, as the tuple-payload case
of AC-30 requires. A complete joined union row SHALL satisfy the variant
form gate alongside the existing payload-free model-enumeration shape.
Source unions retain their `composite_type/union` form and authenticated
`source_unions` rows. A missing, foreign or inconsistent row SHALL retain native admission's refusal;
no unjoined variant or source fallback is admitted by this reading.

After the shared value target selects a finite union parameter domain from
those authenticated declarations, package value-validity settlement SHALL
enumerate that domain through the same value checker as the source route.
It SHALL NOT reject the selected domain merely because it is a union.
Unsupported payload domains retain the shared target's typed shape refusal.

When a selected model tuple is used as a union payload, the package world SHALL
retain the shared selected-type projection's witnessed tuple key and exact
positional types under the invocation's native join allowance.

The package evaluator SHALL use that joined key for tuple values.

When an admitted tuple projection selects a declaration-order position, the
package expression projector SHALL construct the existing tuple-projection
evaluator node from that admitted position and the witnessed tuple key.

The package world and expression projection SHALL NOT derive a replacement
tuple identity from its shape or name.

When locating projected function-body terms, the package projector SHALL
follow FSpec FR-322's admitted body walk, including its container boundaries.
An expression reached only inside a union payload remains unlocated because
that body walk carries no row for it; a missing row for a term within the
admitted body walk remains a fault, rather than an invented location.

Source enum evaluation SHALL retain its declaration and member identities,
authored ordered ranks and the source enum-member expression's runtime
semantics on both routes. Two declarations that use the same case spelling SHALL remain
distinct. The same value-size refusal and search-bound outcome are required
on both routes. Live-frame, storage, deadline and cancellation behavior is
route-local; their stop records, needed amounts, locations and poll positions
need not match. Checked calls retain
their actual checked root location (FR-090); byte calls retain the captured
location when present and `None` where the bytes carry none (FR-531 "What the
bytes do not carry"). Atomic enum-value bodies carry no function-body term
row under FSpec FR-322, so this rule supplies no invented body origin.

The model runtime SHALL retain the genuine normalized model owners produced
at its original normalization boundary on the checked-source and
admitted-package routes, including their effective views, declaration
identities, reverse lookup, implicit source-package and clock declaration
data, original normalization limits and cumulative stage state.

Prepared inputs, scoped model systems and their reference catalogs SHALL
borrow or share those same owners, without repeated normalization,
replacement authority rows, fresh grants or fabricated snapshots.

When a checked-source input supplies no prepared owner, the runtime SHALL
prepare its owners during its ordinary runtime normalization. Re-admitting a
selected domain package SHALL use the same full domain-package reader as
compile-time intake, retaining original member names, declared units and
other normalization provenance needed by selected identity rows. Rebuilding
only its structural records SHALL NOT discard those admitted facts.

Reference catalogs SHALL authenticate the actual runtime model's selected
declarations against the checked-source producer or strictly admitted package,
as appropriate. The checked-source route does not require successful strict
emission of the entire package to retain model authority. A full canonical
graph retained only for result identities remains graph authority, never
admitted execution facts; available sibling items retain their ordinary
results and an unavailable declaration retains its original typed cause.

Reference restoration for model analysis SHALL select an observation produced
by the consuming runtime. The shared reference codec SHALL authenticate that
runtime and observation before using the observation's admitted object
environment. Sharing prepared model owners or a probability work scope does
not authenticate another runtime's observation. A codec with model identity
authority alone remains available for encoding, but SHALL return a typed
missing-observation refusal when asked to restore a reference.

After validating the complete declaration, universe and native object identity,
restoration SHALL require that complete reference to be present in the selected
observation's admitted objects. A key permitted by a model universe, a matching
object key under another type or universe, or presence only in another state
does not establish membership. A later state may admit objects absent from the
initial state; it is the selected observation, not a saved initial population,
that governs restoration. Failure SHALL retain the offending member's pointer
and a typed membership cause. This check SHALL use the caller's cumulative
work/storage budget and original Cancel. Direct-call restoration SHALL retain
FR-098's existing unresolved-reference policy where the genuine call
environment explicitly selects it. Restoring an `over` binding additionally
requires the original explicit population selection and that population's
actual binding; membership SHALL NOT infer or replace that selection.

- While a `package` is selected, every analysis engine, the default-item
  rule, the claim-name lookup, the subject binding and counterexample replay SHALL read
  the package only through `AnalysisView`, and no engine SHALL take a
  `CheckedPackage` or a `CheckedGraph`.
- While a `program` is selected, every engine SHALL read each fact of
  FR-531's table through the `AdmittedPackageRead`'s view.
- While either selection is analyzed through the shared front end, an
  evaluator whose legacy entry takes a source-checked value SHALL consume
  the corresponding admitted package form, as "Single front-end completion"
  requires. Its producer/reader prerequisites preserve the source capability.
- While a `program` is selected, FSL SHALL NOT settle an item `unsupported`
  because a fact is absent from FR-531's table or from the package bytes.

### Package forms of the source-checked evaluators

- If package admission stops because a selected item family has no package
  form, the outcome SHALL keep the request-level `unsupported_construct`/
  `not-yet-implemented` diagnostic and exit 21. Its `items` SHALL retain
  the responsible item's original index, selected claim name when present,
  unsupported disposition, matching accounting and FR-622 axes when scoped.
  No evaluator ran and no other item acquires a result. A whole-package
  admission error with no selected item SHALL retain an empty `items`.
- Each evaluator of FR-531's source-checked inventory row that an analysis
  engine calls SHALL have a package form that reads the clause, node or state
  clause it evaluates from the view: the formula operations, operand edges
  and `holds` atoms from `formula_graph()`, the guard, frame and invariant
  bodies from the admitted checked nodes, and the binders from the checked
  predicate view (FR-515). The package form SHALL return the value the source
  form returns for the package and the source it was compiled from.
- `AnalysisView` SHALL be implemented for `AdmittedPackageRead<'_>` and for
  `BarePackage<'_>` and for no other type; it SHALL NOT be implemented for
  `CheckedPackage`.
- The `AdmittedPackageRead` implementation SHALL read each fact from its
  `admitted()` package, never from its `source()` package's `CheckedGraph`,
  so the two implementations return equal values for a package and the bytes
  it was written to.
- No function SHALL convert a `BarePackage`, a `CheckedPackageV2` or any value
  read from bytes into a `CheckedPackage` or a `CheckedGraph` (FR-087 R-10).
- A fact an engine needs that FR-531's table does not list SHALL be added to
  that table, with the row of the v2 package that carries it, before an engine
  reads it on the package route, so the package route settles every item
  with the verdict, record, counterexample and replay the source route gives
  (FR-850 "Equality with the source route"). No package-route item SHALL
  settle `unsupported` for a fact or an evaluator the source route reads.
- The package form of an expression evaluator SHALL return equal completed
  semantics and deterministic value/search-limit outcomes on the source and
  package routes. A semantic decision made from a checked-graph fact SHALL be
  made on both routes from a fact the package records; where the checked graph
  holds a fact the package does not, the decision uses a shared semantic fact,
  as FR-397 derives IEEE ordering composition from expression shape, and never
  from a fact only the source route has.
- On the package route, the subject builder SHALL build an item's protocol
  subject (FR-205) from FR-531's protocol-subject row: the protocol clause
  it builds from the admitted `protocol` nodes and `protocol_locations` rows
  SHALL equal S3's FR-218 checked clause for the package and the source it
  was compiled from in every member, as FR-850-AC-8 requires of a temporal
  clause. Each static role takes its declared model or model type from its
  `role` node and is bound by resolving the request's `roles` selection, or
  the binding by construction of a role on a whole model, against the
  package's `model_root` selections, with FR-205's `wrong-role-mapping`
  refusals; the `over` universe comes from the selected-model population
  catalog row of its population, the capacity names from the clause's
  `symbolic` queue capacities, and each outermost `parallel` is resolved by FR-219 from the
  request's `memory` member and the `parallel` node's source default. An
  item over a protocol subject, and a request carrying `memory`, therefore
  settle on the package route with the source route's record, and never
  settle `unsupported` or refuse because a package is selected.

### Bounded probability-event package form

An origin-activated `Probability` event whose formula is a root `holds(P)`
or a chain of closed step-bounded `eventually`/`always` operators over that
atom SHALL have a package form under the selected event-position
false-extension profile. The package form SHALL read the shared formula
arena and each predicate from the admitted formula and expression nodes,
retain the owning claim occurrence and binder, and derive the horizon from
the interval bounds. It SHALL construct neither a source body nor a source
checked graph. Missing, ambiguous or unsupported profile facts and other
temporal formula shapes retain an explicit typed pending refusal, never a guessed
infinite-trace profile. A bounded probability formula's selected temporal
profile SHALL be retained in `lock.profile_selections`, using the existing
profile-selection representation, and in the claim's existing
`temporal_profile` member. The reader SHALL use that claim-owned selection
rather than infer it from other claims' lock selections. A bounded formula is not reinterpreted as
an interval-less reachability claim.

This includes FR-196-AC-5 and TC-641's `always[0,3]` undefined-read case:
package intake SHALL retain that claim so the checker can replay the first
undefined observation with the unadvanced monitor key. The source and
package entries SHALL use the same checker-side bounded rule, which still
rederives its monitor independently of the certificate producer. This
projection does not admit a new EN-5 theorem or change the checker's
supported formula fragment.

The other source-decided forms explicitly named by AC-39 are not excluded
by this bounded-formula restriction: their package forms SHALL retain the
admitted reachability targets, rewards, measure bounds and fraction weights
and reach the same existing checker rules as their source forms. A typed
pending refusal for a missing or ambiguous profile does not authorize
dropping an otherwise readable AC-39 case.

### Requirement records

- `AnalysisView` SHALL expose the package's requirement records as Contract
  IR's typed read of FSpec FR-825's `requirement_items` rows and
  `claim`/`value_validity` and `claim`/`operation_contract` nodes:
  `requirement_items()` in package order, a
  row's index being its record's request index, and
  `value_validity_records_of(owner)`, the indices of the rows a function
  node owns. Value-validity records expose the owner, bound, conversion,
  terminal frame, extent roots and object types; operation-contract records
  expose the Boolean result bound, invariant marker, operation anchor, body
  object references and population domains, with the exact extent on the row.
  It SHALL also expose the admitted `path_condition_frames` table and a
  borrowed outermost-first path-condition view for each value-validity record,
  backed by its terminal frame id; an operation-contract record has no path
  condition. The source route's `AdmittedPackageRead` and the package route's
  `BarePackage` SHALL return equal rows, records, frames and views for
  a package and the bytes it was written to; neither route materializes one
  expanded guard vector per record.
- On the package route, the settlement of a run call's items (FR-961 steps 4
  and 5) SHALL take each item from these rows: its claim, request index,
  kind and extent from the row, and its result bound, conversion context,
  shared path-condition view, extent roots and referenced object types from
  the row's record node and frame table. The FR-331 request item it writes,
  the candidates FR-075
  computes from that kind and extent, and the record the linked engine or
  provider settles SHALL equal the source route's for the same item. The
  linked engine evaluates the application, its guards and its bound from
  the package's nodes through the package call path (FR-945), never from a
  `CheckedGraph`, and counterexample replay of a `refuted` item calls the
  owner function through the same path, binding only the parameters the
  record's `extent_roots` name (FR-098). No item is rebuilt from the graph,
  none is dropped, and none settles `unsupported` for a fact these rows
  carry.
- A source-owned package-route `operation-contract` item SHALL be built from
  its row and `OperationContract` record plus the claim/form nodes in the
  package. Its claim, request index, capability, extent, Boolean result
  bound, invariant status, operation anchor, model references and populations
  SHALL equal the source route's `RequirementRecord` and `ContractClaim`; the
  same request selection, case bound and package subject reach the same
  contract checker. It SHALL settle with the same item record and exit as
  source analysis. A package missing this required form is a strict-reader
  refusal when malformed, never the analysis refusal "requirement record has
  no package form" and never `unsupported` for a valid source-owned record.
  Generated relation and refinement operation-contract items are not
  source-owned records and follow "Generated operation-contract items owned
  by package forms" below.

### Claim names

- The package's claim-name source SHALL be its name tables: FSpec FR-322's
  `temporal_clause_names` for temporal clauses and `claim_names` for state
  clauses, refinements and every non-temporal claim. `AnalysisView` SHALL
  expose `claim_name(name) -> Option<ClaimOccurrence>`, which resolves a bare
  or qualified claim name to the (`declaration`, `occurrence`) of the claim
  row of exactly one declaration in those tables (FSpec FR-322 "Rows of one
  declaration": the declaration's row on its own node, its `claim`
  occurrence row first), and `claim_names()`, the admitted rows in package
  order; the claim-name lookup, the default-item rule and counterexample
  replay of both routes read claim names through these accessors only.
- `AnalysisView` SHALL also expose `value_function(name) -> Option<ValueFunction>`, the one resolution of a function name to a pure function (a graph node tagged `function` of form `pure_function`) and its `declaration` occurrence, by the rule `claim_name` applies (the whole qualified name, or a bare name that is the last segment of exactly one declaration; `None` otherwise). A name a clause or claim table carries is resolved by `claim_name` first. Every site that selects a pure function for a request claim (the analyze value-validity resolver, the value-check target and the package function projection of a claim) SHALL select through it or through the node it returned, while the call route selects by the exact single-segment declared name, as before. `fsl_analyze::package_value_claim` is the one reading of what that function denotes as a `value-validity` claim (FSpec FR-484 "Claim"): `Clause` (the body root at its least `claim`/`declaration` occurrence), `NotAForm` (a non-`Boolean` function, on its `declaration` occurrence) or `Pending` (a `Boolean` function with no such occurrence); analyze and `native-generate/1` both read it.
- The two tables SHALL be one claim namespace (FSpec FR-322 "One claim
  namespace"): a request's `{"claim": name}` names no table, and a temporal
  clause row carries only its bare name, so a name in both tables could not
  resolve to exactly one row. Every claim-bearing declaration of a unit (a
  temporal clause, a hyper clause, a state clause, a refinement, a step
  relation, and a state-graph, probabilistic, schedulability or other
  non-temporal claim) is one name in that namespace. When a unit declares two
  such declarations with one declared name, of any kinds (two probabilistic
  claims included), S3 SHALL refuse the later
  `ambiguous_declaration`/`ambiguous-name` at its name, naming both. The
  exception is two state clauses, or a state clause and a function, which
  FR-104 refuses at every declaration of the name. A request names one
  declaration, and two declarations of one name would leave the package with
  two rows of one `qualified_name`, which the strict reader refuses (FSpec
  FR-322 "Claim declaration names"), so `claim_name` never sees one.
- The writer SHALL give every occurrence a declaration introduces the
  declaration's name, `qualified_name` and whole-declaration
  `declaration_region`. A step relation has a row for its `declaration` and
  for its `claim` occurrence. A derived conjunction node has a row for each of
  its `claim` occurrences, carrying the contributing clause's name, path and
  region (FR-105). A hyper clause has rows on its `hyperproperty` node, and
  its body wrapper has none (FR-488). Rows of one declaration are one name,
  never a duplicate.
- On the source route the `AdmittedPackageRead` SHALL read the same tables
  from its own S4 emission, so both routes resolve a name to the same
  occurrence. A claim that the source declares and the tables do not name is
  a package-writer defect the strict reader refuses (FSpec FR-322-AC-458),
  never a claim the package route silently lacks.
- No implementation SHALL derive a claim name from a node body, a source
  region, a `NodeRef` path or source text.
- A model is named on the package route by the package identity of its
  model selection, read from `model_selections()`, never by a source alias:
  the package records model selections by identity only. The qualified name
  of a timed model is `[module_name(domain package identity), "Timed"]`
  using FSpec FR-814's `M_`-prefixed injective ASCII encoding. Consumers
  take the domain identity from the model selection. Otherwise equal
  units importing one domain package under different aliases and retaining
  the same source spans write equal bytes. A derived
  item over a model subject that names its model by an alias settles
  `invalid-request` `invalid_capability`/`model-alias`, naming the identity
  to use, as FR-850 "Building the analysis input" states.

### Claim occurrence ordinals

Structurally equal declarations share one node, and each is its own `claim`
occurrence of that node with its own ordinal (FSpec FR-322 "Temporal clause
names"). Neither the node nor the name alone identifies a declaration: the
node is shared, and the name is not a node-identity input. Only the whole
occurrence key (node, `claim` role, ordinal) does. The two routes therefore
agree on an item only if they number the occurrences of a shared node the
same way and key every later step on the whole key.

- The `claim` occurrences of one node SHALL be numbered per node and role,
  from 0, in the source order of the declarations that introduce them. The
  first declaration of the node in source order is its `claim` occurrence 0,
  the next is 1, and so on. A declaration's ordinal SHALL NOT depend on the
  declarations of any other node. A unit that declares `BelowThree` and then
  `AtMostTwo` with one formula gives `BelowThree` occurrence 0 and
  `AtMostTwo` occurrence 1 of their shared node.
- The source route's checked declaration (a temporal clause's
  `TemporalClauseNode::claim`, and the checked occurrence of every other
  claim-bearing declaration) SHALL carry the ordinal its emitted
  `temporal_clause_names` or `claim_names` row carries. Giving a later
  declaration of a shared node ordinal 0 would make it the first
  declaration's occurrence: two declarations would have one key, and that
  declaration's record and replay would be reported at another
  declaration's occurrence.
- Negotiation, the item's claim-family and authored-occurrence checks, the
  engines, the item record and counterexample replay SHALL key on the
  whole occurrence key that `claim_name` returns, on both routes. They
  SHALL NOT select a declaration by its node alone, for example by taking
  the first checked clause whose node matches and comparing its occurrence.
  A node that structurally equal declarations share holds one declaration
  per `claim` occurrence, so the first declaration of the node is not
  necessarily the declaration a request names.

### Package form of a state-graph claim

A state-graph claim (`possible`, `always possible`, `unique path`, FR-165)
is analyzed on the package route from the `claim`/`state_graph` node FR-410
writes, and from nothing else. That node and the rows beside it already hold
every fact the source route's `CheckedStateGraphClaim` holds, so the package
route reads them and settles the item with the source route's record.

- FSL SHALL read a package state-graph claim from these package facts:

  | Fact of the checked claim | Package source |
  | --- | --- |
  | the claim's occurrence key | its `claim_names` row's (`declaration`, `occurrence`), resolved by `claim_name` ("Claim names", "Claim occurrence ordinals") |
  | name and span | the row's `name` and `declaration_region` (FR-850 "Equality with the source route") |
  | form | the node body's `kind` binding: `possible` is `Possible`, `always-possible` is `AlwaysPossible`, `unique-path` is `UniquePath` (FR-410) |
  | `over` | the body's `over` binding: a reference to the `value`/`parameter` node, whose `Reference<T>` type projection gives the object type `T`, or the empty aggregate for no `over` |
  | each predicate | the node the body's `from` or `target` binding references: an `expression` node is a written predicate, whose term is read through the same reader projection FR-940 "Package forms of the source-checked evaluators" uses for a state clause body, with the `over` parameter at slot 0; a Boolean `value`/`literal` node `true` is the constant predicate; `from` the empty aggregate is no `from` (`Possible`) |
  | the claim's capability and requirements | the form and the `over` type, classified by FR-165's rules over the package's type environment within S3's position limit, as the source route classifies them |

  The `from` of an `always possible` claim written without `from` is the
  `true` literal node (FR-410), so it reads back as the constant predicate,
  as the source route's claim holds it.
- The package route SHALL rebuild the claim as S3 builds it, through
  `CheckedStateGraphClaim::of_package_form`, from the record
  `BarePackage::state_graph_claim_form(claim)` returns for the claim's
  occurrence key. The rebuilt claim's name, span, `over`, form, capability,
  requirements and occurrence SHALL equal the source route's checked claim
  for the package and the source it was compiled from. A written predicate
  of the rebuilt claim holds its package node key and slot count, and no
  source-checked body (FR-087 R-10).
- A state-graph predicate SHALL be evaluated through the model-check
  evaluator port keyed by the claim's occurrence key and the predicate's
  role, the FR-475 body slot that references it (`from` or `target`; the
  end predicate of a `unique path` claim is its `target`), on both routes,
  as a temporal clause's
  `holds` atom is keyed by its clause and formula position. Both routes
  evaluate the predicate node's admitted reader projection through the same
  `fsl-eval` package expression evaluator, under the same
  finite value-size and search limits, so a predicate gives the same completed
  value, `Undefined`, non-resource refusal or search-bound outcome at every
  state on both routes. Storage, deadline and cancellation outcomes are
  route-local. Every consumer of a predicate, the
  state labels of the exploration, the partial-order reduction's atom reads,
  counterexample and witness replay (FR-170) and the state-graph
  certificate's recomputation (FR-169, and over a timed subject the zone
  certificate of FR-852 and FR-244), SHALL read the predicate through
  that port or through the predicate's reads as the port reports them, never
  through a `CheckedNode` on the package route.
- So a package state-graph item SHALL settle with the record, verdict,
  witness or counterexample, replay and certificate the source route gives
  for the same item (FR-850 "Equality with the source route"). No package
  state-graph item settles `unsupported` for a fact this section lists.
- A `claim`/`state_graph` node that FR-475's reader admitted but whose
  `over` reference names no `value`/`parameter` node, or whose predicate
  node is neither an `expression` node nor a Boolean literal, is a reader
  defect, not an analysis outcome; the package form refuses it as the
  malformed node it is (`MalformedNode` with the node key), and the item
  settles `failed` with that internal fault, never a verdict.
- A name in both name tables is refused before any state-graph package form
  is built. On the source route, S3 refuses the later of two claim-bearing
  declarations that share a name `ambiguous_declaration`/`ambiguous-name` at
  its name, naming both ("Claim names"); the whole request refuses at S3,
  exit `20`, with no item settled. On the package route, the strict reader
  refuses the first `claim_names` row whose `name` equals a
  `temporal_clause_names` row's `name`, `ambiguous_declaration`/
  `ambiguous-name` at `/claim_names/{i}/name`, naming both rows (FSpec
  FR-322 "One claim namespace"). FR-850 "Admission" turns that reader
  refusal into a whole-request refusal at the request stage: category
  refusal, the reader's code and cause, `details.path`
  `/claim_names/{i}/name`, `items` `[]`, `last_stage` `null`, exit `20`,
  before any item is resolved and before any engine runs.

### Package form of a hyper clause

A hyper clause (FR-172) is analyzed from its `claim`/`hyperproperty` node,
the body wrapper that node's `body` binding references, and the nodes they
reference (FR-488), and from nothing else. The engines of FR-631 (EN-1's
product, copy-swap, witness-set, projected and single-existential checks,
settlement, replay and FR-163's product-closure checker) read the clause
through one record, the **hyper form**, which both routes read through this
view.

#### Decision: one hyper form on both routes, read from the bytes

The engines take a `CheckedHyperClause` and evaluate its atoms and `match`
conjuncts. S3's clause cannot serve the package route, and it also cannot
serve as the value the package route's rebuilt clause must equal member for
member. Three of its members are spelled by facts the bytes do not carry
(FR-531 "What the bytes do not carry"): its formula arena is numbered in
source arena order, its copy-swap normal form sorts operands by their
checked encoding (FR-174), and its atom conditions and conjuncts are
source-checked bodies. A package-route clause numbered and sorted from the
bytes would hand the engines different atom indices, a different body
automaton numbering and therefore different product-state keys, so the
certificate, counterexample letters and refusal positions of the two routes
would differ for one package.

The hyper form is therefore read from the package on both routes, as FR-531
already requires for every other fact the bytes carry: on the source route
from the `AdmittedPackageRead` of the unit's own S4 emission, on the package
route from the `BarePackage`. Both are the same bytes, so the engines read
one value per fact and FR-850's equality holds by construction. S3's
`CheckedHyperClause` keeps its role in checking and emission (FR-172 to
FR-174, FR-487, FR-488) and is never read by an analysis engine. Both routes
evaluate the atom or conjunct node's admitted reader projection through the
same package evaluator port, as for a state-graph predicate.

The rebuilt clause is a `CheckedHyperClause` built by
`CheckedHyperClause::of_package_form`, as a state-graph claim and a temporal
clause are rebuilt. It holds package node keys and slot counts for its atom
and conjunct bodies and no source-checked body, and it is neither a
`CheckedPackage` nor a `CheckedGraph`, so FR-087 R-10 is not touched. Neither
route recompiles source to obtain it: on the package route there is no
source, and FSL never falls back to it.

#### What a hyper form receives

`AnalysisView::hyper_clause_form(claim: &OccurrenceKey) ->
Result<PackageHyperForm, BareClauseRefusal>` SHALL read the hyper form of
the clause whose `claim` occurrence `claim` is, as `claim_name` resolves it
("Claim names", "Claim occurrence ordinals"), from these package facts:

| Fact of the hyper form | Package source |
| --- | --- |
| occurrence key | the clause's `claim_names` row's (`declaration`, `occurrence`) on its `hyperproperty` node |
| name and span | that row's `name` and `declaration_region` (FR-850 "Equality with the source route") |
| profile | the `temporal_profile` law of the body wrapper's `filament.op.temporal.clause` application, read as the package's `profile_selections` row it equals |
| aliases | the `subjects` bindings, in order: each binding's name is the alias and its `model_root` reference the package identity it selects, read from `model_selections()` |
| object parameters | the `parameters` bindings in order: the name, and the object type `T` of the `model` node it references; its alias is the alias of the trace variables whose atom slots read it (S3 refuses one parameter read under two aliases); a parameter no atom slot reads takes the first `subjects` alias whose package declares `T`, and reads nothing in any engine |
| quantifier prefix | the `quantifiers` Tuple: per Group in order, `variable`, `quantifier` (`forall` or `exists`), `alias`, and the fairness set as the `temporal`/`fairness` nodes its references name, in order, each read as FR-337's fairness argument is read |
| atom slots | the `value`/`parameter` nodes named in the atom slot form `slot_s<esc(p)>_s<esc(t)>` that the wrapper's `over` and the atom terms reference (FR-488 "Atom slots as parameter nodes"), atom slot `k` being the one such node at level `k`, the wrapper's `over` reference being atom slot 0; the levels form one scope for the atom slots only, so each level from 0 to the highest names exactly one atom slot node; each slot's trace variable `t` and parameter `p` are decoded from its reserved name `slot_s<esc(p)>_s<esc(t)>` (FR-488 "Slot node names") |
| body | the wrapper's `formula` reference, read as `formula_graph()` in pre-order as FR-515 reads a temporal clause's formula, operators, intervals and operands as FR-337 writes them |
| atoms | each distinct `holds` operand node, numbered by first use in that pre-order (FR-532 "Atom index"), with its slot count; the component of each model read in it is the trace variable of the slots at the read's roots, which FR-488 "Clauses S4 does not emit" makes exist and agree for every read S4 writes, and an indexed reference literal takes the component of the read that encloses it |
| `match` conjuncts | the `match` aggregate's terms in package order; a conjunct belongs to `μ_E` when a slot node it reads names an existential variable of the prefix in its decoded reserved name (`op_s<t>`, `rcv_s<t>`, `arg_s<t>_s<T>_s<name>_s<p>`, FR-488 "Slot node names"), and to `μ_U` otherwise, a constant conjunct included; each conjunct has its own slot scope: its step-label slot nodes are numbered from level 0 in the order it reads them, independently of the atom slots and of every other conjunct, so a conjunct slot and an atom slot may both sit at level 0; its index within its part is its rank among the package-order conjuncts of that part, which is S3's index (FR-488 "Match conjuncts" writes them in source order) |
| `align skip` | the `align_skip` references in order, each `state`/`operation_anchor` node read as the operation key it anchors |
| form | FR-173's classification applied to the profile, prefix, fairness sets, `align skip` and body above |
| copy group | FR-174's copy-swap detection applied to the prefix, fairness sets, `μ_U` and body above, over the package normal form defined below ("The package normal form") |

Each row of this table is a fact of FR-531's table of facts read from the
bytes, so both implementations of the view return it ("Package forms of the
source-checked evaluators"). Building this record performs no evaluation. It reads no source text, no `source_map` region
other than the `declaration_region` of its row, no occurrence site label and
no `NodeRef` path.

#### The package normal form

S3 decides copy-swap (FR-174 "Copy-swap detection") by encoding the body,
each `holds` atom and the conjunction of `μ_U` in a normal form, once as
written and once under the swap `σ` of two universal variables, and
comparing the bytes. The source encoding names a model read by its operand
and trace (`c.value @ a`). The package term has no `@`: the read is the
atom slot node of (`p`, `t`). The term `σ(φ)` is not a term the package
holds, because renaming a trace changes which slot node a read names, so
the package normal form is computed as an encoding, never looked up as a
node key.

- The package normal form SHALL encode each term bottom-up from the
  package nodes it references:
  - An atom or conjunct slot node is encoded as its decoded pair (`p`,
    `t`), or its decoded step-label read (`op`, `rcv` or `arg` with its
    fields, and `t`). `σ` is applied to `t` before the encoding, and the
    slot's level is not part of the encoding. The level is a position in
    one term's slot list, and `σ` moves a read from one level to another.
  - Every other node is encoded by its node tag, its operation identity or
    literal value, and its operands' encodings in order. A local binder of an atom (a
    `value`/`parameter` node at a level after the atom slots, FR-488 "The
    body") is encoded by its level, which `σ` does not change.
  - The operands of `and` and `or` (expression and temporal) are
    flattened through nested `and` or `or` of the same operator. The
    operands of `and`, `or`, `=` and `!=` are then sorted by their
    encodings, after each operand is encoded under `σ` and before the parent
    is encoded.
  - The `match` conjunction is the `μ_U` conjuncts' encodings, sorted.
  - An **opaque** node is a node whose operand subtree reads a slot and
    whose form is in the opaque table below. Such a node makes the pair
    not swappable, because S3 does not normalize through the source form
    it lowers from. Every other node is encoded by its tag and normalized
    through as above. That includes the forms S3 also normalizes through:
    `if`, `call`, field select, index, `value`, `deref`, `ref`, `present`,
    `size`, `contains`, `drop first`, `remove one`, `pre`, negation,
    `not` and every binary operator.

    | S3 opaque source form (FR-174, `is_opaque`) | Package node it lowers to (FR-093) |
    | --- | --- |
    | `case` | `filament.op.control.case` |
    | `let` | `filament.op.control.let` |
    | record construction | the record `value` node S4 writes for the construction |
    | collection literal | the constructor application `filament.op.collection.<kind>` of its collection kind |
    | query (`map`, `filter`, `forall`, `exists`, `count`, `only`, `sum`) and the aggregate `count` and `sum` | `filament.op.collection.map`, `.filter`, `.forall`, `.exists`, `.count`, `.only`, `.sum.<carrier>` |
    | `flatten` | `filament.op.collection.flatten`, `filament.op.collection.flat_map` |
    | `accumulate` | `filament.op.collection.fold` |
    | `seq` | `filament.op.collection.map` over an `integer_range` bounded domain |
    | `lookup`, all instances | `filament.op.model.lookup` |
    | `dispatch` | `filament.op.model.dispatch_call` |
    | power | `filament.op.quantity.pow` |
    | `reaches` | `filament.op.model.reaches`, `filament.op.model.reaches_field` |
    | population, quantity literal, reference literal, protocol reference | leaf nodes with no operand (a population reference, a quantity `literal`, a reference literal), which never hold a slot read and so are never opaque |
    | `convert` | none: see the next item |

  - **Conversions are normalized through on both routes.** S3 treats an
    explicit `convert` as opaque, but an implicit conversion that S3 types
    into an equality operand (FR-397) is not an S3 expression node, so S3
    normalizes through it. Both lower to the same package conversion
    applications: `filament.op.numeric.convert`,
    `numeric.convert_rounding`, `numeric.narrow`, `quantity.convert`,
    `collection.convert`, the `ieee.to_*`, `ieee.from_exact` and
    `<family>.to_<kind>` text conversions. So the package cannot tell the
    two apart. A conversion is a total, deterministic function of its one
    operand, so exchanging two traces commutes with it, and normalizing
    through it is sound. The package normal form therefore encodes every
    conversion by its tag and normalizes through it. A clause whose only
    obstacle to a swap in S3 is an explicit `convert` over a slot read
    therefore has a larger copy group on the rebuilt clause than in S3's
    record. The engines read the rebuilt clause on both routes, so the two
    routes still agree.
  - S4 SHALL NOT lower a node that S3 normalizes through to an application
    of the opaque table, and SHALL NOT lower a source form of the opaque
    table to any other form, so the table decides opacity from the package
    alone.

- Two operands then have equal encodings exactly when the source route's
  operands have equal checked encodings, because both encodings are
  injective on structurally equal terms and each read of `x @ t` is a slot
  of (`x`, `t`). The swappable relation, the classes and each generator's
  atom exchange (equal encodings paired in atom-index order) are therefore
  S3's, with S3's atoms renumbered by FR-532's atom index. The one exception
  is the conversion rule above.
- Worked example. AC-16's `Equal` has atom slots `slot_sc_sa` (level 0)
  and `slot_sc_sb` (level 1) and one atom,
  `and(<=(value(slot(c, a)), 3), <=(value(slot(c, b)), 3))`. Under
  `σ = (a b)` the operands encode as `<=(value(slot(c, b)), 3)` and
  `<=(value(slot(c, a)), 3)`. Sorting restores the written order, so the body
  and atom encodings equal the plain ones. `a` and `b` form one class, with
  the generator `{first: 0, second: 1, atoms: [0]}`. For the body
  `always holds(c.value @ a <= 3)` alone, `σ` turns `slot(c, a)` into
  `slot(c, b)`, the encodings differ, and there is no class.

#### What a hyper form returns

- Every `PackageHyperHolds.span`, and the corresponding rebuilt formula
  `Holds` span, SHALL be the span of the selected `claim_names` row's
  `declaration_region` over both package views, `AdmittedPackageRead` and
  `BarePackage`. It is declaration-level diagnostic metadata, derived from
  no expression `source_map` region. S3's source-checked clause retains its
  expression diagnostic spans; only the comparison below canonicalizes them.
- `CheckedHyperClause::of_package_form(&PackageHyperForm, types)` SHALL
  return the clause the engines read, with `occurrence()` the form's key,
  `condition(atom)` returning `None` for every atom (no source-checked body),
  and the atom node key and slot count of each atom and the node key of each
  conjunct in their place.
- On both routes the analysis entry SHALL resolve a hyper item by
  `claim_name`, read the form through the route's view and rebuild the
  clause, and SHALL NOT take the clause from `CheckedGraph::hyper_clauses()`.
- The rebuilt clause's name, span, profile, aliases, object parameters that
  an atom slot reads, quantifier prefix with fairness sets, atom slots,
  number of conjuncts in each part, `align skip`, form, copy-group classes
  and occurrence SHALL equal S3's checked clause for the package and the
  source it was compiled from. Its formula arena, atom indices and copy
  generators SHALL equal S3's after S3's atoms are renumbered by FR-532's
  atom index and S3's formula `Holds` spans are canonicalized to that row's
  `declaration_region` span. This canonicalization changes only diagnostic
  spans: every semantic node kind, operator, level and operand structure
  remains in the equality comparison. The copy group is equal to S3's by "The package normal form", except for a clause that an explicit `convert` over a slot read alone keeps from a swap in S3.
- For a `match` argument slot the reader SHALL decode all four nonempty
  UTF-8 fields under FR-488 "Reserved slot names". The writer uses canonical
  escapes. The reader accepts every spelling in that grammar and keeps the
  original node key and level for binding. A local binder outside the
  reserved grammar remains local. A free parameter that fails the slot
  grammar or the conjunct's ordered scope SHALL fail with `MalformedNode`
  at the claim if it passes strict admission.
- The reader SHALL resolve the written object in the model selected by the
  trace's quantifier. It SHALL use S3's operation lookup including inherited
  visibility, retain the declaring operation key and select the named
  parameter's data index and decodable type. The slot type SHALL be exactly
  `Option` of that type. The normal form SHALL retain the decoded written
  object, operation and parameter even for an inherited operation. A swap
  changes only the trace field. Decoding, lookup, comparisons, copies and
  normalization including swaps SHALL use the remaining work and storage
  budget and propagate the original stop.
- For each infinite-trace quantifier the reader SHALL resolve each fairness
  reference in its selected model and retain the first occurrence of each
  distinct constraint in written order. Both model-input reconstruction
  entries SHALL require exactly one operation of that name declared by the
  resolved owner itself. Inherited visibility alone SHALL fail with
  `PendingClauseForm::Build(PackageClauseRefusal::Shape)`. The reader SHALL
  bound traversal, comparisons and retained copies by the finite form limits.
  Identity SHALL sort each set separately, preserving quantifier order.
  A supplied swap class with unequal sets SHALL fail reconstruction with
  `Shape`. The aggregate claim SHALL retain empty fairness. This rule does
  not admit fairness on a bounded or projection-aligned clause, change HP-4
  classification or extend HP-5 parameter support.
- `CheckedHyperLetters::new`, `CheckedStepMatch::new` and
  `ProductClosureRequest` SHALL take the route's `ModelEvaluator` in place of
  a `CheckedPackage`, and SHALL read reference literals, component reads and
  atom slots from the rebuilt clause, never from a `CheckedGraph`.
- `ModelEvaluator::evaluate_hyper_holds` and `evaluate_step_predicate` SHALL
  be keyed by the clause's occurrence key and the atom index or the
  (`part`, conjunct index) pair. Both routes evaluate the atom or conjunct
  node's admitted reader projection, its slots bound to the slot nodes at
  their levels. Selection uses the complete clause occurrence and atom or
  conjunct index, never S3 arena position. Both run the same `fsl-eval`
  package expression evaluator under the same finite value-size and search
  limits ("Package forms of the source-checked evaluators"), so an atom or
  conjunct gives the same completed value, `Undefined`, non-resource refusal
  or search-bound outcome on both routes. Storage, deadline and cancellation
  outcomes are route-local.
- FR-163's checker SHALL rebuild the clause from the same view the item was
  analyzed through, recompute successors through that route's
  `ModelEvaluator`, and read nothing from the engine's search but the
  certificate. On the package route it reads no source.
- So a hyper item SHALL settle on the package route with the verdict,
  record, counterexample (every copy's trace, the exhausted witness set),
  copy-by-copy replay and certificate the source route gives for the same
  item (FR-850 "Equality with the source route"). The package route SHALL NOT
  settle a hyper item `unsupported`, or refuse it or its request
  `unsupported_construct`/`not-yet-implemented`, for any fact this section
  lists.

#### What changes on the source route

Reading the hyper form on the source route changes what that route's
hyper engines produce, and leaves S3 and S4 unchanged.

- Unchanged:
  - the emitted package bytes, every node key and the package identity;
  - every verdict and record;
  - every counterexample's traces;
  - FR-163's product-state counts and rule outcomes.
- Changed:
  - atom indices, which follow FR-532's atom index in place of S3's arena
    order;
  - the body automaton's state numbering, built from the package normal
    form;
  - the product-state keys that hold those automaton states;
  - the atom indices a refused or undefined letter names;
  - the bytes of a product-closure certificate.
- A fixture that pins any changed value is regenerated from the new form. A
  fixture that pins the old value is not kept beside it.

#### Refusals

- A `package` selection whose bytes the strict reader refuses, or whose
  directory holds no `identities.json`, refuses the whole request at the
  request stage (FR-850 "Admission"): category refusal, the reader's code,
  cause and pointer, `items` `[]`, `last_stage` `null`, exit `20`, and no
  engine runs and no source is compiled. This covers every `hyperproperty`
  node shape FSpec FR-402 "Reader order" refuses: for example, a
  `behaviours` node whose `body` binding references no
  `temporal`/`temporal_clause` node is refused `ill_typed`/
  `operator-ineligible` at that node, and a wrapper with a non-empty fairness
  argument `invalid_semantic_graph` at the argument. The reader also enforces
  FSpec FR-402 "Wrapper slot scope": one node per slot name, each at its
  position's level, and `over` referencing the first slot when the scope is
  non-empty. A duplicate or missing atom-slot level is refused
  `invalid_semantic_graph` at the offending slot's
  `/semantic_graph/nodes/{s}/body/members/1`. `hyper_clause_form` never sees
  such a node.
- An item whose occurrence `hyper_clause_form` finds no `claim`/
  `hyperproperty` node at, after `claim_name` returned it, is a view defect:
  the lookup returns `hyper-root-unresolved` at the triple (FR-488 "Outputs")
  and the item settles `failed` with that internal fault.
- The strict reader checks the `hyperproperty` aggregate's layout, its
  subjects and quantifier Groups, its body wrapper's kind, fairness and slot
  scope, but does not check every slot-name and model-read condition below. A
  `hyperproperty` node the reader admitted whose slot nodes do not read as
  FR-488 writes them is a writer defect, not an analysis outcome:
  `hyper_clause_form` refuses it `MalformedNode` with the node key of the
  `hyperproperty` node, and the item settles `failed` with that internal
  fault, never a verdict. The cases are:
  - an atom slot node (the wrapper's `over` or a free parameter of an atom
    term) whose `name` is not in the form `slot_s<esc(p)>_s<esc(t)>`, or
    decodes to a trace variable no quantifier Group declares or a parameter
    no `parameters` binding names;
  - a model read in an atom whose root slots name two trace variables;
  - a conjunct slot node whose `name` is in no step-label form of FR-488
    "Slot node names", or decodes to a trace variable no Group declares.
- A clause FR-173 places in HP-4 settles `unsupported` V-8
  `unsupported-requested-capability` at negotiation (FR-173) on both
  routes, because the classification reads the same form.

### Package form of an HP-1 model relation

This section governs the model claim of a `claim`/`step_relation` node
(FR-179), independently of the temporal `hyperproperty` form above. It adds
no temporal-hyper implementation. The relation's generated operation-contract
code claim (FR-180) is specified below under "Generated operation-contract
items owned by package forms".
The existing HP-1 engine and FR-163 independent checker retain
their traversal, tuple order and certificate rules.

**Declaration-order member contract.** The `claim`/`step_relation` body
SHALL admit an optional final binding `subject_declaration_order`, a Group
in source model declaration order whose entries use the existing
`subjects` production: `Binding(alias, Reference(model_root))`. This is an
ordered permutation of the existing subjects by `(alias, model_root)`
identity: every subject alias occurs exactly once, no unknown, missing or
duplicate alias is admitted, and every reference equals that alias's
existing `subjects` reference. Two distinct aliases MAY reference the same
`model_root`. The strict reader SHALL validate this production, its joins
and exact coverage and preserve the sequence without sorting; it SHALL
NOT infer declaration order from first execution use. FSL SHALL emit the
witness from `CheckedModelRelation::aliases()` while retaining the existing
first-use `subjects` and execution order. Absence SHALL remain globally
admissible for legacy four-member packages: only selection of an HP-1
package form SHALL return the separate typed relation-form selection
refusal `ModelRelationFormRefusal::MissingSubjectDeclarationOrder`, carrying
the selected package identity and the relation's node key. Its existing
catalog pair SHALL be `unknown_required_feature`/`unsupported-feature`,
with reason detail `missing-subject-declaration-order` and a node locus at
that key. This refusal SHALL NOT be an `UnsupportedView` or `ViewFailure`,
and SHALL NOT change FR-390's all-or-nothing view creation, reason inventory
or reason ordering: the view is already admitted, and this refusal selects
no HP-1 form from it. Analyze SHALL settle that item
`unsupported` with these diagnostics and structured package, node and
reason details through its existing `UnsupportedWithDetail` settlement,
before exploration and without source fallback; sibling item families SHALL
remain available. Present
malformed evidence SHALL be a strict-reader whole-package refusal with
code `invalid_semantic_graph` and no cause. With
`P = /semantic_graph/nodes/N/body/members/4`, a wrong final binding or its
name SHALL point to `P`, a non-Group value to `P/value`, a malformed entry
to `P/value/members/K`, a duplicate or unknown alias to that entry's
`name`, and a wrong alias/root join or reference to that entry's
`value/target`. The reader SHALL check supplied entries in sequence and
report the first offending entry; only after those checks SHALL a missing
alias point to `P/value/members/LEN`, where `LEN` is the supplied entry
count. This is the optional fifth member of the current four-binding
filament-contract-ir FR-351 body.
The FSL package form SHALL
consume the admitted witness as its alias and certificate order. Source
certificate order SHALL remain unchanged. Implementing this member
requires the corresponding Contract IR producer/reader contract and its
coherent dependency pin; its order SHALL NOT be reconstructed from facts
the legacy package does not carry.

- `AnalysisView::model_relation_form(occurrence)` SHALL return a typed
  `PackageModelRelationForm` from the occurrence's admitted
  `claim`/`step_relation` node. Both view implementations SHALL derive the
  form only from their admitted package. The form SHALL carry the claim
  occurrence, display name and source span when recorded, the Boolean
  body node, the model capability's requirement
  record, and the following facts of `step_relation_body()` and its
  referenced nodes:
  - the distinct used aliases in the package's model alias declaration
    order, resolved to their selected domain package identities;
  - execution variables in binding order, with their alias, operation
    anchor, parameter node identities and value types, effective pre- and
    postconditions, and each subject's invariant clauses;
  - each execution's receiver, optional result and operation-argument slots
    in FR-341 order, including each slot's level and value type, and each
    body model read's execution index and pre/post observation.
- The distinct alias order SHALL follow the package's model declaration
  order, rather than the `subjects` field's first-named order or the
  execution-binding order (FR-163). Two aliases selecting the same domain
  package SHALL remain distinct subjects. The form SHALL retain every
  execution binding, including two executions over the same alias.
- The package route SHALL resolve the item through `claim_name` and read
  its model relation form through `AnalysisView`. It SHALL build each
  subject from the selected package, the request's domain documents,
  initial snapshots and universes, using the existing package model input.
  It SHALL NOT construct a `CheckedPackage`, `CheckedGraph`, source body
  or source arena from the form. The source compiler may retain its checked
  relation for checking and emission; the engine and checker SHALL receive a
  common relation descriptor holding the form's execution and alias facts
  without requiring a source body.
- `ModelEvaluator` SHALL provide relation-tuple evaluation keyed by that
  claim occurrence, taking the labelled transitions and typed results,
  their pre/post object environments and the caller's finite execution limits. Both routes
  SHALL evaluate the admitted Boolean body
  through the existing package expression evaluator, binding receiver,
  result and argument slots to the same values, and routing model reads to
  the named execution's pre- or post-environment. Each tuple SHALL give
  equal Boolean value, undefined cause, non-resource refusal and deterministic
  value/search limit outcome on both routes. Storage, deadline and cancellation
  behavior is route-local; when a route stops, it preserves the stop cause.
  No missing result SHALL be fabricated.
- `ModelRelationCheckRequest`, relation counterexample replay and the
  HP-1 branch of `ProductClosureRequest` SHALL use the common relation
  descriptor and the route's evaluator. The engine SHALL use its existing
  FR-179 exploration and tuple enumeration. The checker SHALL use its
  existing FR-163 reconstruction from the original subjects and certificate,
  independently of the engine's retained graph. It SHALL evaluate every
  required tuple through that evaluator and apply FR-184's fresh checker
  tuple allowance. Neither pass SHALL substitute the other's search result.
- A package-route model relation SHALL settle with the source route's
  record, certificate or counterexample and reproduced replay for the same
  inputs and finite tuple-count bounds, including the next tuple position denied by the discrete stage count.
  A source file's absence or contents SHALL have no effect on package-route
  analysis, replay or certificate checking. No fact above SHALL cause an
  `unsupported_construct`/`not-yet-implemented` refusal, except for legacy
  packages missing declaration-order evidence as specified above.
- Strict-reader refusals SHALL retain FR-850's whole-request admission
  behavior. If an admitted relation cannot be projected because its body
  slots lack a unique contiguous binding to the execution members, or a
  model read cannot be assigned to exactly one declared execution and
  pre/post observation, projection SHALL return `MalformedNode` naming
  the relation node; the item SHALL settle `failed` without a verdict.
  This is a writer defect, never a fabricated value or a successful proof.

### Generated operation-contract items owned by package forms

FSpec FR-825 defines generated operation-contract items owned by a
`claim`/`step_relation` node or a model-refinement `refinement` node as
obligations, not source requirement records. The producer SHALL NOT emit a
`requirement_items` row or `claim`/`operation_contract` record node for either
kind of generated item. Their item kind remains `operation-contract`.
Selecting a named refinement with the operation-contract kind selects every generated simulation item of that refinement, in ordinal order, on source and package routes alike.

- For a `claim`/`step_relation` whose every execution has an implementation
  binding, the package route SHALL resolve the generated code-claim item by
  the relation's claim occurrence and `operation-contract` kind, distinct
  from the relation's `temporal-satisfaction` model-claim item (FSpec
  FR-397). It SHALL obtain the relation's ordered executions and body,
  selected model subjects, declared invariants, effective operation
  preconditions, frames and postconditions, and abstraction bindings from
  the admitted package forms and their referenced package nodes. It SHALL
  preserve execution order and the owning occurrence when constructing the
  typed input to the shared contract checker. A relation with an unbound
  execution SHALL have no generated code-claim item.
- For a model-refinement `refinement` node, the package route SHALL resolve
  each generated simulation item of a proof-eligible refinement by the
  refinement occurrence and occurrence role `generated`: ordinal 0 selects
  the initial-state rule and ordinal `k + 1` selects the step row at position
  `k` (FSpec FR-375, FR-377 and FR-485). The input SHALL be read from the
  admitted refinement form and its selected concrete and abstract package
  subjects, including the selected mapping, concrete invariants and operation
  contract facts required by FR-485. For a refinement that is not
  proof-eligible because it has a hidden field, history field or `any` row,
  an `operation-contract` selection SHALL resolve at the refinement's
  `declaration` occurrence and SHALL return the typed not-step-simulatable
  result; it SHALL NOT add a `generated` occurrence or a StepSimulationRecord
  (FSpec FR-322-AC-91, FR-485-AC-14 and FR-146-AC-2).
- Both generated forms SHALL enter the same typed operation-contract
  selection and checker path used by source analysis; the route SHALL adapt
  the owner's typed package form, not decode a `requirement_items` row or
  operation-contract record node. The resulting item identity, inputs,
  verdict, counterexample or proof evidence, replay result and process exit
  SHALL equal source analysis for the same valid input and limits. The
  package route SHALL read no source file, source map or display name as a
  substitute for package identity and SHALL NOT fall back to source.
- A missing, malformed or unsupported owner fact SHALL produce the existing
  typed package refusal before the contract checker runs; it SHALL NOT become
  a runtime-invariant fault or be reported as a missing source requirement
  record. Sibling items whose package inputs are admitted SHALL remain
  available.

### A refused read of the compiled package

The source route reads the package it compiled through the same strict
reader as the package route, so a package the reader refuses is a typed
refusal of the run on both routes, never an internal failure of a later
step.

- While a `program` is selected, FSL SHALL read the compiled package's own
  S4 emission back through the strict reader (`read_evaluation_package`)
  once per run, before the subject binding is admitted and before any item
  is negotiated, and every item of the run SHALL read that one admitted
  read.
- When the strict reader refuses that read-back, the run's outcome SHALL be
  the reader's typed refusal and no item SHALL run: category the code's
  category (FR-285: `invalid_package`, `missing_import` and
  `ambiguous_declaration` are category refusal, exit `20`;
  `resource_exhausted`, a reached read ceiling, is category incomplete,
  exit `22`), one diagnostic whose `code` is the reader's code, whose
  `cause` is the reader's cause tag (`null` where the reader names none, as
  for a reached read ceiling) and whose `details` is `{"path": P}` with `P`
  the reader's RFC 6901 pointer when it names one, `items` `[]` and
  `last_stage` `S4` (FR-621 "Last stage"). The outcome SHALL NOT be
  `runtime_invariant` or exit `30`.
- The reader's refusal SHALL be coded as on the package route: a
  `missing-selection` refusal is `missing_import` and names the domain
  package identity the refused bytes hold at its pointer (in the
  diagnostic's message and the typed refusal's identity); an
  `ambiguous-name` refusal at a `/claim_names/` pointer is
  `ambiguous_declaration` ("Claim names"); every other refusal of the
  Contract IR reader is `invalid_package`, and a refusal FSL's v2 read view
  raises itself keeps its own code (`unknown_wire` for an unsupported
  version, `invalid_source_map`, a structural import refusal's library
  code).
- A package whose S4 emission does not complete has no read-back to refuse.
  Its items settle as they settle without an emission, and the run is not
  refused for it.
- A replay of an item's counterexample or evidence (FR-128, FR-170, FR-217)
  that reads the run's package bytes as a `ReplayPackage` (the emitted
  bytes on the source route, the selected bytes on the package route) SHALL
  bound that read by the run's `replay.input_bytes` (FR-255), and SHALL
  treat a refusal of that read as a replay refusal of that item alone: the
  item settles `inconclusive` with FR-281's cause `replay_refused` carrying
  the reader's catalog code (`stage_limit_exceeded`/`input-bytes-exceeded`
  naming `replay.input_bytes` (FR-255) for bytes above the replay read's
  byte ceiling, `resource_exhausted` for an allocation it cannot make,
  `invalid_package` otherwise), as FR-127's V-6 row for a replay refusal
  that is no internal fault states. This holds for the evidence replay of a
  proved state-graph item as for a counterexample replay: such an item
  settles `inconclusive`, `replay_refused`, never `proved`. The run's other
  items settle as they settle without it, and the run's category and exit
  follow its items (FR-621 "Categories and exit"); the run is not refused.
  The refusal SHALL NOT be written as the internal fault
  `analyze`/`package-emission` or `analyze`/`package-bytes`.
- Only a failed emission, at a replay, of a package the checker admitted
  SHALL be the internal fault `analyze`/`package-emission`; the item
  settles `failed` with it.

### Imported operation conditions

When expanding a model state or judging a candidate application, both
routes SHALL check the operation's own conditions from FR-103 alongside
the unit conditions. The package route SHALL use FR-105's admitted
`imported_operation` membership and checked bodies directly. Neither model
text nor a producer's verdict supplies a package evaluation. The evaluator
SHALL retain the operation declaration, kind and original list position of
the first false imported condition that decides the conjunction. An empty
result domain can reject a candidate without evaluating a postcondition.
Such a rejection SHALL NOT identify a false clause.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-940-AC-70 | TC-1231's Bytes and JsonObject literals, native equality and inequality, and Bytes length and concatenation emit and pass strict checked-package admission. Calls over the checked source and the admitted package return the same specified values for equal and unequal payloads, empty Bytes, proper-prefix Bytes, empty-side concatenation, JSON arrays and scalar roots, and literals carried through calls, fields and `let` bindings. The package route reads native typed literal forms, existing equality decisions and the original evaluator operations; it neither introduces another scalar representation nor changes ownership of typed refusals. | Test |
| FR-940-AC-1 | For FR-850-AC-1's Counter package, each `AnalysisView` accessor returns equal values over the `AdmittedPackageRead` of the compiled `CheckedPackage` and over the `BarePackage` of the `checked-package.json` of its handoff directory, written by a `native-compile/1` request carrying the `handoff` member (FR-665), with that directory's identity and equality rows attached; an analysis entry called with either value gives the same item records for `Bounded`, `BelowThree` and `AtMostTwo`. | Test (TC-2620) |
| FR-940-AC-2 | `AnalysisView` has no implementation outside `fsl_package` (a `compile_fail` doctest implementing it for a local type fails with `E0277`, and one passing a `CheckedPackage` where `&dyn AnalysisView` is expected fails the same way), and no public function of any FSL crate takes a `BarePackage` or a `CheckedPackageV2` and returns a `CheckedPackage` or a `CheckedGraph` (source scan of every function returning either type). | Inspection (TC-2620) |
| FR-940-AC-3 | `fsl analyze` with a `package` selection no longer refuses `package` as not implemented: FR-850-AC-1's request completes with FR-850's outcome, exit 0. | Test (TC-2620) |
| FR-940-AC-4 | Over source, the Counter request with the items `Bounded`, `AtMostTwo` and the `invariant` state clause `NotAboveThree` (`self.value <= 3`, FR-625-AC-4) settles `proved`, `refuted` with `replay.reproduced` `true`, and `proved` basis `exhaustive` respectively, and the store-buffering litmus claim over `SB` with `memory` `tso` settles `refuted` (FR-629-AC-1); no record of either request is `unsupported` and no diagnostic names a package fact. | Test (TC-2958) |
| FR-940-AC-5 | The `package` request over the handoff directory of AC-4's Counter unit, written by its compile request's `handoff` member, gives, for `NotAboveThree` and `AtMostTwo`, item records equal to the source route's, `AtMostTwo` with the same counterexample, replay target and `reproduced` `true`. | Test (TC-2958) |
| FR-940-AC-6 | For each item family whose evaluator FR-531's inventory lists as taking a source-checked value (the temporal clauses `Bounded` and `AtMostTwo`, the invariant `NotAboveThree`, the deadlock-freedom item and the `SB` litmus claim under `tso`), a `program` request and a `package` request over the handoff directory of the same compiled unit give equal item records, counterexamples and replays, and no package-route record is `unsupported`; a handoff directory whose `checked-package.json` the strict reader refuses, or that holds no `identities.json`, settles no item and compiles no source (FR-850-AC-3, FR-850-AC-6). | Test (TC-2958) |
| FR-940-AC-7 | For AC-4's Counter unit, `claim_name("NotAboveThree")`, `claim_name("Bounded")` and `claim_name("AtMostTwo")` return equal occurrences over the `AdmittedPackageRead` and over the `BarePackage` of its handoff directory, the first from a `claim_names` row and the others from `temporal_clause_names` rows; `claim_name("Missing")` returns `None` on both. | Test (TC-2967) |
| FR-940-AC-8 | AC-4's Counter unit declaring the temporal clause `Bounded` and the state-graph claim `possible Bounded` is refused `ambiguous_declaration`/`ambiguous-name` before any item is analyzed; with the claim named `ReachThree` both items settle with equal records over source and over the package, and that package with its `ReachThree` `claim_names` row renamed `Bounded` is refused `ambiguous_declaration`/`ambiguous-name` with no item settled (FSpec FR-322-AC-459). | Test (TC-2970) |
| FR-940-AC-9 | A unit declaring `probabilistic Stable ... { probability >= 0.5 [ holds(true) ] }` and `probabilistic Stable ... { probability >= 0.25 [ holds(true) ] }` is refused `ambiguous_declaration`/`ambiguous-name` at the second `Stable`, naming both; with the second named `Other` it checks, and its package carries one `claim_names` row per claim. The package of a unit whose operation has two postconditions `Q1` and `Q2` constraining one field (a derived conjunction, FR-105-AC-14) is admitted by the strict reader, and `claim_name("Q1")` returns `Q1`'s own node, never the derived node, over the source route and over the package. A step relation's package carries rows for its `declaration` and `claim` occurrences under one name and region, is admitted, and `claim_name` returns the `claim` occurrence. A hyper clause's package is admitted with its name on its `hyperproperty` node's `claim_names` row, and `claim_name` returns that node. | Test (TC-3015) |
| FR-940-AC-10 | AC-4's Counter unit declares `BelowThree` and then `AtMostTwo`, both `always holds(c.value <= 2)`, which share one `temporal_clause` node. `claim_name("BelowThree")` returns that node's `claim` occurrence 0 and `claim_name("AtMostTwo")` returns occurrence 1, over the `AdmittedPackageRead` and over the `BarePackage` of its handoff directory. Each equals the source checked clause's `claim` origin and its `temporal_clause_names` row. With the two declarations swapped in source, the ordinals swap. A `program` request and a `package` request with the items `[{"claim": "BelowThree"}, {"claim": "AtMostTwo"}]`, and with `[{"claim": "AtMostTwo"}]` alone, each negotiate every item and settle it `refuted`, with `replay.reproduced` `true`, at its own declaration's occurrence key. The item records, counterexamples and replays are equal across the two routes. No item settles `unsupported` or `invalid-request`. | Test (TC-3026) |
| FR-940-AC-11 | Over AC-4's Counter unit with the state-graph claims `possible ReachThree using v over (c: M::Counter) { c.value = 3 }`, `always possible Back ... { c.value = 0 }` written without `from`, `always possible FromOne ... from (c.value = 1) { c.value = 0 }` and `unique path Straight ... from (c.value = 0) to (c.value = 1)`, `BarePackage::state_graph_claim_form` of each claim's `claim_name` occurrence, rebuilt by `CheckedStateGraphClaim::of_package_form`, equals the source route's checked claim in name, span, `over`, form, capability, requirements and occurrence, `Back`'s `from` being the constant predicate; a `program` request and a `package` request over its handoff directory with those four items give equal item records, witnesses or counterexamples, replays and certificates, and no package-route record is `unsupported`; each predicate evaluated through the evaluator port under its FR-475 role, `from` or `target` (`Straight`'s end predicate under `target`), at each explored state gives the same value on both routes. | Test (TC-3034) |
| FR-940-AC-12 | AC-8's colliding source unit refuses at S3 with `ambiguous_declaration`/`ambiguous-name` at the second `Bounded`, naming both declarations, exit `20`, no item settled; AC-8's package with the `ReachThree` row renamed `Bounded` refuses the whole `package` request at the request stage, category refusal, `ambiguous_declaration`/`ambiguous-name` with `details.path` `/claim_names/{i}/name` of that row, `items` `[]`, `last_stage` `null`, exit `20`, and runs no engine. | Test (TC-3034) |
| FR-940-AC-13 | Over FR-531-AC-35's unit, `AdmittedPackageRead` and the `BarePackage` of its written bytes return equal requirement rows, shared path-condition frames and outermost-first record views for `f`, `f2`, `sq` and `g`; the rows equal `CheckedGraph::requirements()` position for position and neither view retains an expanded vector per record. For FR-961-AC-1's `Even` unit, package-route request items (claim, request index, kind, extent, result bound, path condition and candidates) equal the source route's and the linked engine settles each item with the same record; the guard `n >= 0 and n < 10` is present in the view. A test-only view that drops or changes the terminal frame or one frame's guard makes the source/package result comparison fail. | Test (TC-2620) |
| FR-940-AC-14 | For FR-1033-AC-1's `SB` unit and its handoff directory, the protocol clause the package route builds for `SB` from the admitted `protocol` nodes and `protocol_locations` rows equals S3's FR-218 checked clause in every member; the subject built on each route for `subject.protocol` with `roles` `w` and `c` bound to `test/litmus` binds `w` to `M::Cell` and `c` to `M::Core` with the same selection, the same `over` universe and the same resolved model of `SB::Both` (`Sc` with no `memory`, `Tso` with the `tso` entry); a `roles` entry for `w` naming a model the package does not select settles `declined` with `invalid_runtime_input`/`wrong-role-mapping` naming `w` on both routes. A test-only package whose `SB::Both` `parallel` node carries `memory` `tso` makes the package-built clause differ from the source clause, so the comparison can fail. | Test (TC-3050) |
| FR-940-AC-15 | For FR-397-AC-30's and FR-397-AC-31's bodies, the source form and package form of the expression evaluator, given the same inputs and value-size/search bounds, return equal values or typed outcomes. Storage, deadline and cancellation stops are route-local. Ordering comparisons preserve their source semantics and do not introduce an equality operation. | Test (TC-3077) |
| FR-940-AC-16 | Over AC-4's Counter unit with the hyper clauses `Equal` (`forall trace a of M forall trace b of M { always holds(c.value @ a <= 3 and c.value @ b <= 3) }`, universal, copy-swap symmetric), `Partner` (forall-exists equality), `CanReachThree` (single existential) and a projection-aligned clause with an `align skip` list and a `match` block holding one universal and one existential conjunct, `hyper_clause_form` of each clause's `claim_name` occurrence returns equal records over the `AdmittedPackageRead` and over the `BarePackage` of its handoff directory, and the clause `of_package_form` rebuilds equals S3's checked clause in name, span, profile, aliases, read object parameters, quantifier prefix with fairness sets, atom slots, conjunct count per part, `align skip`, form, copy-group classes and occurrence, and in formula arena, atom indices and copy generators after S3's atoms are renumbered by FR-532's atom index and only S3's formula `Holds` spans are canonicalized to the selected `claim_names` row's `declaration_region` span, preserving comparison of every semantic node kind, operator, level and operand structure; every `PackageHyperHolds.span` and rebuilt formula `Holds` span equals that declaration span; `condition` of every rebuilt atom is `None`. `Equal`'s rebuilt copy group is the class `[a, b]` with the generator `{first: 0, second: 1, atoms: [0]}` (FR-940 "The package normal form"), and that of a clause whose body is `always holds(c.value @ a <= 3)` alone is empty, on both routes. A test-only view that files the existential conjunct under `μ_U` makes the rebuilt clause differ from S3's, so the comparison can fail. | Test (TC-3126) |
| FR-940-AC-17 | A `program` request and a `package` request over the handoff directory of AC-16's unit, written by its compile request's `handoff` member, with the items `Equal`, `Partner`, `CanReachThree` and the projection-aligned clause, and the same items over the unit with `Equal`'s bound lowered to `c.value @ b <= 2` so it refutes: `Equal`, `Partner` and the projection-aligned clause give equal item records, counterexamples (one trace per copy; for `Partner` the exhausted witness set), copy-by-copy replays with `reproduced` `true` and product-closure certificates accepted by FR-163's checker; `Equal` settles `proved` with certification `certified` on both routes. `CanReachThree` is a single-existential HP-5 clause with object parameter `c: M::Counter`: the program route settles its item `proved`, while the package route settles `unsupported_construct`/`not-yet-implemented`, exit 21, with no record verdict and no instance, as FR-181-AC-10 requires. Each supported atom and conjunct gives the same value on both routes. | Test (TC-3127) |
| FR-940-AC-84 | Both views decode `arg_sa_sVault_sstep_si` and `arg_s_x61_sVault_sstep_si` alike. A broken escape on a free slot fails at the claim while a locally bound near miss remains ordinary. Repeated reads preserve binding and mixed conjuncts preserve their ranks in `μ_U` and `μ_E`. A foreign owner, absent parameter, wrong level or mismatched payload cannot supply a read. On symmetric traces the same-parameter equality admits a swap, a cross-parameter equality alone does not, and adding its mirror restores the swap. With two Bit inputs and output equal to the second, matching the second proves low equality while matching only the first refutes it. With source removed the Leaky Vault `Opaque` request matching `step.i` under weak reset fairness gives the same record, exhausted witness, reproduced replay and exit 10 as the source request. Reached value and storage bounds after earlier successful reads retain their setting, needed amount and cause. | Test |
| FR-940-AC-18 | AC-17's `package` request run after the unit's source file is overwritten with bytes that are not a native unit and the handoff directory's `sources/` is deleted settles `Equal` `proved` with the record of AC-17's source request; FR-163's checker run on that route accepts the certificate with no source present. | Test (TC-2958) |
| FR-940-AC-19 | Three test-only variants of AC-16's unit pass the strict reader and change `Equal` or the projection-aligned clause: `Equal`'s slot node `slot_sc_sb` is renamed `slot_sc_sz` (`z` is declared by no Group); `Equal`'s atom's `c.value` read is rewritten so its operand roots in both `slot_sc_sa` and `slot_sc_sb`; or a conjunct slot of the projection-aligned clause's `match` is renamed `opx_sa`. In each admitted variant, `Equal` (or the projection-aligned clause in the last) settles `failed` with `MalformedNode` naming its `hyperproperty` node key and no verdict, while a sibling `Partner` item settles as in AC-17. The unmodified projection-aligned clause has one atom slot and one conjunct slot at level 0, and its item settles as in AC-17, so a level rule that does not separate atom slots from conjunct slots fails. A separate variant writes `Equal`'s slot node `slot_sc_sb` at level 0 in place of level 1, leaving two atom slot nodes at level 0 and none at level 1. FSpec FR-402 "Reader order" Body step 3.5 refuses this package before `hyper_clause_form` or any item runs: the whole request refuses at the request stage with the reader's `invalid_semantic_graph`, no cause, at `/semantic_graph/nodes/{s}/body/members/1`, where `s` is `slot_sc_sb`'s graph index, `items` `[]`, `last_stage` `null`, exit `20`, compiling no source; no `Partner` item settles. A handoff directory whose package's `Equal` `body` binding references the atom's `expression` node, and one whose `quantifiers` Tuple is removed, each refuse the whole request at the request stage with the reader's code, cause and pointer (`ill_typed`/`operator-ineligible` at the `hyperproperty` node for the first), `items` `[]`, `last_stage` `null`, exit `20`, compiling no source. | Test (TC-3127) |
| FR-940-AC-20 | AC-4's Counter unit, extended with a record field `pos` and a sequence field `log` and with the function `f`, declares six two-trace universal clauses under the infinite-trace profile. The first three use only forms S3 normalizes through: `Called`, `always holds(f(c.value @ a) = f(c.value @ b))` (call); `Selected`, `always holds(c.pos.x @ a = c.pos.x @ b)` (field select); and `Indexed`, `always holds(c.log[0] @ a = c.log[0] @ b)` (index). Each has the copy-group class `[a, b]` in S3's record and in the clause rebuilt from the package. A `program` request and a `package` request with copy-swap `symmetry` settle each `proved` with basis `reduced`, certification `certified` and equal certificates. `LetBound`, `always holds((let v = c.value @ a in v <= 3) and (let w = c.value @ b in w <= 3))`, and `CaseBound`, the same body with each conjunct a `case` over a union field, have an empty copy group in S3's record and in the rebuilt clause, and settle `proved` with basis `exhaustive` on both routes. `Converted`, `always holds(convert(c.value @ a) = convert(c.value @ b))` with an explicit rational conversion, has an empty copy group in S3's record and the class `[a, b]` in the rebuilt clause, and settles `proved` with basis `reduced` and equal certificates on both routes. A test-only package normal form that treats `filament.op.function.call` as opaque gives `Called` an empty copy group, so the comparison can fail. | Test (TC-3126) |
| FR-940-AC-21 | The Counter unit, which selects the domain package `test/counter`, analyzed from source with a subject binding whose `packages` supply no document for `test/counter` and with no items, refuses the run with the strict reader's typed refusal before any item runs: code `missing_import`, cause `missing-selection`, the typed refusal's identity `test/counter`, `details.path` a pointer beginning `/semantic_graph/nodes/`, a message naming `test/counter`, category refusal, `items` `[]`, `last_stage` `S4`, exit `20`; the document is never `runtime_invariant` and never exit `30`. The same request with `test/counter` supplied is not refused and completes with category success, exit `0`. | Test (TC-2958) |
| FR-940-AC-22 | AC-4's Counter request over source with the items `Bounded` and `AtMostTwo`, run with `replay.input_bytes` set below the length of the package's emission (the up-front read-back is bounded by `i2.input_bytes` and admits the package), settles `AtMostTwo` `inconclusive` with cause `replay_refused` carrying `stage_limit_exceeded`/`input-bytes-exceeded` naming `replay.input_bytes`, never `refuted`, never `failed` with `analyze`/`package-emission`, and settles `Bounded` `proved` as without the setting; the document's category and exit follow its items (category inconclusive, never `internal-failure` or exit `30`), it carries both items, and it is not a whole-run refusal. The same `package` request over AC-4's handoff directory with the same `replay.input_bytes` settles `AtMostTwo` the same way, never `failed` with `analyze`/`package-bytes`. With the same setting, the state-graph claim `ReachThree` of FR-940-AC-11, whose witness replay reads the package the same way, settles `inconclusive`, cause `replay_refused` carrying the same code, never `proved`, on both routes. The source request with a test-only emitter that fails at the replay's emission, over the package the checker admitted, settles `AtMostTwo` `failed` with the internal fault `analyze`/`package-emission`. | Test (TC-2958) |
| FR-940-AC-23 | For FR-179-AC-1's secure-vault `Det`, `model_relation_form` returns equal facts over the `AdmittedPackageRead` and the `BarePackage` of its emission: claim occurrence, name, recorded span, model requirement, body, alias identities, execution order, operation anchors, receiver/result/argument slots and pre/post reads. A two-alias variant declares `A` before `B` but binds `B`'s execution first: both forms retain aliases `[A, B]` and execution order `[B, A]`; two aliases selecting the same domain document remain separate. A test-only projection that swaps an execution's pre/post read differs from the source tuple evaluation, so the comparison can fail. | Test |
| FR-940-AC-24 | Source and package requests for FR-179-AC-1's secure `Det` both settle `proved`, certification `certified`, with equal terminal records and HP-1 certificates accepted by FR-163's independent checker. FR-179-AC-2's nondeterministic variant gives equal violated tuple paths and reproduced replay; FR-179-AC-4's undefined body gives equal undefined cause and replay. The requests with `max_relation_tuples` 63 stop at count 64 with the same next tuple position denied by the discrete stage count; those with 64 complete; the depth-1 variant has equal bounded outcome. No package item is `unsupported` or `not-yet-implemented`. | Test |
| FR-940-AC-25 | AC-24's package requests still produce the same proved, refuted, undefined and tuple-count-stopped records after the source unit is overwritten with invalid bytes and the handoff's `sources/` is deleted. With no source present, FR-163's checker accepts the secure certificate, rejects a variant that omits a reachable state with a certificate rejection, refuses variants that omit an applicable edge or alter its typed result as certificate-request input mismatches without a certificate verdict or proof, and under tuple allowance 63 stops at count 64 identifying the next tuple position denied by the discrete stage count. Checking twice under 64 accepts twice, with fresh checker state. | Test |
| FR-940-AC-26 | Variants of AC-23's package with a duplicate or missing execution parameter level, an argument parameter with the wrong type, or an invalid step-relation body reference refuse the whole request before an engine runs, retaining the strict reader's code, cause and pointer. A test-only projection with a body model read that cannot be assigned to exactly one declared execution returns `MalformedNode` naming the relation node; its item has no verdict and a sibling valid item is unaffected. Neither case loads source or becomes a proved relation. | Test |
| FR-940-AC-27 | AC-23's two-alias package carries `subject_declaration_order` entries `[A, B]` joining the same alias/root pairs as its first-use `subjects` entries `[B, A]`. The strict reader admits that witness and preserves `[A, B]`. Repeated aliases, unknown aliases, omitted aliases and an alias joined to the other subject's root each refuse with the reader's code, cause and member pointer. Distinct aliases sharing one root remain admitted. Removing only the optional member leaves the legacy package admitted globally, but its HP-1 model item settles `unsupported` with `unknown_required_feature`/`unsupported-feature`, reason `missing-subject-declaration-order`, and the owning package and relation node before exploration, while a sibling state item runs normally and no source is read. | Test |
| FR-940-AC-28 | A unit with a source-owned operation-contract item is analyzed once from source and once from its emitted package. Both routes expose the same requirement row and typed record: claim occurrence and request index, `operation-contract` kind, extent, Boolean bound, invariant marker, operation anchor, model-object references and populations. The package route selects the same `ContractClaim`, uses the same subject and case limit, and settles an item record equal to the source route's with the same process exit. A valid emitted item never refuses with `requirement record has no package form`, is never dropped, and is never `unsupported` due to the record form. A malformed source-owned record is refused by admission with FR-825's exact code and pointer before any engine runs. Generated relation and refinement items are covered by FR-940-AC-53 and FR-940-AC-54 and have no requirement row or operation-contract record node. | Test (TC-2958) |
| FR-940-AC-29 | For FR-230-AC-63's selected model `Phase { Armed(Clock), Idle }`, with `Phase` reached by the checked package and `time` declared dense in `ms`, the source `program` route and the admitted `package` route resolve to the same `Armed` clock-place identity, supplied on the package route by the joined model-union row. The timed guard `present(self.p.Armed) and value(self.p.Armed) >= 1 ms` yields the same clock amount `1 ms` and data-presence predicate on both routes; the reset `self.p = Phase::Armed(0 ms)` yields the same reset place and exact amount `0 ms`. The package route does not settle `unsupported` for the `Clock` payload and does not create `Value::Clock`. | Test (TC-2958) |
| FR-940-AC-30 | A selected model declares `tuple Slot(Integer, Integer)` and `union Outcome { FromTuple(Slot), Empty }`, and the checked unit uses `Outcome` in an invariant and a state-graph claim that each reads a different `Slot` position through `FromTuple`. Its handoff carries one joined `model_tuples` row and one joined `model_unions` row. A source `program` request and a `package` request over that handoff settle both items with equal completed semantics, records, witnesses or counterexamples and replay data; deterministic value/search-limit outcomes also match by bound, needed amount and location. Neither package item refuses or settles `unsupported` because `Outcome`'s payload type is `Slot`. Removing `model_tuples` refuses package admission before any item runs and never falls back to the source declaration. | Test (TC-2958) |
| FR-940-AC-31 | A checked unit over AC-4's Counter model declares the source union `Reading { Raw(Integer), Wide(Int[0, 9]) }`, the invariant `ReadingInvariant` with `case Reading::Raw(self.value) { Raw(n): n <= 3; Wide(n): n = 0; }`, and the state-graph claim `ReadingReach` with `case Reading::Wide(c.value) { Raw(n): false; Wide(n): n = 3; }`. The source `program` route and a `package` request over the unit's handoff settle both items `proved` with equal item records and the same process exit; neither package item is `unsupported` because the claim contains a payload-bearing source-union case. | Test (TC-2958) |
| FR-940-AC-32 | A checked unit declares the source union `Shape { Empty, Circle(Boolean) }` and a pure function `isCircle(s: Shape): Boolean` whose `case` body returns the `Circle` Boolean payload or `false` for `Empty`. The source run-call and the admitted package run-call invoke `isCircle` once with `Circle(true)` and once with `Empty`; each returns `true` and `false` respectively with equal argument values and results. The package run-call does not settle `unsupported` for this union-typed parameter. | Test (TC-2958) |
| FR-940-AC-33 | For a unit with source-owned operation-contract items, the package route selects each item's provider from the admitted operation-contract requirement row (FR-825-AC-3) alone, found by the request index and the row key; the row's record identity is never recomputed from a graph traversal, and two requests that differ only in the order of their items select the same row for each item. Generated relation and refinement items select their typed inputs from their owning package forms as specified by FR-940-AC-53 and FR-940-AC-54, without a requirement row. | Test (TC-3216) |
| FR-940-AC-34 | For one holding item and one item violated by a case the engine finds, a `program` request and a `package` request over the handoff directory of the same compiled unit give equal verdicts, counterexample cases, replay targets and `reproduced` values under the same semantic and search bounds, and equal CLI exit codes; storage, deadline and cancellation stops are route-local. The package route builds its contract target from admitted node references and replays it from admitted package forms. | Test (TC-3216) |
| FR-940-AC-35 | An operation-contract item whose evaluation is undefined at a case settles `failed` on the package route with the source route's outcome, and a sibling item over the same package settles as it does without the undefined item. | Test (TC-3216) |
| FR-940-AC-36 | After the source file is overwritten with bytes that are not a native unit and the handoff `sources/` is deleted, the package request of AC-34 and AC-35 settles the same records: no source file is read and the source route is not a fallback. | Test (TC-3216) |
| FR-940-AC-37 | No operation-contract item settles `unsupported` or is refused `unsupported_construct`/`not-yet-implemented` on the package route for a contract evaluator the source route has, and no function of `fsl_replay`, `fsl_eval` or `fsl_analyze` on the contract path takes a `CheckedPackage` or `CheckedGraph` or builds one from admitted bytes (the AC-2 source scan covers each; FR-087 R-10). | Test (TC-3216) |
| FR-940-AC-38 | A requirement row the strict reader refuses, a test-only row whose operation anchor resolves to no admitted node, and a duplicated row each refuse the whole request with the reader's code, cause and pointer before an engine runs. | Test (TC-3216) |
| FR-940-AC-39 | For each case named in FR-195-AC-1/2, FR-198-AC-2, FR-199-AC-3/4, FR-186-AC-12/16, FR-1043-AC-1/4/5, FR-204-AC-2, FR-877-AC-1, FR-196-AC-5 and FR-1043-AC-11, paired `program` and `package` requests over that case's same checked unit exercise (a) `Reach` (`eventually`, `until`, `always`) and `ExpectedReward`; (b) unweighted and duration-weighted `LongRunFraction`; (c) bounded `steps`, reward `accumulate`, `elapsed`, weighted and unweighted fraction measures, quantile and mean-of-fraction; (d) timed `MeanTime` and elapsed quantile; or (e) an undefined bounded-form read or undefined fraction read, respectively. For every source-decided item the package request returns the same item record, exact certificate or replayed witness, and process exit; it never returns `unsupported`/`not-yet-implemented` for one of those source-decided items. | Test |
| FR-940-AC-40 | On the `Link` fixture, the `program` and `package` requests for the every-scheduler `TooLikely` claim `probability >= rational(99, 100) [eventually holds(m.delivered)]` under `fair weak M::Msg::send_a` produce equal complete outcome documents and equal exit codes; both settle the item `refuted`, exit `10`. | Test |
| FR-940-AC-41 | On the `Link` fixture, the `program` and `package` requests for the every-scheduler `TooLikely` claim `probability >= rational(99, 100) [eventually holds(m.delivered)]` under `fair strong M::Msg::send_a` produce equal complete outcome documents and equal exit codes; both settle the item `refuted`, exit `10`. | Test |
| FR-940-AC-42 | On the `Link` fixture, the `program` and `package` requests for the every-scheduler `TooLikely` claim `probability >= rational(99, 100) [eventually holds(m.delivered)]` under `fair weak each M::Msg::send_a` produce equal complete outcome documents and equal exit codes; both settle the item `refuted`, exit `10`. | Test |
| FR-940-AC-43 | On the `Link` fixture, the `program` and `package` requests for the every-scheduler `TooLikely` claim `probability >= rational(99, 100) [eventually holds(m.delivered)]` under `fair strong each M::Msg::send_a` produce equal complete outcome documents and equal exit codes; both settle the item `refuted`, exit `10`. | Test |
| FR-940-AC-44 | On the `Link` fixture, the `program` and `package` requests for `TooLikely` with `probability <= rational(98, 100) [eventually holds(m.delivered)]` under every scheduler with `fair weak M::Msg::send_a` produce equal complete outcome documents/stdout and process exits; both settle the item `refuted`, exit `10`, and the package-route replay has `reproduced` `true`. | Test |
| FR-940-AC-45 | For FR-630-AC-11's `CounterIdentity` request, the package request removes `request.program`, selects the handoff directory written by `native-compile/1` with that program and model, and runs after `unit.native` and the handoff `sources/` have been deleted. The package route exits 0 and its complete outcome document equals the source route's; its item remains `proved`, `certified`, backend `en-1`, never `unsupported`. | Test (TC-2958) |
| FR-940-AC-46 | With the `CounterIdentity` source request of FR-630-AC-11 and the same counter-step model/document, changing `request.items[0].temporal.item_kind` to `deadlock-freedom` leaves the source route's item with diagnostic cause `unknown-claim`; the item omits `certificate`, `counterexample` and `replay`, and exits 20. After compiling and removing `unit.native` and handoff `sources/`, the package route's complete outcome document and exit equal the source route's. | Test (TC-2958) |
| FR-940-AC-47 | With the `CounterIdentity` source request of FR-630-AC-11 and the same counter-step model/document, changing `request.items[0].temporal.item_kind` to `time-lock-freedom` leaves the source route's item with diagnostic cause `unknown-claim`; the item omits `certificate`, `counterexample` and `replay`, and exits 20. After compiling and removing `unit.native` and handoff `sources/`, the package route's complete outcome document and exit equal the source route's. | Test (TC-2958) |
| FR-940-AC-48 | With the `CounterIdentity` source request of FR-630-AC-11 and the same counter-step model/document, changing `request.items[0].temporal.item_kind` to `race-freedom` leaves the source route's item with diagnostic cause `unsupported-requested-capability`; the item omits `certificate`, `counterexample` and `replay`, and exits 21. After compiling and removing `unit.native` and handoff `sources/`, the package route's complete outcome document and exit equal the source route's. | Test (TC-2958) |
| FR-940-AC-49 | For the two-model unit with `terminal Done using v on V when { q(1 - self.l) = 0 }`, `terminal Stop using v on N when { true }`, both selected model identities distinct, both terminal states at `l = 1`, and `possible AlwaysTrue using v over (v: V::Vault) { true }`, the source route's state-graph outcome is `Witnessed` and the strict-read `package` route settles the item `proved`; swapping the `Done` and `Stop` model aliases preserves those respective outcomes. In each fixture the unknown declaration's predicate is undefined at its terminal state and the other declaration intends that state; the package route does not emit `undefined-evaluation`. | Test |
| FR-940-AC-50 | For the two-model unit with distinct selected model identities, `terminal Done using v on V when { b(self.l) = 0 }`, `function b using v(x: Integer): Int[0, 3] pure { x + 3 }`, initial `V` state `l = 0`, and `possible AlwaysTrue using v over (v: V::Vault) { true }`, the completed exploration retains two edges and reaches `l = 1`, where `b(1) = 4` is outside `Int[0, 3]`; that terminal node is not expanded and is the sole open node, at depth one, with cause `UndecidedSuccessor`. The source `StateGraphRun` and strict-read package `StateGraphRun` both return `WitnessedUnchecked { end: Completed, open: { UndecidedSuccessor } }` and retain exactly one explored witness with path `{ initial: 0, steps: [] }`. The package `analyze` item settles `inconclusive` with cause `well-definedness-unchecked` and sources `[Explored]`; its FR-169 V-6 record has method `explicit-state`, end `Completed`, limits `max_states = 10000000`, `max_transitions = 100000000`, `max_automaton_states = 1048576`, no `max_depth`, seed `0`, `witness_samples = 0`, and `walks_stopped = 0`. | Test |
| FR-940-AC-51 | For the two-model unit with `terminal Done using v on V when { b(self.l) = 0 }`, both selected model identities distinct, the `V` terminal state at `l = 1`, and `possible Never using v over (v: V::Vault) { false }`, the source route's state-graph outcome is `NoDecision { Completed, open: UndecidedSuccessor }` and the strict-read `package` route settles the item `inconclusive` with `undecided-successor`; the completed exploration retains the unknown terminal node as open. | Test |
| FR-940-AC-52 | For the two-model unit with `terminal Done using v on V when { q(1 - self.l) = 0 }` and `terminal Stop using v on N when { q(1 - self.l) = 0 }`, both selected model identities distinct, both terminal states at `l = 1`, and `possible Never using v over (v: V::Vault) { false }`, the source route's state-graph outcome is `Undefined` and the strict-read `package` route settles the item `refuted` with `undefined-evaluation`; the item has no witness. | Test |
| FR-940-AC-53 | For a relation whose executions all have implementation bindings, the `program` and strict-read `package` requests resolve the model-claim and generated code-claim with the relation's same `OccurrenceKey` and respective kinds `temporal-satisfaction` and `operation-contract`, which distinguish their obligation identities; the package code-claim input preserves execution order and uses the relation's admitted body, subjects, invariants, effective preconditions, frames, postconditions and abstraction bindings. Both routes settle equal operation-contract outcomes, evidence and process exits. The emitted package has no `requirement_items` row or `claim`/`operation_contract` node for the generated item. A relation with an unbound execution has no generated code-claim item. | Test |
| FR-940-AC-54 | For a valid model-refinement package, the initial-state operation-contract item resolves to the refinement's generated occurrence ordinal 0, and each step simulation item resolves to ordinal `k + 1` for step row `k`. The package route reads the refinement form and concrete/abstract subjects, settles the same results and evidence as source analysis, and uses no `requirement_items` row or `claim`/`operation_contract` node for those generated items. | Test |
| FR-940-AC-55 | Selecting `operation-contract` on a refinement with a hidden field, history field or `any` row resolves one item at that refinement's declaration occurrence. Source and package routes settle the item `unsupported` with reason `no-contract-level-reading`, run no check and record no counterexample, with equal results. The package retains only the declaration occurrence and emits no generated occurrence or FR-146 `StepSimulationRecord` for that refinement (FSpec FR-485-AC-14, FR-146-AC-2). | Test |
| FR-940-AC-56 | After the source file and package handoff `sources/` are removed, relation and refinement generated operation-contract package requests still settle with their source-route outcomes and process exits. Removing a required owner fact or presenting a malformed owner form yields a typed package refusal before the checker, never a source fallback or runtime-invariant fault. | Test |
| FR-940-AC-57 | For each ineligible refinement form in FR-940-AC-55 (hidden field, history field and `any` row), source and package selections resolve the same declaration occurrence and settle the same typed not-step-simulatable result, `unsupported` with reason `no-contract-level-reading`, without running a check or recording a counterexample; the package node has only its declaration occurrence and no StepSimulationRecord. | Test |
| FR-940-AC-58 | On FR-201's Link fixture with two sends, each scheduler's worst loss probability 1/5, an origin `eventually[0,2] holds(delivered)` document is accepted through source and package checker subjects at the hand value `1-(1/5)^2 = 24/25`; increasing every running horizon and its rank by one consistently in every key/row is rejected `Malformed` at `values` on both routes. FR-196-AC-5/TC-641's `always[0,3]` Coin deletion witness reproduces on both subjects at position 1 with mass 1/2 and the same pre-read monitor key; changing its first undefined position to 0 never reproduces. The admitted nested `eventually[0,100] always[0,10]` case retains horizon 110 and a hand value 1 on the deterministic phase-100-through-110 fixture. Temporal formula shapes outside the admitted bounded fragment and a missing or ambiguous profile retain typed pending refusals; the other source-decided claim forms named by AC-39 retain its package parity obligation. | Test |
| FR-940-AC-59 | A Counter unit declares an ordered enum and an invariant that reads `1 div self.value`, compiled through `native-compile/1` with `check_mode: kernel`. At the initial counter value 0, a package-only EN-1 invariant item is `refuted` with cause `undefined-evaluation`, reason division-by-zero and reproduced replay, while an independent enum-valued Boolean function validity item is `proved`. The request exits 10 after the source file and handoff sources are removed; neither item becomes `unsupported` or an internal failure, and the Kernel artifact is not rechecked under Linked mode. | Test (TC-2958) |
| FR-940-AC-60 | A checked unit declares the source tuple `Pair(Integer, Boolean)` and pure functions that construct `Pair(x, true)` and read positions 0 and 1. Calls over the checked source and the admitted handoff with `x = 1` return Integer 1 and Boolean true, respectively. Both reads use the admitted positional operation and original tuple identity; neither package call refuses the tuple projection. | Test (TC-2958) |
| FR-940-AC-61 | A genuine model fixture is prepared from checked source without a prebuilt owner and from its strictly admitted package. Each resulting runtime and reference catalog retains the same original normalized model payload, declaration-row and reverse-lookup pointers as its preparation owner. Scoped model systems reuse the corresponding selected owners; implicit source packages and checked clock declaration data remain available. Both routes preserve the ordinary positive state-graph, HP-1/refinement, probability and task results required by AC-11/17/18/23/24/39. A checked source unit with an available model item and an unrelated temporal declaration missing its clock selection still prepares the model item and its catalog without strict whole-package emission; the item retains its ordinary result, the temporal declaration retains its original typed refusal, and the full canonical identity graph retains its original node order under FR-621-AC-31. No owner is obtained through a dummy snapshot, repeated normalization, copied replacement rows or fabricated admission. | Test |
| FR-940-AC-62 | On checked-source and admitted-package model routes, a reference restored against its consuming runtime's observation succeeds only for the complete admitted declaration/universe/object triple. Controls reject a universe-permitted but absent key, an equal key belonging to another type or universe, an object present only in another state, and an observation produced by another runtime even when both systems share prepared owners and probability work. A later observation admits an object created after the initial state. An identity-only model codec still encodes references but restoration returns the typed missing-observation cause; malformed declaration/universe/identity, work/storage denial and original cancellation retain their existing typed causes and nested pointers. Explicit `over` population selection remains required, and a genuine direct-call environment with FR-098 unresolved references retains that policy. | Test |
| FR-940-AC-63 | A checked unit declares ordered enums `First { ZED, ALPHA, SHARED }` and `Second { SHARED, ALPHA }`. Source and admitted-package calls return `First::SHARED` and `Second::SHARED` with distinct member identities and ranks 2 and 0, respectively, and both routes decide `First::ZED < First::ALPHA` and `Second::SHARED < Second::ALPHA` true. Constructor and ordering calls return equal values. The checked call retains its actual root `Body { function: "pickFirst", index: 1 }` at the empty path in the Counter fixture; the byte call returns location `None` because its atomic enum-value body has no captured term row. Neither route's location is erased or fabricated to force equality. | Test (TC-2958) |
| FR-940-AC-64 | For a checked unit with a named component composition `Sys`, the explicit item `{"claim":"Sys","kind":"composition"}` on the `program` route and on a strict-read `package` handoff gives equal ordered item documents and process exits, including the composition's derived premise slots, assumptions and premise items. Without a registered composition provider, the composition settles `unsupported` on both routes; with the same provider that advertises `composition`, both routes dispatch the same typed request and settle with equal records from its validated answer. The package route keeps that result after the unit source and handoff `sources/` are removed. An explicit `Typo` composition selection settles `invalid-request`/`unknown-claim` on both routes, and a known non-composition selected with kind `composition` settles `invalid-request`/`inapplicable-kind`; in each request, sibling items retain their source-route results. | Test |
| FR-940-AC-65 | For every analysis family listed in Single front-end completion, the production paths for program and package selections reach the same implementation of item/default/generated-occurrence selection, negotiation, subject construction, evaluator selection and caller-limit application after their respective intakes. No checked-graph semantic builder remains reachable from those analysis paths. Source compilation, admitted representation readers and independent checkers remain separate; public checked-source entries used by analysis adapt to the shared admitted input. | Inspection |
| FR-940-AC-66 | On AC-61's graph-only-emission fixture, the shared program front end retains the available model item's ordinary result and the unrelated temporal declaration's original typed refusal. A migrated family uses genuinely admitted package facts for that model item; a retained identity graph alone is insufficient. A genuine strict read-back refusal instead stops the whole run with the original code, cause, pointer, category and S4 last stage, no items and the exit specified by A refused read of the compiled package. Neither case becomes a new unsupported result or an internal fault. | Test |
| FR-940-AC-67 | Through the shared front end, AC-61's source and admitted-package model cases retain their original prepared model, declaration, world, clock and reference owners. AC-63's enum constructor returns equal completed values without a fresh grant or repeated normalization. When a route reports cancellation, it preserves the original cause; cancellation observation may differ by route. | Test |
| FR-940-AC-68 | Through the shared front end, AC-63's checked enum call retains its genuine root Body location and the byte call with no captured term row retains None, with equal completed values and value-size/search-bound outcomes. Storage, deadline and cancellation stops are route-local. FR-531's consuming-use controls retain their exact selected occurrence and source region. Removing source files does not prevent an admitted package item from executing; unavailable source display text is not replaced by a fabricated span or another consuming occurrence. | Test |
| FR-940-AC-69 | In the shared front-end production call paths, replay and synthesis evidence checkers retain their FR-1051 boundary: shared admission and fact readers do not delegate the checker's verdict to the producer's analysis or candidate search. Removing source/package front-end duplication does not remove the independent check of the submitted witness or candidate. | Inspection |
| FR-940-AC-71 | `AnalysisView::value_function(name)` over the package of `function Small using v(n: Int[0, 9]): Boolean pure { n <= 9 }` returns `Small`'s function node and its `declaration` occurrence for `Small`, and none for a temporal clause name, a `claim_names` name or an unknown name; `fsl_analyze`'s `package_value_claim` resolves `Small` to the body root at its least `claim`/`declaration` occurrence, and `value()` (analyze) and `native-generate/1` return that same occurrence; a pure function whose result is not `Boolean` resolves to `NotAForm` on its `declaration` occurrence, and a `Boolean` function whose body carries no `claim`/`declaration` occurrence resolves to `Pending`. `ValueTarget::select_package` given the node `value_function` returned selects the function the by-name path selected. | Test |
| FR-940-AC-72 | For a universal hyper clause over the Counter model whose `holds` atom compares its object parameter with a fixed reference literal, checked-source and strict-read package analysis settle the same refuted item, counterexample and replay result. The package route reads the literal from the admitted hyper atom projection, authenticates its binding against the selected model subject and evaluates the atom using that binding. If the package projection is forged or stale, the item retains a typed projection or reference-admission refusal before state observation; it never becomes `unsupported`/`not-yet-implemented`. | Test |
| FR-940-AC-73 | For a unit declaring `record Resp { latency: Quantity<ms>; }` and `temporal P using w over (r: Resp) clock "plant-ms" on origin { always[0, 300000] (count over past[0 ms, 3 ms] <= 4) }`, and for the same clause with `quantile 0.95 of r.latency over past[0 ms, 300 s] <= 5 ms`, each under the timestamped-event profile and read from the strict-read package, the `package` analyze request over the duration-window aggregate returns the same item, result, exit, input identity and result identity as the `program` request, for the traces and thresholds named in FR-531-AC-81, AC-82 and AC-83. The package form carries the window bounds as quantities of the clause's clock unit; it never returns `Pending(aggregate)` for a `duration` window. | Test |
| FR-940-AC-74 | For temporal clauses whose authored fairness sets name protocol roots, attempt nodes, `parallel` branches or compensation templates ([FR-212](./FR-212-derive-scheduler-fairness-with-an-adversarial-opt-out.md)), strict-read package forms preserve those typed targets, their protocol identities, kind, granularity and first-occurrence order. The source `program` route and the `package` route over the same emitted bytes settle the same item document and process exit, including when the package route runs with the source files removed. Replacing a fairness member's `target.parallel` with an absent node while retaining its original dependencies refuses with `invalid_package` at that fairness node's `dependencies`, exit 20, before any item runs; package analysis does not fall back to source. | Test |
| FR-940-AC-75 | A selected model with one object carrying clock `x`, no operations, dense time in `ms`, and `terminal Done using v on M when { true }` admits through both the original prepared source input and the strict Bare package input with authentic identity and equality witnesses. The package input retains that object's declaration identity, clock place and terminal predicate, reaches terminal classification and identifies the state as intended, as the source input does. No `terminal-object-declarations` fault or source reconstruction occurs. | Test |
| FR-940-AC-76 | A release-backed dense RPC task with execution time 1 and deadline 2 settles schedulable on both the program and strict-read package routes; execution time 3 with deadline 1 instead reports the same missed deadline with reproduced replay. Both routes consume the same selected task model, admitted task rows, releases, period, deadline and WCET, and retain the original model owners. Two admitted claims whose rows reuse the same task-set display name retain each claim's own task premises and release/mode bindings; selecting one never reads the other's tasks. Removing source files preserves the package results. After the shared subject binding is admitted, a missing item-local runtime task selection, effect or population input retains its typed cause without preventing independent required or optional sibling settlements. A missing required population in the shared initial-state binding retains FR-281 and FR-624's whole-request incomplete outcome before items run; a malformed required package fact likewise retains strict admission's whole-request refusal. Exhausting the original task-product work allowance or cancellation stops with that same bound or cause. Neither route reconstructs source and an independent certificate check does not call the producer's plan builder. | Test |
| FR-940-AC-77 | A unit selects an imported model `M` and declares an unrelated source object `O` with an operation, random parameter and workload. Its valid imported-model probability claim and independent required and optional scalar siblings retain their ordinary results when the emitted package omits only the optional `operation_effects` member and source files are removed. The package remains strictly admitted. An item that requires the unavailable source-model operation instead retains the original `source-operation-effect-missing` cause, operation and consuming occurrence without preventing those independent sibling settlements. The source-model reader's direct missing-effect control retains the same typed fault; a malformed required package fact still refuses the whole request at strict admission. Model preparation uses the original cumulative allowance and cancellation, never an empty replacement effect, source reconstruction, repeated normalization or a fresh grant. | Test |
| FR-940-AC-78 | A dense model has `ts: Sequence<Timer>[0, 2]`, where `Timer` has `n: Integer[0, 3]` and clock `x`, and an operation whose frame names `ts`. Its precondition is `1 < size(self.ts)` and its postcondition is `size(self.ts) = 2 and self.ts[1].x = 0 ms`. Starting with two held records whose integer fields are 0 and 1 and advancing both clocks to 1, the source and strict-read package inputs retain the same two original clock-place identities and produce the same 16 canonical successor states, with clock amounts 1 and 0. Both clause evaluators borrow the selected model system's admitted dense data type environment; the source precondition does not lose the collection's record representation. The original checked body, locations, type identities, accounting and cancellation remain authoritative; neither route reconstructs source or supplies unchecked replacement types. | Test |
| FR-940-AC-79 | Over `ts: Sequence<Timer>[0, 3]`, three held records have integer data 0, 1 and 2 and their clocks have amounts 0, 0 and 2 ms. A read-only operation guarded by `exists(e in self.ts: e.x >= 1 ms)` has one enabled step; adding `e.n = 2` to the quantified body retains that step. The source and strict-read package inputs preserve the same original place identities, valuations and successor. The third held slot remains slot 2 even when its generated lexical binder has level 0, and an element data read selects that same held record. No reader infers a slot index from a binder name, lexical level, part order or an unrelated size comparison. | Test |
| FR-940-AC-80 | The admitted grouped guard for `forall(e in self.us: e.x < 5 ms or e.x > 7 ms)`, with valuation `[3 ms, 9 ms]`, reads both child alternatives. Direct dense package-table reconstruction returns `BareTimedModelFailure::GuardFamilies` carrying that guard's original node identity; its model-input caller returns `PendingPackageForm::Form { form: TimedGuardFamilies, node: <the same guard identity> }`, with form name `timed-guard-families`, no partial input and no truth verdict. A family-only outer part, a predicate-only child and a nested family retain this refusal and guard identity. A package without scoped families retains its prior direct dense reconstruction result. | Test |
| FR-940-AC-81 | A refinement of a model by the Handover protocol reads back from the checked package and reaches analysis. The concrete class catalog records the effective fields of the unit-declared Request and Grant records carried by its channels. | Test |
| FR-940-AC-82 | In ConfigVersion let X be weak whole-operation `step` and Y strong each `attemptUpdate`. For symmetric universal traces a and b of the same alias, S3 and the strict-read package preserve first occurrences and give (XYX,YX) and (YX,XY) equal identity prefixes and raw class [a,b]. EN-1 excludes the fair class and its generator and retains both for empty sets. (XY,X), (X,XY) and changing one Y to whole-operation give distinct prefixes and no swap. A stale supplied equal class fails with `Shape`. Substituting a foreign model operation or non-operation fails strict admission with `InvalidModelBinding/MalformedDeclaration` and a missing name with `MissingDeclaration/MissingName`, each at the group reference. An admitted inherited-only owner fails both model-input entries with `Build(Shape)`. With source removed a continuously enabled Vault reset constrains only its own variable, including HP-2, the universal side of HP-3 and supported HP-5. Replay rejects an unfair path. Fairness on an existential tail of HP-3, on a bounded clause or with alignment remains unsupported. | Test |
| FR-940-AC-83 | A package request names supported `Ready` followed by a `Flow` recording with a replicated role outside the recording reader's supported forms. The strict outcome reader accepts the unsupported document, exit 21, with diagnostic `unsupported_construct`/`not-yet-implemented`. The item names `Flow` at index 1, has an unsupported disposition and unavailable axes with no obligation verdicts. The refusal does not apply to `Ready`. | Test |
| FR-940-AC-85 | In TC-3310 both routes block the increment and reject the candidate for a false imported requires or ensures, identifying the same operation, kind and position 0 or 1 at evaluation. With both conditions true the increment advances and the candidate is accepted. With no possible result the candidate is rejected without a false clause. | Test |
| FR-940-AC-86 | In TC-3311 source and strictly admitted package evaluation yield the specified Text, conversion, collection and model results. Presence quantifiers preserve the checked place, receiver and selector set. Standalone clock collection size is separate (QSL-4833). Both routes check each linked population bound once in FR-380's ascending `DeclarationKey` order before charging, including skipped branches. The exact claim links a finite context bound under FR-380-AC-6 even without a walk. Both routes also check this bound. Imported selected-model guards and bodies use their admitted checker-authored term locations. Missing required locations refuse at strict package admission and name the selected function. Caller-funded projection of a Text capture preserves the original checked equality law and returns the first retention, work or cancellation cause without publishing a partial product. | Test |
| FR-940-AC-87 | For a package with unqualified state-clause `P` and a declaration `A::P`, the prepared `state_clause_declarations_in_model` entry point refuses `P` with typed `AmbiguousClaimName` instead of omitting it. If the caller cancellation was already requested before the call, the reader returns that cancellation as a preparation stop instead of the ambiguity refusal. | Test |

### Scoped guard families in direct dense reconstruction

The direct dense package-table reconstruction returns the package's complete
timed-model table, rather than a table for one selected subject. When an
admitted guard part carries FSpec FR-322's scoped `families`, this reconstruction
SHALL return the typed `BareTimedModelFailure::GuardFamilies` with that
`clock_guard`'s original node identity before constructing any dense tables.
Its model-input caller SHALL retain that identity in
`PendingPackageForm::Form` with `UnreadModelForm::TimedGuardFamilies`, whose
name is `timed-guard-families`. It SHALL return no partially reconstructed
input or truth verdict. A family-only outer part and a predicate-only child
receive this same construct-specific refusal. The prior source-decided
capabilities required by AC-39 remain required; this rule does not supply
source production or evaluation of scoped families.

## Dependencies

- FR-087 R-10: checked typestate is built only by S3 and S4.
- FR-531: the `BarePackage` entry and the table of facts read from bytes.
- FR-850: the analyze request's `package` selection and its admission.
- FR-281: the analysis engines.

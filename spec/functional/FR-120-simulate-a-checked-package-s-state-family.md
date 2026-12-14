---
id: FR-120
title: "Simulate a checked package's state family over its operation frames"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-003
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-101
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-056
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-103
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-104
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-106
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-107
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-114
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-115
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-215
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-230
    type: references
  - target: ix://agent-ix/filament-specification/FR-181
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-013
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-151
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-331
    type: depends_on
---
# FR-120: Simulate a checked package's state family over its operation frames

## Description

FSpec FR-181 is the normative source for finite simulation, and FSpec FR-013
for operation frames. FR-101 is FSL's engine for FR-181: canonical order,
the state key, the fixed-algorithm sampler, replay, findings and the stopped
outcomes, over any `TransitionSystem` (FR-101's trait, including its
`Expansion`, `ExpansionStop` and `Outcome::Stopped`). This requirement
supplies `ModelSystem`, the `TransitionSystem` for a checked package's state
family, which provides the three FR-181 parts that are model-level:

- the successor relation of FR-181's exploration contract: an operation
  applied to an argument vector from its finite parameter domains, enabled
  when its effective precondition is true, times every post-state within its
  frame (FR-013-AC-1) for which its postcondition holds;
- recording a successor that violates an invariant rather than pruning it
  (FR-181-AC-4, last clause), as FR-101 findings;
- performing none of the effects a model describes: effects appear only as
  typed trace data, and a request for evaluator I/O, mutation or an ambient
  store refuses with its source location (FR-181-AC-6).

The simulator runs over the S4 in-memory `CheckedPackage`
(`CheckedPackage::link`) and the domain package bytes FR-106 admission
reads. A unit whose S5 emission refuses today, such as one with `pre` or
`post` clauses (`Emit(UnlocatedOccurrence { role: Generated })`, pending
STD-111), is simulated through its S4 package.

Where FR-181 leaves a choice open, this requirement names FSL's choice and
says so.

## Use case

A verification operator has a domain package with operations and frames and
a `1-draft` unit with invariants and operation contracts (US-003). They
supply a few initial snapshots and a finite key set for each population,
then explore every reachable state or sample a seeded trace. The result
names each reachable state where an invariant is false or could not be
decided, keeps exploring from it, and shows each step's creations, deletions,
field changes and result as data. A run that could not decide a successor
set is incomplete, never exhaustive.

## Inputs

A `ModelSimulationRequest` (`fsl_eval::simulation::model`):

- `package: &CheckedPackage`, the S4 package;
- `packages`, FR-056's package input (domain packages by identity and version), and the `ModelNormalizationLimits` FR-106 admission takes;
- `snapshots`, an FR-106 snapshot provision, and `initial:
  Vec<DocumentRef>`, the initial states;
- `universes: Vec<PopulationUniverse>`: for each simulated population, its
  declaration key and its finite key set `keys: Vec<String>`;
- `ObservationLimits` (FR-106);
- `ExpansionLimits { max_candidates: u64 }`;
- the evaluation meter budget. Each clause evaluation gets a fresh `Meter`
  with that budget (FR-107), except for the cumulative `work_units`
  allowance of an EN-4 or EN-5 model-subject run below.

## Outputs

```rust
impl ModelSystem<'_> {
    pub fn new(request: ModelSimulationRequest<'_>) -> Result<Self, AdmissionFailure>;
    pub fn domains(&self) -> Vec<(NodeKey, ValueType)>;
}

pub fn explore_model(
    system: &ModelSystem<'_>,
    position_limit: u64,
    limits: Limits,
    poll: impl FnMut() -> bool,
) -> Result<Exploration<ModelFinding>, NotSimulated>;

pub fn sample_model(
    system: &ModelSystem<'_>,
    position_limit: u64,
    sampler: &DefinitionRef,
    seed: u64,
    trace: u64,
    max_steps: usize,
) -> Result<ModelTrace, ModelSampleError>;

pub enum ModelSampleError {
    NotSimulated(NotSimulated),
    Replay(ReplayError<ModelTransition>),
}

pub struct ModelTrace {
    pub trace: Trace<ModelTransition, ModelFinding>,
    pub effects: Vec<StepEffect>,
}
```

- `ModelSystem::new` returns the system or FR-106's `AdmissionFailure`
  (`Refused` or `Incomplete`, one record).
- `ModelSystem::over_model` builds the system of one model of a refinement
  unit (ADR-020 RM-1) and SHALL refuse a model that the unit does not select
  with `invalid_runtime_input`/`wrong-role-mapping`. A `ModelSystem` reports
  the model it is over, so a caller can check that it holds the system it
  meant to (FR-140).
- `explore_model` is FR-101's `explore_request` over the system, its
  `domains()` and the package's `TypeEnvironment`. `sample_model` is FR-101's
  `sample_request` over the same inputs, followed by `replay` of the sampled
  trace against the system, which yields one `StepEffect` per step.
  `ModelTrace.trace` holds FR-181's transition identities, state keys
  and findings; `ModelTrace.effects` holds the effects that replay derives.
  `sample_model` returns FR-101's `NotSimulated` as
  `ModelSampleError::NotSimulated`, and a trace that does not replay against
  the system that sampled it as `ModelSampleError::Replay`.

## Behavior

### Identities

The **declaration identity text** of a `DeclarationKey` is the RFC 8785 JCS
text of its existing `$defs.DeclarationKey` preimage (`fsl-semantics/src/
model/key.rs:84-124`, FSpec `model-complete.md` "Identity domains"):
`{"node":"<node>","package":"<package>"}`. It
names the package, so two domain packages with equal node identities give
different texts. This remains the internal text form for declaration
identities below, such as the `semantic` map's population keys, a record's
`name` and an anchor's handler name. A transition's internal
`ModelTransition.operation` also holds this text, but its wire spelling
follows FSpec FR-181: the operation's qualified-name string, namely the
declaration key's `node` URI. The package remains available in the admitted
model and is not embedded in that wire string.

### Initial states

`ModelSystem::new` checks `universes`, then admits each `initial` document
in the given order, and returns the first failure:

1. A universe population that is no population of the package refuses
   `invalid_runtime_input`/`wrong-role-mapping`. An empty key, which names
   no object (FR-035), refuses `invalid_runtime_input`/`invalid-value`. A
   key repeated within one universe refuses
   `invalid_runtime_input`/`conflicting-identity`.
2. Each initial document is a `filament.state.snapshot/v1` snapshot (FR-106
   "Document forms"), admitted by `StateModel::admit_initial` (see "Frame
   and observation seam"), which runs FR-106 check 1 (read), check 3, check
   4 (model), check 6 (populations and values), check 7 and check 8
   (closure), with these readings:
   - check 3: `observation` is `current` and `anchor.kind` is
     `initialization`. Another `observation` refuses `wrong_snapshot`/
     `wrong-observation`, and another anchor kind refuses `wrong_snapshot`/
     `wrong-anchor`. Treating an initial state as an initialization
     observation is FSL's choice: FSpec's state contract names
     initialization and handler anchors for invariants and leaves a
     simulator's initial state to the implementation.
   - check 7 applies to every population of the document. Each universe
     population is also required: a universe population the document omits
     returns `Incomplete` with `incomplete_population`/`incomplete-scope`,
     naming it.
3. An object whose key is not in its population's universe refuses
   `invalid_runtime_input`/`invalid-value`, naming the population and key.
   A population the document holds with no universe is an unbounded
   `Population(None)` domain in `domains()` (see "Bounds").

Equal initial states coalesce by key, as FR-101 admits them.

When a model-based-test or verification-plan step supplies no initial
snapshot, its initial-state domain is the set of complete states over the
subject's admitted population universes: each population contains exactly
the object keys in its supplied universe, and each object's fields range
over the domains in "Bounds". The domain is the product of those population
and field domains in the model transition system's canonical order. An
explicit universe snapshot supplies those universes; otherwise, the
admitted initial snapshots continue to supply them as before. A row supplies
a finite universe only when its population is present and `complete` is
`true`; an absent row or a row with `complete: false` leaves that population
without a finite universe. No object key or population universe is inferred or created. A population without an
admitted finite universe remains `Population(None)` and retains the
`NotSimulated::RequiresBound` outcome before any state is expanded.

`ModelSystem::new_for_initial_domain` admits that complete domain when the
request's initial-snapshot list is empty. The model-based-test entry uses
this constructor for an absent initial state. The ordinary constructors
retain their supplied initial-state lists, including an empty list, so the
other analysis and certificate routes retain their `NoInitialState` outcome.

### State, state key and anchor

A model state is one complete, closed population state: for each universe
population, its objects, each with its key, its most-specific type and a
value for each declared field, where every reference value names an object
of the state. It also carries its anchor, which its key omits.

The state key is FR-181's
`{"type":"simulation-state","semantic":…,"control":…,"queues":…,"roles":…,"observations":…,"bounds":…,"memory":…}`.
`control`, `queues`, `roles`, `observations`, `bounds` and `memory` are empty maps
(`{"type":"map","entries":[]}`), matching a state family whose only state is
its populations. FR-181 leaves a population state's typed canonical form to the
implementation, and FSL's `semantic` member is a map in FR-181's map form:

- key: each universe population's declaration identity text, as `text`;
- value: a map from each object's reference triple to a `record` whose
  `name` is the declaration identity text of the object's most-specific type
  and whose `fields` are its declared fields in declaration order, each
  encoded by its declared value type (FR-181 "Typed canonical form").

A state that lists relationship extents (a snapshot's `relationships`) adds one
more entry to `semantic`, so two states that differ only in their extents have
different keys (FR-120-AC-27):

- key: the text `relationships` (no population key is text of that form);
- value: a map from each listed relationship's declaration identity text, as
  `text`, to `{"complete":<boolean>,"instances":[…]}`, where `instances` holds
  one `{"source":<reference>,"target":<reference>}` per listed pair, ascending by
  the pair's RFC 8785 bytes. A pair listed twice is listed twice: admission keeps
  a repeated pair when neither end is `unique`, and the repeat is part of the
  state.

A relationship the state does not list has no entry; one listed with zero
instances has an entry with an empty `instances` array, so the two keys differ.
A state that lists no extents has no `relationships` entry.

A field declared `Option<T>` holds an option value, `{"type":"option","value":
<encoded>|null}`. A presence-optional (`?`) field that an object leaves absent
is the plain `null` of its `{name, value}` entry (FSpec FR-181 "Typed canonical
form"); a present one is its bare encoded value.

Every other value encodes in FR-181's typed canonical form, read from its
declared type:

- a decimal as `{"type":"decimal","coefficient":…,"scale":…}` with its
  retained coefficient and scale (FSpec FR-140);
- a quantity as the `rational` form of its exact magnitude with an added
  `"unit"` member, since an FSL quantity's magnitude is an exact rational
  (`filament-exact` `Quantity`);
- a UUID as `{"type":"uuid","value":…}` holding its K2 canonical payload,
  and a Timestamp as `{"type":"timestamp","nanoseconds":…}` holding its
  signed nanosecond count (FR-056, ADR-034);
- an enum value as `{"type":"enum","name":…,"member":…}`;
- a record value as `{"type":"record","name":…,"fields":[…]}`, one
  `{name, value}` entry per declared field in declaration order, with an
  absent `?` field `null`;
- a tuple value as `{"type":"tuple","name":…,"components":[…]}` in
  declaration order;
- a union value as `{"type":"union","name":…,"member":…,"components":[…]}`,
  an empty array for a nullary member.

In these forms `name` is the enum, record, tuple or union declaration's
declaration identity text (above) and `unit` is the declared quantity type's
`UnitId` text (FR-088), and `member` and a
field's `name` are the declared identifiers: the spellings FR-070 gives the
same values in a counterexample witness, so a value has one FR-181 text in
FSL wherever it appears. An object's `record` name stays the declaration
identity text of its most-specific type, as above.

Every element of a set or bag is written in FR-181's canonical element
encoding before the elements are ordered by their JCS bytes, recursively
through nested options, collections, records, tuples and unions: a decimal
takes its normalized coefficient and scale (FSpec FR-140), and every other
family, a quantity's exact rational included, keeps the form above. A value outside a set
or bag element keeps its retained form.

A state member that holds a population's objects is typed
`Set<Reference<T>>` and encodes as FR-181's `set` of reference triples. A
value of a population type itself, a population handle rather than its
objects, has no FR-181 form (FSpec FR-181: a type that is a population has
none). Encoding one, wherever it appears in a state key, a transition
identity or a step effect, SHALL refuse with the typed `EncodingRefusal`
naming the population-typed field, receiver, argument or result, never a
panic; FR-101 returns it as `NotSimulated::KeyEncoding` (`replay` as
`ReplayError::KeyEncoding`), `invalid_runtime_input`/`invalid-value`.

A reference encodes as FR-181's triple: `universe` is the population's
`UniverseId` as 64 lowercase hex digits, `object_type` the most-specific
type's `EffectiveId` as 64 lowercase hex digits, and `identity` the
lowercase hex of the key's UTF-8 bytes (`c1` is `6331`).

A state's anchor is FSL's choice: FSpec requires an exact named
initialization or handler observation for an invariant and leaves a
simulated state's anchor to the implementation. An initial state's anchor is its snapshot's
`{initialization, <name>}`. A reached state's anchor is
`{handler, <operation's declaration identity text>}` of a transition that
reached it. In exploration it is the transition that first reached the
state: FR-101's canonical breadth-first order decides which transition is
first, and the engine keeps the first-reached state for a key. In a sampled
trace, each step's state is anchored to that step's own transition. The anchor appears in each invariant
finding.

### Key and restoration allocation purpose

A purpose-aware native key entry SHALL require the caller to choose temporary
output or emitted output explicitly. Emitted output SHALL require the original
caller's result-admission callback; neither purpose nor callback has a default.
The entry SHALL use the original projection and canonical writer, preserving
key bytes, declaration authority, ordering and identity limits.

Physical permission SHALL retain the native reservation's full requested
capacity meaning. Choosing temporary output SHALL NOT disable an existing
General or probability-key working-capacity quota. An ordinary B6 caller may
lend FR-262's explicit no-quota native policy for physical allocation; that
policy adds no counter, debit, cancellation poll or allocator request of its
own. Native work and integer representation admission SHALL retain the actual
caller's live meter and existing policy, including any consumed prefix.

The original final output sink SHALL invoke emitted-result admission for each
actual ready byte chunk before appending it or growing its output, including
an append within spare capacity. The callback SHALL retain its caller's declared
units and charge point; no universal capacity-to-result tariff is implied.
Temporary ordering keys, projection arenas, native reader/writer scratch and
restoration's canonical-comparison bytes SHALL NOT invoke this callback.
Restoration SHALL choose temporary output explicitly for its comparison key
and borrow the same original meter. Retained replay cells keep their original
consuming caller's admission; temporary initialization does not make them results.

A latched caller admission denial or cancellation, or an already-produced native
physical allocation failure, SHALL preserve its original typed cause and
admitted prefix, with no published partial key; a later cancellation SHALL NOT
replace that cause. Native physical failure SHALL retain the original requested
size where its owner provides it, separately from denial, cancellation and
malformed input. Native malformed, limit and other non-admission outcomes,
including an unsupported projection latched by the writer, SHALL retain the original
post-action cancellation precedence. Successful native work SHALL retain that
same existing post-action cancellation boundary.

An invocation-local prepared key encoder MAY retain successfully admitted
immutable declaration or layout projections belonging to its fixed checked
model, typing and identity policy. It SHALL use the original native canonical
writer and caller admission for preparation, complete determining-key comparison,
lookup, handles, storage and actual emitted bytes. Prepared temporary fragments
SHALL NOT invoke final-result admission. Every key SHALL still project the current
state; equal key bytes SHALL NOT certify origin or COW custody. Preparation SHALL
be lazy where eager work would change a pre-key refusal. It SHALL publish no
partial cache entry on a native stop and SHALL NOT replace the caller meter,
identity limit, cancellation or post-action precedence.

### Frame and observation seam

`fsl_semantics::model::state` is the public layer-3 seam `ModelSystem`
calls. It reuses FR-106's model views, value reader and frame decision:

```rust
pub struct StateModel { /* FR-106's re-derived model views and the checked TypeEnvironment */ }

pub struct ModelState {
    pub populations: BTreeMap<DeclarationKey, BTreeMap<String, StateObject>>,
}

pub struct StateObject {
    pub type_identity: DeclarationKey,
    pub fields: BTreeMap<DeclarationKey, Value>,
}

impl StateModel {
    pub fn new(
        model_selections: &[DomainPackageRef],
        types: &TypeEnvironment,
        packages: &BTreeMap<DomainPackageIdentity, Vec<u8>>, // keyed by package identity (FR-056); code: CODE-LANE QSL-1260
        limits: ModelNormalizationLimits,
    ) -> Result<Self, AdmissionFailure>;
    pub fn admit_initial(
        &self,
        provision: &BTreeMap<DomainPackageIdentity, Vec<u8>>, // keyed by package identity (FR-056)
        selected: &DocumentRef,
        limits: ObservationLimits,
    ) -> Result<(ModelState, SelectedAnchor), AdmissionFailure>;
    pub fn observation(
        &self,
        state: &ModelState,
        identity: DocumentRef,
    ) -> Result<Observation, AdmissionFailure>;

    // Reads of the re-derived views `ModelSystem` needs; none decides a frame.
    pub fn populations(&self) -> Vec<StatePopulation>;
    pub fn type_identity(&self, key: &DeclarationKey) -> Option<EffectiveId>;
    pub fn type_key(&self, identity: EffectiveId) -> Option<&DeclarationKey>;
    pub fn is_abstract(&self, key: &DeclarationKey) -> bool;
    pub fn fields(&self, type_key: &DeclarationKey)
        -> Result<Option<Vec<StateField>>, AdmissionFailure>;
    pub fn object_reference(&self, type_key: &DeclarationKey, object: &str)
        -> Result<ObjectReference, AdmissionFailure>;
    pub fn population_index(&self, population: &DeclarationKey) -> Option<&ModelIndex>;
    pub fn ancestor_steps(&self) -> u64;
}

pub struct StatePopulation { pub key: DeclarationKey, pub member_types: Vec<DeclarationKey> }
pub struct StateField {
    pub key: DeclarationKey,       // the key a `StateObject` holds the value under
    pub name: String,
    pub value_type: ValueType,
    pub optional: bool,            // declared `?`: the object may leave it absent
}
```

`StateModel` decides no frame grant: `decide_frame` is the only decision
(ADR-016 FE-1), and `ModelSystem` learns which fields an application may write
by asking it about a state that changes that one field.

- **The frame decision.** `ModelSystem` decides whether a candidate stays
  inside its operation's frame by FR-106 check 11 over two in-memory states,
  with no `StateModel` method between: per population, in ascending
  population `DeclarationKey` order, it computes the created keys (the post
  state's keys absent from the pre state) and the deleted keys (the pre
  state's keys absent from the post state), builds the population's pre and
  post `FrameObject`s, and calls `population::decide_frame` (FR-154 "One
  decision"), the one frame decision that `enforce_frame` and FR-106's
  `observation::frame::enforce` also call. It passes those created and deleted
  keys as `FrameDecision.declared_created` and `declared_deleted`, the
  application's `OperationEffect`, the application's receiver as
  `FrameDecision.receiver` when the receiver lies in that population, and
  each reference argument of the application as a `(parameter name, object)`
  pair in `FrameDecision.arguments` when the object lies in it, so that a
  scoped `modifies` or `deletes` entry is decided as FR-154 states. The
  step's frame delta is the union over populations of the returned
  `FrameDelta`s (`created` and `deleted` identity sets). A refusal from
  `decide_frame` is check 11's first finding
  (`frame_violation`/`unauthorized-change`, or
  `population_delta_mismatch`/`delta-disagreement`), and its verdicts are the
  ones FR-115 reports.
- `observation` builds FR-106's `Observation` for a state: `identity` is the
  given `DocumentRef`; `environment` is the `ObjectEnvironment` of every
  object with every field value, built by FR-106's builder; `populations`
  maps each population to `true` (complete).
- A synthesized state's `DocumentRef` has labels `authority` `quire`,
  `identity` `filament.simulation.state/<n>`, `n` the decimal position of the
  state in the order the exploration first reached it; the state is addressed by that
  identity alone.
- `ModelSystem` builds each clause evaluation's `AdmittedObservations`
  directly, since its fields are public (`fsl-semantics/src/model/
  observation.rs:309-335`): `usage` is `AdmissionUsage::default()`; `clause`
  is the clause's node key; for an invariant, `current` is the state's
  observation; for a precondition, `pre` is the state's observation and
  `post` is none (FR-107 reads `pre` only); for a postcondition, `pre` is
  the state's and `post` the candidate's observation, `created` and
  `deleted` are the frame delta; `self_object` is the receiver, or
  the invariant's object; `parameters` are the arguments by declared name;
  `result` is the candidate result or none.

### Applications and transition identities

For each object `r` of a state and each operation name of `r`'s effective
view (FR-103, FR-081), the application's operation is the effective member
that name selects for `r`'s most-specific type. Its receiver is `r`, and its
arguments are one value per declared parameter, in declaration order, from the
parameter's domain. The receiver is not an argument.

The transition identity is FR-181's
`{"type":"transition","operation":"<qualified-name>","receiver":<encoded>,"arguments":[<encoded>, ...]}`,
and `<qualified-name>` is the operation declaration's `node` URI as a
non-empty JSON string. Written as bytes its keys are in JCS order:
`arguments`, `operation`, `receiver`, `type`. `ModelTransition` is the typed
form held by the engine: its `operation` is the declaration identity text,
its `receiver` is `Option<String>` and its `arguments` are a vector of
canonical text. Each text is the value's canonical JCS text. The writer maps
the operation's declaration identity text to its `node` URI for the wire; a
reader with the checked package resolves that URI back to the declaration
identity text before replay. The receiver, each argument, each `StepEffect`
value and each result encode by the same forms as a state field ("State,
state key and anchor"), so a transition over a decimal, quantity, UUID,
Timestamp, enum, record, tuple or union argument has an identity (ADR-016
ID-9). A model application always has a receiver; `receiver` is `None` only
for an operation FR-181 admits with none, and `Some("null")` is refused.

Every writer of a written transition (a `type: "transition"` value) SHALL
write `operation` as one non-empty string. For an admitted source operation,
the writer SHALL write the declaration key's `node` URI. For a name identity,
the writer SHALL write the name: the identity text `"tick"`, quotes included,
is written `tick`.

The rule covers temporal counterexample steps and identities, a task
transition's `release` and `source_transition`, certificate edges, templates and
verdicts, cause identities, the reference codec's transition encoder, the
scheduled identities of a probabilistic witness scheduler and the trace steps of
a simulation item. A name read from a published certificate therefore writes
back unchanged (FSpec FR-418 "Canonical bytes"). A reader with the checked
package resolves a qualified-name URI to its declaration key and restores the
internal declaration identity text before replay. Where the transition
identity is used as bytes, in keys, orderings and certificate policy choices,
those bytes are the FR-181 identity above and carry the qualified-name string.

The observed model step of a clause request, the reference codec's transition
restore, the temporal counterexample reader, the task-product and graph-evidence
readers, the replay, the certificate source-transition reader (certificate edges
and templates) and the source step of a native run result's model arm (FR-267)
SHALL each read the member by one rule:

- with the checked package, a qualified-name URI matching a source operation
  is resolved to that operation's declaration key and identity text;
- with the checked package, an `ix://` string that names no operation of the
  checked subject, or names operations of two packages, is refused;
- otherwise any other non-empty string, including one spelled `true`, `false`, `null`, as
  a number or as an array, is a name, and the identity text is that string's
  JCS text;
- the empty string, which is no name, and the identity text of the empty string
  (`""`, quotes included) are refused;
- any other member, an object among them, is refused.

A declaration identity text is not written on the wire. Resolving a URI
against the checked package therefore distinguishes an operation declaration
from a name and restores its exact package-qualified internal identity.

A reader that holds the checked package (the temporal counterexample reader, the
task-product reader, the graph-evidence reader, the replay and the reference
codec over a model) resolves the written node URI to the declaration identity
text and refuses a URI that names no operation of the checked subject. A reader
without a package (the certificate source-transition reader and the native run
result's model arm) reads the URI as a name. That is sound because certificate
comparisons go by wire spelling, so the URI and the declaration identity text of
one operation compare equal.

A value domain is: `Boolean`, `false` then `true`; `Int[lower, upper]`,
every integer in the range; `Option<T>`, absent then each value of `T`;
`Reference<T>`, each object of the state, or of the post-state for a field
or result, whose most-specific type conforms to `T`; a sequence with a
declared maximum `N`, every sequence of length 0 to `N` over its element
domain. The rules below add the enum, model-variant union, record, tuple,
set, bag and sequence of a finite or clock element to that list;
FR-120-AC-22 to FR-120-AC-26 specify them.

- An enum SHALL be a finite domain, each member in declaration order, as a
  bare operation parameter, result or granted field and as a component.
- A union derived from a model variant type (FR-056) SHALL be a finite
  domain when each case's payload positions have finite domains by these
  rules. Each case contributes the product of its payload-position domains,
  with a nullary case contributing one value; cases are ordered by ascending
  UTF-8 bytes of case name, and the first payload position is most
  significant. A payload position whose type has no finite domain makes the
  union unbounded.
- A record or tuple whose non-clock components all have a finite value domain
  by these rules SHALL be a finite value domain: every value that gives each
  non-clock component a value of its domain, with the first declared component
  most significant and each component in its own domain order (ADR-027 ST-11's
  "finite record domain"; FR-215 states the same order for a record of finite
  fields). Its size SHALL be the
  product of its non-clock components' domain sizes.
- A record field declared presence-optional (`name?: T`) SHALL range over
  absent, then each value of `T`, as `Option<T>` does.
- A record or tuple with a clock-bearing record or tuple component SHALL take
  that component's non-clock domain by these rules.
- A component of type `Clock`, of an alias of `Clock` (FR-230 follows the alias
  chain), or of `Option<Clock>` or a `?` field of `Clock`, is a clock place
  (FR-230 "Clocks and resets"): it SHALL contribute no factor to the
  enumeration and SHALL NOT make the record or tuple unbounded. A record or
  tuple with no non-clock component SHALL have exactly one value.
- The explorer SHALL NOT enumerate or write a clock place as a value. A
  candidate keeps each clock place at its pre-state value unless the
  postcondition resets it as FR-230 "Records, tuples and unions" states
  (a clock the operation does not reset keeps its value; the snapshot carries
  no clock value).
- A record or tuple with any non-clock component whose type has no finite domain
  by these rules SHALL be an unbounded domain in `domains()`, and so SHALL a
  union derived from a model variant type with any payload position lacking a
  finite domain, a `Reference<Clock>` (data that names a clock place, not a clock
  place itself, so it is not covered by the clock-place rule), and every other
  type that this section's list does not name: `Integer` with no range, a
  collection with no declared maximum other than `Set<Clock>`, a `Map` or
  `OrderedSet` with no declared maximum, a decimal, a quantity, a UUID or a
  Timestamp, for example.
- A `Sequence<E>`, `Set<E>` or `Bag<E>` with a declared maximum `N` SHALL be a
  finite value domain when `E` is a finite value domain by these rules or is a
  clock place (`Clock`, an alias of `Clock`, or `Option<Clock>`). A record or
  tuple `E` with no non-clock component is finite by the record rule. Let `p`
  be the size of `E`'s non-clock domain: the product of the non-clock
  components' sizes for a record or tuple (1 when it has none), `E`'s own size
  otherwise, and 1 for a clock place, which adds no factor (`Option<Clock>`
  included: its presence adds none). The size SHALL be, over lengths `k` from 0
  to `N`:
  - `Sequence<E>`: the sum of `p^k`, which is `N + 1` when `p` is 1 and
    `(p^(N+1) - 1) / (p - 1)` otherwise;
  - `Set<E>`: the sum of C(`p`, `k`), the `k`-element subsets of the `p`
    values (so `Set<Clock>[0, N]`, `N` at least 1, has 2 values: empty and one
    element, as FR-230 records);
  - `Bag<E>`: the sum of C(`p + k - 1`, `k`), the multisets of size `k`
    (`N + 1` when `p` is 1).
- The values of a `Sequence<E>` SHALL be ordered by length first and, within a
  length, lexicographically with the first element most significant, each
  element in `E`'s own non-clock domain order. The values of a `Set<E>` or
  `Bag<E>` SHALL be ordered by element count first and, within a count,
  lexicographically over the elements in ascending `E` domain order, the
  smallest element most significant.
- The explorer SHALL NOT enumerate the clock slots of an element as values.
  For a `Sequence<E>`, a slot present in both the pre-state and the candidate
  (the same position) SHALL hold the pre-state value, or the reset FR-230's
  slot provenance (`Carried` or `Fresh`, FR-230 "Collection-valued writes")
  gives when the postcondition writes the collection. For a `Set<E>`, `Bag<E>` or
  `OrderedSet<E>`, a candidate element SHALL be matched to a pre-state element with
  equal non-clock components, one to one (a bag's equal elements are matched in
  ascending order); a matched element SHALL keep that pre-state element's clock
  values, or the provenance's reset when the postcondition writes the
  collection. An element or slot that the candidate adds, with no pre-state
  match (a sequence longer than the pre-state, an unmatched set or bag element),
  SHALL hold the `Fresh` reset value, each of its clock places at 0 in its
  declared unit. This creation value is this section's own rule: FR-230
  states provenance for a written collection and gives no value to a created
  clock.
- A `Map<K, V>` with a declared maximum `N` SHALL be a finite value domain when
  `K` and `V` are each a finite value domain by these rules and neither is, or
  has a component that is, a clock place. `K` is a scalar data type: FR-230
  refuses every other key type, a clock-bearing key included, at check, so no
  such `Map` reaches `domains()`. A clock-bearing value is unbounded here: FR-230
  selects a map's clock places by key, and the slot matching above matches by
  position or by equal non-clock components, never by key. Let `a` be the size of `K`'s domain
  and `b` the size of `V`'s. The size SHALL be the sum over entry counts `k`
  from 0 to `N` of C(`a`, `k`) * `b`^`k`: the `k`-element key subsets, each key
  holding any value of `V`. Terms with `k` greater than `a` are 0, so the sum
  stops at `a`. The values SHALL be ordered by entry count first, then by the
  entry keys in ascending `K` domain order (the smallest key most significant),
  then by the values lexicographically in that key order, each value in `V`'s
  domain order.
- An `OrderedSet<E>` with a declared maximum `N` SHALL be a finite value domain
  when `E` is a finite value domain by these rules or is a clock place (as for
  a `Set<E>`; FR-230 holds a pure-clock `OrderedSet` to at most one element, so
  `OrderedSet<Clock>` has the 2 values of `Set<Clock>`). An `OrderedSet` is insertion-ordered
  (first-occurrence order, ADR-012 and FR-106), so two values with the same
  elements in a different order are different values. With `p` the size of
  `E`'s domain, the size SHALL be the sum over lengths `k` from 0 to `N` of
  P(`p`, `k`) = `p`! / (`p` - `k`)!: the sequences of `k` distinct elements,
  where `p` is the size of `E`'s non-clock domain (1 for a clock place).
  Terms with `k` greater than `p` are 0. The values SHALL be ordered by length
  first and, within a length, lexicographically over the element order with the
  first element most significant, each element in `E`'s domain order.
  Clock slots are matched and created as for a `Set<E>` above: an element is
  matched to a pre-state element with equal non-clock components.
- A `Map`'s or `OrderedSet`'s size is computed without enumerating its values,
  and the sizes of the `Map` and `OrderedSet` rules are held in checked
  arithmetic: a size that does not fit counts as exceeding every limit. Their
  candidates are counted against `max_candidates` and a result domain of more
  than 65,536 values is refused, exactly as for a `Sequence`, `Set` or `Bag`
  (FR-120's "Bounds"; FR-120-AC-13), so a large domain stops the expansion
  with `resource_exhausted`/`insufficient-next-charge` and is never allocated.
- A `Set<Clock>` or `OrderedSet<Clock>` SHALL be a finite value domain of 2 values (empty, then the
  one element) with or without a declared maximum, as FR-230 records it as
  holding at most one element.
- Any other `Sequence<E>`, `Set<E>`, `Bag<E>`, `OrderedSet<E>` or `Map<K, V>`
  with no declared maximum, or whose element, key or value has a component with
  no finite domain (or, for `Map`, a clock place), SHALL be an
  unbounded domain, and `explore_model` and `sample_model` SHALL return
  `NotSimulated::RequiresBound` naming its node key.
- The tuple, presence-optional field, clock-place, enum-as-parameter and union
  rules above are this section's own; FR-215 states only the record of finite
  fields and its order.

Rationale. `Sequence<Timer>` and `Sequence<Clock>` with a declared maximum were
unbounded in the earlier reading of this section; the planner ruling on STD-508
withdraws that. The length-first order keeps the empty value first, as
`Option<T>` puts absent first, and reads the record rule over positions; FR-215
states an order only for a record of finite fields and takes a field's domain
from this section. `Reference<Clock>` is data and not a clock place, so it stays
unbounded. A map's entries are a set of distinct keys each with a value, which
gives C(`a`, `k`) * `b`^`k`; an ordered set is a sequence of distinct elements,
which gives P(`p`, `k`), so it differs from a `Set` by the order of the same
elements. A clock place inside a map stays unbounded because FR-230 selects
it by key, while the slot matching above matches by position (a sequence) or
by equal non-clock components (a set, bag or ordered set). An unbounded map is
refused only where a frame grants it. A map that no frame grants keeps its
snapshot entries, and its key places keep their clocks under FR-230's resets
by selection.

### Contract clauses

A `pre` or `post` clause applies to an application when it resolves to the
application's operation (FR-104) and `r`'s most-specific type conforms to
the clause's context type.

The effective precondition is `true` when no `pre` clause applies, and
otherwise is formed as FSpec FR-151's rule `filament.model.conformance.refinement/v1`
defines it (FSpec FR-151-AC-17 to AC-19, TC-196 D09 to D11): `own(m)` and
`eff(m)` are FSpec's, and a member's own clauses are conjoined in
ascending clause name (UTF-8 bytes) under FR-006's short-circuit, so an
undefined clause that sorts before a false one makes the precondition
undefined and the reverse order makes it `false`. The order does not depend on
source position, source unit or link order: a member's own clauses are
gathered from every source unit of the package (FR-480) and conjoined in
name order alone (FR-120-AC-15 for one unit, FR-120-AC-19 for D10's clauses
split across two units in both link orders, FR-120-AC-20 for D10's
`absent-key` form). The dispatch path conjoins the own
clauses through `view_clauses` (`dispatch_link.rs`) and disjoins the result
with the redefined member's through `effective_terms`
(`checked_dispatch.rs`). On the spine intake reads an operation's inline
`redefines` property as the key of the operation it redefines (FR-103-AC-10),
so a member that redefines another, or is redefined, has the redefinition
family's applicable clauses; a member in no family has its own.
The effective postcondition is the conjunction of the applicable `post`
clauses, and `true` when none applies.

A conjunction is evaluated through FR-107's `evaluate_clause_set`, over the
applicable clauses of one kind, with a fresh meter for each clause, subject
to the cumulative probabilistic-run allowance below, and each clause in
ascending name order (UTF-8 bytes):

- An `Incomplete` result stops the expansion with `resource_exhausted`/
  `insufficient-next-charge` at once: the successor set is not known. The stop
  names the limit `EvaluationMeter` whichever counter of the evaluation ran out,
  the counter limits of the exact kernel included (FR-149 relies on this
  label), and carries that counter: the `filament.value.accounting/v1` counter
  the `Incomplete` names as exhausted
  (`ExpansionLimit::EvaluationMeter { counter }`). A settlement reads it to
  name the counter's FR-255 accounting setting and the counter's configured
  bound in the meter budget (FR-192, FR-203); the stop carries no bound.
- A `CallFailure` stops the expansion with `runtime_invariant`/
  `established-invariant-broken` at once: the simulator built the
  observations itself, so a refused selection is a broken internal
  invariant.
- Otherwise, for a postcondition, the conjunction is `true` when every clause is
  `Completed(true)` and `false` when any clause is `Completed(false)`. When
  no clause is `Completed(false)` and one or more are `Undefined` or
  `Refused`, the conjunction is undecided, and the expanded state gains one
  `ModelFinding::ContractUndetermined { transition, candidate, clause,
  evaluation }` per such clause, in name order; `candidate` is the
  candidate's state key. The result depends only on the set of clause
  outcomes.

For the effective precondition the conjunction over one member's own
clauses is FSpec FR-151's: clauses in ascending name order, each evaluated
under FR-006's short-circuit, and evaluation stops at the first clause that is
not `Completed(true)`; the clauses after it are not evaluated or charged. A
`Completed(false)` clause makes the precondition `false`: the application is
not enabled and no finding is recorded. A clause that is `Undefined` or
`Refused` makes the precondition undecided: the application is not enabled
and the expanded state gains one `ModelFinding::ContractUndetermined
{ transition, candidate, clause, evaluation }` for that stopping clause, with
`candidate` none. An undefined clause that sorts before a false one therefore
gives the undecided outcome, and the reverse order gives `false`. For the
effective postcondition the conjunction keeps the outcome rule above and
depends only on the set of clause outcomes.

An application is enabled when its effective precondition is `true`.

### Post-states

The application's frame is its operation's frame as FR-114 binds it: the
operation's one `OperationEffect` (FR-103), the declaring type's frame for
an inherited operation. The request's only frame source is the checked
package (FR-115, FSpec FR-013-AC-3). Simulation reads every operation's
`OperationEffect` from the package, including one that no clause or attempt
names.

For an enabled application, the candidate post-states are every complete,
closed population state built from the state by:

- giving each field that `modifies` grants any value in its domain, on every
  object whose effective type has the field or reaches it through
  `redefines` (FR-013 Behavior), and keeping every other field of a
  surviving object;
- deleting any subset of the objects whose most-specific type conforms to a
  `deletes` entry;
- creating an object under any subset of each population's unused universe
  keys. Each created object has a non-abstract type that conforms to a
  `creates` entry and to a member type of the population, and any value in
  each field's domain.

Every reference of a candidate names an object of the candidate.

Each candidate goes through the frame decision ("The frame decision" above)
with the state as `pre` and the candidate as `post`. A candidate is within the
frame exactly when `decide_frame` returns a delta for every population, the
case FR-115 reports as `success`, and that delta is the step's `created` and `deleted`. The construction yields
only such candidates, so a finding from the check stops the expansion with
`runtime_invariant`/`established-invariant-broken`.

For an operation that declares a result, each candidate pairs with each
value of the result type's domain over the post-state, in ascending order of
the value's typed canonical JCS bytes; an operation with no result pairs
each candidate with none. A candidate is a successor when some pair's
effective postcondition is `true`, and the first such result is the
transition's result.

Candidates are generated lazily, one at a time in canonical order; no
expansion materializes its candidate set. Each expansion counts every
argument vector it forms, whether or not its precondition holds, every
candidate it generates, including one the frame check or closure rejects,
and every (candidate, result) pair it evaluates, over all its applications
(ADR-016 G-4). An operation that declares no result charges no pair: its candidates are the only count beyond its argument vectors. The count is one budget for the whole expansion. A pair is evaluated only when the pairs before it in canonical
order were not accepted, so an operation whose first pair is accepted counts
one pair however large its result domain is. A result domain is put in
canonical order before its pairs are read, which holds one position per
value; a domain of more than 65,536 values cannot be ordered and stops the
expansion the same way. When the count would exceed `max_candidates`, the expansion
stops with `resource_exhausted`/`insufficient-next-charge`, naming the limit
`MaxCandidates` and no counter.

**Cumulative probabilistic work.** For an EN-4 or EN-5 model-subject run,
the simulator SHALL charge one `work_units` unit for each argument vector,
candidate and evaluated (candidate, result) pair counted above, in addition
to the evaluation work already charged by the clauses. The run SHALL own
one `accounting.work_units` allowance shared by every expansion and every
clause evaluation, including claim predicates, across all its initial
states, bindings and statistical tests. Starting another expansion,
clause, sample or test SHALL NOT replenish that allowance. An individual
native analyze probability item is one run; a separate item starts a
separate allowance. The caller's configured accounting bound SHALL remain
the bound, with the published default of 1,000,000 when omitted
([FR-255](FR-255-name-the-setting-that-raises-a-reached-limit.md)). Other
accounting counters retain their existing scope and charge rules.

Before performing a candidate unit or clause work charge that would
exceed the cumulative allowance, the simulator SHALL stop with the
existing `EvaluationMeter` limit naming counter `work_units`; settlement
SHALL name `work_units`, the configured bound and
`accounting.work_units` under
[FR-192](FR-192-settle-a-statistical-result-on-the-measured-axis.md) or
[FR-203](FR-203-bound-an-exact-run-and-settle-its-verdict.md). Candidate
generation SHALL retain cancellation polling at its charge points. The
independent local `max_candidates` count above SHALL still reset per
expansion and stop with `MaxCandidates`, naming
`expansion.max_candidates`; it SHALL NOT supply a fresh cumulative work
allowance. If a candidate unit would exceed both bounds, the local
`MaxCandidates` check SHALL precede its cumulative work charge, so the
reported bound is deterministic. A cumulative stop SHALL NOT return a
partial successor set as a completed expansion.

**Directly solved assignments.** An operation that writes several fields
has a candidate set that is the product of their domains (two `Int[0, 99]`
fields give 10^4 candidates per application), though a postcondition such as
`self.a = pre(self.b)` allows exactly one value of `a`. The generator SHALL
solve an eligible assignment instead of enumerating the field's domain.
Eligibility is decided from the checked clauses alone and the solved value
is a deterministic function of the pre-state and the arguments, so every
generator reaches the same count for the same application. The rules below
keep every result the enumeration would give:

- *Eligible.* In a `post` clause `self.f` names the post-state, and
  `pre(self.g)` names the pre-state. An application is solved only when
  its frame has `modifies` entries and no `deletes` or `creates` entry (on
  a candidate whose receiver is deleted `self.f` has no post value, so an
  enumeration would record a `ContractUndetermined` finding there that a
  solver would not generate). An equation is a conjunct `self.f = e` (or the
  equation with its sides swapped) of an applicable `post` clause, where `f` is a field its frame `modifies` and whose type's `=` is
  decided by the canonical bytes of its value domain (every value domain
  of FR-120 "Bounds" except a clock-bearing one and a composite that holds a
  float leaf), or is a bare `Float32` or `Float64` (below), and
  `e` reads only `pre(...)` terms (a field read `pre(self.g)` or a dispatched
  query call on the pre-state, such as `pre(self.q())`), the operation's
  arguments and literals: not `self.g` outside `pre(...)`, not
  `result`, not another field's post value. A `post` clause that is a
  conjunction of top-level `and` operands is read conjunct by conjunct
  (FR-851 "Eligible conjuncts"), and a clause with no top-level `and` is
  one conjunct: each conjunct that is such an equation, or
  a boolean field literal `self.b` or `not self.b` (the equation
  `self.b = true` or `self.b = false`), solves its field and each FR-851 bound
  narrows its field, provided every conjunct before it in its clause is
  defined on every candidate (FR-851 "Defined prefix"); and every other conjunct, an equation or bound
  outside its clause's defined prefix included, is kept and evaluated on each
  generated candidate, so it never makes the application ineligible. No two
  equations may assign the same field: two such equations make the
  application ineligible. An operation whose clauses name
  `result` makes the application ineligible; it is enumerated as before. A field no clause assigns keeps its enumerated
  domain.
- *Value.* The generator evaluates `e` once per application through
  `evaluate_clause`, on the model's evaluation meter when the request shares
  one across the plan (the evaluation's work is charged to it, exactly as an
  enumerated clause's is) and on a fresh meter otherwise. Only `Completed(v)`
  solves the assignment. A `Refused` decimal-out-of-domain outcome (`e`'s value
  cannot be formed in a decimal field's type) means no value of `f`'s domain
  equals `e`: the application has no successor and no finding, as for an
  integer `v` outside the domain. Any other outcome (`Undefined`, another
  `Refused`, `Incomplete`) falls back to enumeration for that application, so
  its findings and stops are the enumeration's. A candidate is kept exactly when FSL `=` holds between its
  `f` and `v`. When no value of `f`'s domain equals `v` the solved
  candidate set is empty, which is also what the enumeration yields, since
  its postcondition is false on every candidate: the application has no
  successor and no finding.
- *Float fields.* A bare `Float32` or `Float64` field is solved by FSpec
  FR-148 `numericEqual`, which is not byte equality. The solved candidates of
  `f` are the bit patterns `numericEqual` to `v`: the bits of `v` when `v` is
  neither a zero nor a NaN, both zeros (`+0` then `-0`, ascending bits) when
  `v` is a zero, and none when `v` is a NaN, since `numericEqual` is false
  for a NaN operand. These are exactly the candidates the enumeration keeps,
  so a solved float assignment keeps no other candidate and never rounds or
  samples. A composite that holds a float leaf is enumerated.
- *What is counted.* A candidate is counted when the generator generates
  it. A solved assignment generates only the candidates whose `f` equals
  `v`, so the count is the number of enumeration candidates with `f` equal to
  `v`, one per combination of the other fields' values: the application
  counts the product of the unsolved fields' domains, and none when no value
  equals `v`. Each such candidate counts once, closure and frame rejection
  included, and each (candidate, result) pair counts as above. The
  candidates the enumeration would have generated and the solved assignment
  skips are not counted. This is the one rule for every generator, so the
  count of an application is a function of the model, the state and the
  request alone. It covers every expansion that generates candidates under
  the subject's `max_candidates` through `ModelSystem`: FR-120's own,
  and the explorers of FR-126 and FR-142 that call it. It does not change the
  hidden-field candidates of FR-141 (FSpec FR-378), the FR-220 access
  candidates or the SMT encoding's `smt_encoding.max_candidates` (FR-315),
  each of which keeps its own rule.
- *Invariant.* For an eligible application the generator produces the same
  successor set as the enumeration, in the same candidate order (the
  skipped candidates are the ones whose postcondition is false, and the
  rest keep their relative order in the enumeration's order of "Post-states"
  and "Bounds"), with the same transition identities, `StepEffect`s and
  results, and records the same findings and the same `ExpansionStop` as
  the enumeration, whenever the run reaches no limit. The charges this
  requirement and FR-851 define, `max_candidates` counts and evaluation
  meter charges alike, are normative and are counted on the solved or
  narrowed generation: a skipped candidate charges nothing, and a limit
  outcome (`MaxCandidates`, or `EvaluationMeter` with its counter) is
  defined against that charge model, not against unsolved enumeration's
  work. Exactness covers every result that is not a limit stop. The
  order of exploration is still FR-101's, by state-key bytes, not the
  candidate order. A run the enumeration completes under `max_candidates`
  completes under it with a solved assignment and returns the same
  `Exploration`; a run that the enumeration stops under `max_candidates`
  only because of candidates the solved assignment skips completes.

### Invariants

Every expansion evaluates each invariant clause of the package, in
ascending name order, for each object of the state whose most-specific type
conforms to the clause's context type, in ascending reference-key order.
Each evaluation goes through `evaluate_clause`, over the state's `current`
observation, with a fresh meter. The expanded state gains:

- `ModelFinding::InvariantViolated { clause, self_object, anchor }` for
  `Completed(false)`;
- `ModelFinding::InvariantUndetermined { clause, self_object, anchor,
  evaluation }` for `Undefined`, `Refused` or `Incomplete`.

A `CallFailure` stops the expansion with `runtime_invariant`/
`established-invariant-broken`. An invariant finding keeps the state and its
successors: the state stays in the explored set, is expanded, and its
successors are explored (FR-181-AC-4). A state's invariant findings come
before its contract findings; contract findings are in ascending
transition-identity bytes, then candidate state-key bytes (none first), then
clause name. FR-101 records findings for expanded states, and a stopped
expansion's `ExpansionStop` carries its cause alone (FR-101 "Findings and stopped
expansions").

### Bounds

`ModelSystem::domains()` lists, for FR-101's requires-bound check, one root
per:

- operation parameter, typed by its declared type;
- operation result, typed by its declared type;
- field that a `modifies` entry grants, and field of every creatable type,
  typed by its declared type;
- population the initial states hold, as `ValueType::Population(Some(n))`
  with `n` its universe's length (FR-104's `Cardinality` bound), or
  `Population(None)` when it has no universe.

Each root is named by a structural checked-package node key `{package, path,
ordinal}`, as FSpec FR-331 "Model member domain keys" defines: a field, an
operation parameter or an operation result is keyed under the model
declaration node of the type that declares it, with path `[0, f, ...]` for a
field, `[1, o, p, ...]` for a parameter and `[2, o, ...]` for a result; a
population is named by its `relation`/`population` node (FSpec FR-201
`PopulationId`). A root that `classify_extent` finds unbounded makes
`explore_model` and `sample_model` return `NotSimulated::RequiresBound`
naming it, before any state is expanded. A root that a model-based test request bounds,
by the size-bounded domain of `max_value_bits` for a root with no finite
bound or by the indexed declared domain for a declared-finite root this
section does not enumerate (FR-752, FSpec FR-190 "Value domains"), is
bounded for that request, and its candidates range over that domain; every
other caller still receives `RequiresBound` for it. A clock-bearing root
this section lists as unbounded (FR-120-AC-26, FR-120-AC-28) has no
size-bounded domain and keeps `RequiresBound` under such a request too.

### Effects as data

The simulator's inputs are its request's in-memory values and its outputs
are its return values; `successors` takes the state by shared reference and
returns new states, so every input keeps its value.
The effects a model describes are its operations' frames, and each appears
only as data: a `StepEffect` holds the step's `created` and `deleted` object
references and its `changed` entries `{object, field, pre, post}`, objects
in ascending reference-key order and fields in declaration order, each value
in FR-181's typed canonical form, and the transition's result or none.

Every simulator input is data. The complete-V1 grammar FSL parses has
declaration and expression forms only, and FR-107's evaluator takes the
package, the observations and the meter as its whole input.
The forms that read ambient state outside their anchor refuse at S3, each at
its own source location, before a `CheckedPackage` exists (FSpec
`shared-grammar.md`: "`self`, `result` and `pre(...)` are caller-side anchor
operations, unavailable as implicit ambient state"):

- `self` outside a state clause: `missing_declaration`/`missing-name` at the
  `self` (FR-104; `self_reference`, `fsl-semantics/src/check/
  check.rs:1667-1673`, refuses at the `self` node's location);
- `result` outside a `post` clause of an operation with a result:
  `wrong_snapshot`/`wrong-anchor` at the `result` (FR-104);
- `pre(e)` outside a `post` clause: `wrong_snapshot`/`forbidden-pre-read` at
  the `pre` (FR-104);
- `reaches` outside a state clause: `ill_typed`/`operator-ineligible` at the
  `reaches` (FR-104).

Every code and cause above is in FSpec `native-diagnostics.md`.

## Acceptance Criteria

The fixture domain package `test/counters` declares object type
`test/counters/Counter` with fields `value: Int[0, 2]`, `label: Int[0, 1]`,
`next: Option<Reference<Counter>>` and `tag: Integer?` and `id: Integer` (unbounded
fields no frame grants; `tag` absent and `id` 0 in every state), and population
`test/counters/counters` of `Counter`. Its operations are listed per AC,
each with node `test/counters/Counter/<name>`. One further check adds `tag: Integer?` and `id: Integer` to `Counter`, fields no
frame grants and no finite domain covers. The initial state `s0` holds
`c1` (`value` 0, `label` 0, `next` absent), anchored `{initialization,
start}`, and the universe of `counters` is `[c1, c2]`, unless an AC says
otherwise. `v<n>` is `s0` with `c1.value` = n. `<op>` is the declaration
identity text of operation `op`.

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-120-AC-1 | With operation `increment()` (frame `modifies value`) and no clause, `s0` has three successors, `v0`, `v1` and `v2`, all with transition identity, as JCS bytes, `{"arguments":[],"operation":"{\"node\":\"test/counters/Counter/increment\",\"package\":\"test/counters\"}","receiver":<c1's reference>,"type":"transition"}`; `label` and `next` keep their values in each. Adding `post Inc on Counters::Counter::increment { self.value = pre(self.value) + 1 }` leaves one successor, `v1`. With `pre CanInc … { self.value < 2 }` and no `post` clause, `v0` and `v1` each have the three successors and `v2` has no `increment` successor. | Test (TC-471) |
| FR-120-AC-2 | With `setTo(n: Int[0, 2])` (frame `modifies value`, post `self.value = n`), `s0` has one successor per `n`, with `receiver` `<c1>` and arguments `[{"type":"integer","value":"0"}]` to `[{"type":"integer","value":"2"}]`. With `c2` added to `s0`, each receiver gives its own identity. With `pre A { self.value >= 1 }` and `pre B { self.value <= 1 }` on `setTo`, both must hold: it is enabled at `v1` and not at `v0` or `v2`. | Test (TC-471) |
| FR-120-AC-3 | With `spawn()` (frame `creates Counter`) and no clause, `s0` has 1 + 18 successors: `s0` itself, and `c2` created with each (`value`, `label`, `next`) in 3 × 2 × 3 (absent, `c1`, `c2`). With `remove()` (frame `deletes Counter`) over `c1` and `c2`, where `c1.next` names `c2`, each receiver's successors are the deletion sets {}, {`c1`} and {`c1`, `c2`}; deleting `c2` alone leaves `c1.next` dangling and is not a candidate. Each successor's delta is the one the frame decision returns. | Test (TC-471) |
| FR-120-AC-4 | `s0`'s state key has `semantic` equal to `{"type":"map","entries":[{"key":{"type":"text","value":"{\"node\":\"test/counters/counters\",\"package\":\"test/counters\"}"},"value":{"type":"map","entries":[{"key":{"type":"reference","universe":"<U>","object_type":"<E>","identity":"6331"},"value":{"type":"record","name":"{\"node\":\"test/counters/Counter\",\"package\":\"test/counters\"}","fields":[{"name":"value","value":{"type":"integer","value":"0"}},{"name":"label","value":{"type":"integer","value":"0"}},{"name":"next","value":null}]}}]}}]}`, where `<U>` and `<E>` are the universe and effective type of the `ObjectReference` that FR-106 admission gives `c1` in `s0`'s admitted `Observation` (`StateModel::admit_initial`, independent of the simulator's key encoding), each as 64 lowercase hex digits; `control`, `queues`, `roles`, `observations`, `bounds` and `memory` are `{"type":"map","entries":[]}`. `s0` with `c1.label` 1 has a different key. | Test (TC-471) |
| FR-120-AC-5 | With `increment`, `CanInc`, `Inc` and `invariant Small … at current { self.value < 2 }`, exploration is `Exhaustive` with 3 states, 2 transitions and depth 2, and `findings` holds exactly one entry: `v2`'s state key, depth 2, `InvariantViolated { Small, c1, {handler, <increment>} }`. Adding `reset()` (frame `modifies value`, post `self.value = 0`) makes the run `Exhaustive` with 3 states and 5 transitions, including `v2 → v0`: the violating state is expanded. `s0`'s findings, when any, carry anchor `{initialization, start}`. | Test (TC-472) |
| FR-120-AC-6 | With `increment`, `Small`, no `pre` or `post` clause and a meter budget of zero, exploration is `Exhaustive` with 3 states, and each state has `InvariantUndetermined` for `Small` and `c1`, its evaluation `Incomplete` with `resource_exhausted`/`insufficient-next-charge`. With budget zero and `CanInc`, the run is `Outcome::Stopped` with cause `resource_exhausted`/`insufficient-next-charge`, frontier `[<s0>]`, category incomplete. With `max_candidates` 2 and `increment` with no clause, the run is `Stopped` with the same cause. | Test (TC-472) |
| FR-120-AC-7 | `ModelSystem::new` refuses an initial snapshot with `observation` `pre` (`wrong_snapshot`/`wrong-observation`), one anchored `{handler, validate}` (`wrong_snapshot`/`wrong-anchor`), one whose anchor kind is `other` (`invalid_runtime_input`/`wrong-value-kind` with field `anchor`, refused by FR-106's document reader, `fsl-semantics/src/model/observation/document.rs:525-528`, before check 3), and one holding `c3` (`invalid_runtime_input`/`invalid-value`); a universe listing `c1` twice refuses `invalid_runtime_input`/`conflicting-identity`; a universe for a population the package does not declare refuses `invalid_runtime_input`/`wrong-role-mapping`; a universe population absent from the snapshot returns `Incomplete` with `incomplete_population`/`incomplete-scope`. With no universe for `counters`, or with an operation parameter typed `Integer`, `explore_model` returns `NotSimulated::RequiresBound`, and `sample_model` `ModelSampleError::NotSimulated(RequiresBound)`, naming that root's node key and expand no state. | Test (TC-472) |
| FR-120-AC-8 | A `sample_model` trace (seed `424242`, trace `0`, `max_steps` 4) over the AC-5 package ends `NoSuccessors` at `v2`, records `Small`'s finding at step 2, and replays; the same trace with that finding removed refuses `ReplayError::FindingMismatch` at step 2. With budget zero and `CanInc`, the trace ends `StopReason::Stopped(resource_exhausted/insufficient-next-charge)` at step 0 and replays; replayed against the same package with the default budget it refuses `ReplayError::Stopped { step: 0, recorded: Some(…), replayed: None }`. Two runs with equal inputs give equal `Exploration`s and equal `ModelTrace`s. | Test (TC-472) |
| FR-120-AC-9 | Over the `test/orders` dispatch fixture (object type `A`, population `pop`, a query operation `ready(): Boolean` of `A` whose effective precondition is `false`, `guard` false): from `t1`, `pre Low { self.ready() }` on `ready` makes `ready` not enabled and records `ContractUndetermined { <ready identity>, none, Low, the family result Undefined with reason precondition-false }`; adding `pre Aaa { false }`, which sorts before `Low`, records no finding; `post LowPost { self.ready() }` on `ready` records the finding with `candidate` = `t1`'s state key and gives no successor. Not covered: the `test/tallies` package with `Tally`, its `Sequence<Int[0, 2]>[1, 1]` field and an empty-frame `touch()` (the `touch` operation and the post-`LowPost` case on it). | Test (TC-472) |
| FR-120-AC-10 | With `isZero(): Boolean` (empty frame, `post Z { result = (self.value = 0) }`), `v0` has one `isZero` successor, `v0`, whose step effect has result `{"type":"boolean","value":true}`, and `v1` has one, `v1`, with result `false`; the `isZero` result root is in `domains()`. | Test (TC-473) |
| FR-120-AC-11 | For `increment` (post `Inc`), `spawn` and `remove` over `s0` and state `w` = {`c1` (`value` 0), `c2` (`value` 0)}: the step `increment` from `v0` has effect `created: []`, `deleted: []`, `changed: [{object: c1, field: value, pre: {"type":"integer","value":"0"}, post: {"type":"integer","value":"1"}}]`, result none; `spawn` from `s0` to `s0` plus `c2` (`value` 1, `label` 0, `next` absent) has `created: [<c2>]` and `changed: []`; `remove` with receiver `c1` from `w` to {`c2`} has `deleted: [<c1>]`. Exploring the AC-5 package twice, the second time in a child process started in an empty temporary directory, gives equal `Exploration`s, and `s0`'s key bytes are equal before and after exploring. | Test (TC-473) |
| FR-120-AC-12 | A unit whose function body reads `self`, whose invariant reads `result`, whose invariant reads `pre(self.value)`, or whose function calls `reaches`, refuses at S3 with `missing_declaration`/`missing-name`, `wrong_snapshot`/`wrong-anchor`, `wrong_snapshot`/`forbidden-pre-read` or `ill_typed`/`operator-ineligible`, each at the source span of that form, and yields no `CheckedPackage` to simulate. | Test (TC-473) |
| FR-120-AC-13 | With `spawn()` over a population whose universe has 30 unused keys and each created object's fields ranging over `Int[0, 2]`, `Int[0, 1]` and `Option<Reference<Counter>>`, so the candidate product exceeds 10^9, and `max_candidates` 10, exploration returns `Outcome::Stopped` with `resource_exhausted`/`insufficient-next-charge` after generating at most 11 candidates, and does not allocate the product. | Test (TC-472) |
| FR-120-AC-14 | `ModelSystem::over_model` over a model identity that the refinement unit does not select (`example/not-selected`) refuses `invalid_runtime_input`/`wrong-role-mapping`; over each of the unit's two selected models it returns a system that reports that model. | Test (TC-1086) |
| FR-120-AC-15 | Over the `test/orders` fixture of AC-9 with two `pre` clauses on `ready`, one `false` and one undefined (`self.ready()`), the clauses are conjoined in ascending name under short-circuit whatever their source order: with the undefined clause sorting first (`Aaa` undefined, `Zzz` false, in either source order) the application is not enabled and exactly one `ContractUndetermined` is recorded for `Aaa`, the false clause not being reached; with the false clause sorting first (`Aaa` false, `Zzz` undefined) none is recorded. On the dispatch path (`view_clauses`), over `ConfigVersion::size` with the same two clauses, a call of `size` gives the result of the clause that sorts first (undefined for `other`'s precondition when the undefined clause sorts first, undefined for `size`'s own precondition when the false clause does), with equal outcome and charges in both source orders. | Test (TC-472) |
| FR-120-AC-16 | Over a model whose object type `Item` (population `items`, universe `{i1}`) declares the fields `id: UUID`, `at: Timestamp`, `price: Decimal[0, 1000; 0, 2; exact]`, `length: Quantity<metre>`, `color: Color` (enum `red`, `blue`), `tag: Tag` (record `Tag { sku: Integer, note?: Text[0, 8] }`), `pair: Pair` (tuple `Pair(Boolean, Integer)`) and `shape: Shape` (union with nullary member `none`), an initial state whose `i1` holds `00112233-4455-6677-8899-aabbccddeeff`, Timestamp `-1`, `1.50`, `1.50` metre, `red`, `Tag { sku: 7 }`, `Pair(true, -3)` and `none` is admitted, and its state key writes each field as the FSpec FR-181-AC-19 bytes of that family: `{"type":"uuid","value":"00112233-4455-6677-8899-aabbccddeeff"}`, `{"nanoseconds":"-1","type":"timestamp"}`, `{"coefficient":"150","scale":"2","type":"decimal"}`, and for `color`, `tag`, `pair` and `shape` FR-181-AC-19's enum, record, tuple and nullary-union bytes with each `name` the declaration's identity text; `length` writes `{"denominator":"2","numerator":"3","type":"rational","unit":"<u>"}`, `<u>` the `UnitId` text of `metre`. Exploration of an operation `setPrice(p: Decimal[0, 1000; 0, 2; exact])` from that state gives the transition argument for `1.50` as `{"coefficient":"150","scale":"2","type":"decimal"}` and a step effect whose `price` post value has the same bytes. No refusal is returned. | Test (TC-1195) |
| FR-120-AC-17 | Over AC-16's model with the universe `{i1, i2}` and the fields `prices: Set<Decimal[0, 1000; 0, 2; exact]>` and `times: Set<Timestamp>` added, a state holding `prices = {1.50}` and `times = {2, 10}` writes `prices` as `{"elements":[{"coefficient":"15","scale":"1","type":"decimal"}],"type":"set"}` while `price` keeps coefficient `150`, scale `2`, and writes `times` as `{"elements":[{"nanoseconds":"10","type":"timestamp"},{"nanoseconds":"2","type":"timestamp"}],"type":"set"}` (FSpec FR-181-AC-20). A field `members: Set<Reference<Item>>` holding the objects `i1` and `i2`, built in the order `i1, i2` and in the order `i2, i1`, gives two states with equal state keys, the set's reference triples ordered by their JCS bytes (FSpec FR-181-AC-21). | Test (TC-1195) |
| FR-120-AC-18 | A state key, transition identity or step effect that would hold a value of a population type refuses `EncodingRefusal` naming the population-typed field, receiver, argument or result: `explore_model` returns `NotSimulated::KeyEncoding`, and `replay` of a trace through it returns `ReplayError::KeyEncoding`, each with `invalid_runtime_input`/`invalid-value`, and neither panics nor records a state for that value. | Test (TC-1195) |
| FR-120-AC-19 | FSpec TC-196 D10's `B/size` clauses split across two linked source units (FR-480-AC-1), in both link orders and with either clause in either unit, give D10's one-unit results, with equal outcome and charges: `view_clauses` and the expansion read the member's own clauses from both units in ascending clause name. | Test (TC-472) |
| FR-120-AC-20 | D10's `absent-key` form: with `pre PB1 using V on M::B::size { (lookup<M::A>(M::PX, self) absent undefined) = self }` and `pre PB2 using V on M::B::size { false }` over a closed population `PX` with no runtime members, a call of `size` for `d1` is `undefined` with reason `absent-key` after `dispatch.select` and `PB1`'s charges, with no `function.call`, and `PB2` and `PA` are not evaluated. With the two bodies' names swapped it is `undefined` with reason `precondition-false` after the false clause's and then `PA`'s charges, the lookup clause neither evaluated nor charged. | Test (TC-472) |
| FR-120-AC-21 | FR-120-AC-6's runs with `CanInc`: under a meter budget whose `work_units` is 0 and every other counter at its default, the `Stopped` outcome's `ExpansionStop` names `EvaluationMeter` with counter `work_units`, the counter whose next charge was denied; with `max_candidates` 2 and `increment` with no clause, it names `MaxCandidates` and carries no counter. | Test (TC-472) |
| FR-120-AC-22 | Over a model whose object type `Cell` (population `cells`, universe `{k1}`) declares `cfg: Cfg` (record `Cfg { on: Boolean, n: Int[0, 2] }`), `pr: Pr` (tuple `Pr(Boolean, Int[0, 1])`) and `w: Wrap` (record `Wrap { c: Cfg, o: Option<Boolean> }`), with an operation `put()` whose frame is `modifies cfg, pr, w` and no clause, each field's domain is finite and `domains()` lists no unbounded root for them. `cfg` has 6 values, ordered `on` first: (`false`, 0), (`false`, 1), (`false`, 2), (`true`, 0), (`true`, 1), (`true`, 2). `pr` has 4: (`false`, 0), (`false`, 1), (`true`, 0), (`true`, 1). `w` has 6 × 3 = 18 values, `c` first in `Cfg` order, `o` absent, then `false`, then `true`. An application of `put` from a state holding `k1` has 6 × 4 × 18 = 432 candidates, each counted against `max_candidates`. In a separate model, a granted field `oc: Option<Cfg>` has 7 values, and so has `sq: Sequence<Cfg>[0, 1]` (the empty sequence, then the 6 one-element sequences); a two-component record `R1 { c: Cfg, a: Boolean }` has 6 × 2 = 12. | Test (TC-1270) |
| FR-120-AC-23 | Over an enum `Color` (`red`, `blue`, `green`): an operation parameter `c: Color`, an operation result of type `Color` and a granted field `col: Color` are each a finite domain of 3 values in declaration order, and `domains()` lists no unbounded root for them. A record `Pick { col: Color, on: Boolean }` has 6 values, `col` most significant. A presence-optional field `note?: Boolean` of a record `Note { note?: Boolean, n: Int[0, 1] }` gives 3 × 2 = 6 values, `note` absent first. | Test (TC-1270) |
| FR-120-AC-24 | Over a model declared `time dense unit ms` (FR-230; a `Clock` field is refused `invalid_timed_model`/`clock-without-dense-time` otherwise), with `ck: Timer` (record `Timer { x: Clock, n: Int[0, 3] }`) `sw: Stopwatch` (record `Stopwatch { x: Clock, y: Clock }`) and `mx: Mix` (record `Mix { t: Timer, b: Boolean }`) on `Cell`, and an operation `retime()` with frame `modifies ck, sw, mx` and postcondition `self.ck = Timer { x: 0 ms, n: 3 }` (FR-230-AC-11): `domains()` lists a root for each of `ck`, `sw` and `mx` and none is unbounded. `Timer`'s domain is the 4 values of `n` ascending, `x` contributing no factor; `Stopwatch` has exactly one value; `mx` has 4 × 2 = 8 values, `t` most significant. A successor of `retime` holds `ck.n` 3 and `x` reset, and `sw` keeps its pre-state clocks. With no postcondition, a candidate keeps each clock at its pre-state value. No candidate ranges over a value of `x`. A granted field of `Sequence<Timer>[0, 1]` or `Sequence<Clock>[0, 1]` is bounded (FR-120-AC-26). | Test (TC-1270) |
| FR-120-AC-25 | Over AC-22's model, `op: Open` (record `Open { n: Integer, b: Boolean }`), `tm: Tm` (record `Tm { x: Clock, k: Integer }`) and `wr: Wrap2` (record `Wrap2 { o: Open }`) added as fields, one at a time in a frame that grants it, are unbounded roots: `explore_model` and `sample_model` return `NotSimulated::RequiresBound` naming each field's node key, before any state is expanded. A field `choice: Choice`, where the admitted model variant type `Choice` has nullary case `Empty` and `Enabled` with payload type `Boolean`, is finite with three values in order: `Empty`, `Enabled(false)`, `Enabled(true)`; it adds no unbounded root. A variant case with payload type `Integer` is unbounded. A clock component does not make `tm` bounded, and `Wrap2` is unbounded by its nested component. | Test (TC-1270) |
| FR-120-AC-26 | In a model with `time dense unit ms`, `Cfg` and `Open` as in AC-22 and AC-25 and `Tick { x: Clock }`, a frame that grants the field, `sc: Sequence<Cfg>[0, 2]` is a finite value domain of 1 + 6 + 36 = 43 values: the empty sequence, then the 6 one-element sequences in `Cfg` order, then the 36 two-element sequences with the first element most significant (`[c0, c0]`, `[c0, c1]`, ..., `[c5, c5]`). `st: Sequence<Tick>[0, 3]` and `sk: Sequence<Clock>[0, 3]` have 4 values each, one for each length, and so does `so: Sequence<Option<Clock>>[0, 3]`. With AC-24's `Timer { x: Clock, n: Int[0, 3] }` (`p` = 4), `sr21: Sequence<Timer>[0, 2]` has 1 + 4 + 16 = 21 values and `sr85: Sequence<Timer>[0, 3]` has 1 + 4 + 16 + 64 = 85, ordered length first and then by `n` with the first element most significant (`[]`, `[n0]`, ..., `[n3]`, `[n0, n0]`, `[n0, n1]`, ...); the `x` adds no factor. `Set<Cfg>[0, 1]` has 1 + 6 = 7 values and `Set<Cfg>[0, 2]` has 1 + 6 + 15 = 22, ordered by count and then by ascending `Cfg`; `Bag<Cfg>[0, 2]` has 1 + 6 + 21 = 28; with `Timer` as above `Set<Timer>[0, 2]` has 1 + 4 + C(4, 2) = 11 values and `Bag<Timer>[0, 2]` has 1 + 4 + C(5, 2) = 15, ordered by count and then by `n`; from a pre-state set `{ {x: 5 ms, n: 1} }`, the candidate `{n 1, n 2}` holds `x` 5 ms for `n` 1 (matched by equal `n`) and 0 ms for `n` 2, and the candidate `{n 2}` holds `x` 0 ms; `Set<Clock>[0, 2]` has 2, and so does `Set<Clock>` with no declared maximum (FR-230 caps it at one element). No candidate ranges over a clock slot's value. From a pre-state in which `sr21` is `[ {x: 5 ms, n: 1} ]`, the candidate of length 2 with `n` values 1, 2 holds the pre-state `x` 5 ms in slot 0 and a fresh `x` 0 ms in slot 1; the candidate of length 0 holds no slot; from a pre-state of length 0 every slot of a length-2 candidate is fresh at 0 ms. A `Reference<Clock>` field, `Sequence<Reference<Clock>>[0, 1]`, `Sequence<Open>[0, 1]`, `Sequence<Cfg>` and `Set<Cfg>` with no declared maximum, and a `Map<Boolean, Boolean>` and an `OrderedSet<Boolean>` with no declared maximum are unbounded: `explore_model` and `sample_model` return `NotSimulated::RequiresBound` naming the field's node key, before any state is expanded. | Test (TC-1270) |
| FR-120-AC-27 | Over a model whose `Counter` has the relationship `link` (both ends `0..2`, neither `unique`), operations `remove` (frame `deletes Counter`) and `spawn` (frame `creates Counter`) and universe `{c1, c2}`: from `s0` holding `c1`, `c2` and the listed pair (`c1`, `c2`), `remove c1` then `spawn` yields a state with `s0`'s objects and no pair, and its key differs from `s0`'s. A snapshot listing the pair once and one listing it twice are both admitted, have different keys, and exploration from the two counts 2 states. (For context, a state that lists no extents keeps FR-120-AC-4's key, with no `relationships` entry.) | Test (TC-471) |
| FR-120-AC-28 | In a model whose fields are granted by a frame, `Map<Boolean, Boolean>[0, 1]` has 1 + 2 * 2 = 5 values and `Map<Boolean, Boolean>[0, 2]` has 1 + 2 * 2 + 1 * 4 = 9 (the term for `k` above the key count adds nothing). `Map<Boolean, Int[0, 2]>[0, 2]` has 1 + 2 * 3 + 1 * 9 = 16 values, ordered by entry count, then by keys (`false` before `true`), then by values: the empty map, `{false: 0}`, `{false: 1}`, `{false: 2}`, `{true: 0}`, `{true: 1}`, `{true: 2}`, then `{false: 0, true: 0}`, `{false: 0, true: 1}`, ..., `{false: 2, true: 2}`. `OrderedSet<Boolean>[0, 2]` has 1 + 2 + 2 = 5 values: `[]`, `[false]`, `[true]`, `[false, true]`, `[true, false]`. `OrderedSet<Int[0, 2]>[0, 3]` has 1 + 3 + 6 + 6 = 16 and `OrderedSet<Int[0, 2]>[0, 5]` also has 16. `OrderedSet<Clock>[0, 2]` and `OrderedSet<Clock>` with no declared maximum have 2 values, as `Set<Clock>` does. A `Map<Boolean, Clock>[0, 1]` and a `Map<Boolean, Stopwatch>[0, 1]` (`Stopwatch { x: Clock }`, a clock-bearing record value) are each unbounded and return `NotSimulated::RequiresBound` naming the field's node key, before any state is expanded. | Test (TC-1270) |
| FR-120-AC-29 | Over a model whose object type `Cell` (population `cells`, universe `{k1}`) declares `a: Int[0, 99]` and `b: Int[0, 99]` and whose one operation is `swap()` with frame `modifies a, b` and the clauses `post A { self.a = pre(self.b) }` and `post B { self.b = pre(self.a) }`, from the state with `a` 3 and `b` 5, the expansion has one successor, with `a` 5 and `b` 3. The `max_candidates` budget is one count for a whole expansion, over every operation and object, so each case below has one operation. The charge of an expansion is observed as the smallest `max_candidates` under which it completes: it is 2 here, one argument vector and one candidate, since `swap` declares no result and so charges no pair. The expansion completes with `max_candidates` 2 and stops with `resource_exhausted`/`insufficient-next-charge` naming `MaxCandidates` and no counter with 1. | Test (TC-1418) |
| FR-120-AC-30 | Over AC-29's `Cell` with one operation `step()` (frame `modifies a, b`) and the one clause `post A { self.a = pre(self.a) + 1 }`, from the state with `a` 3, the application has 100 candidates, one per value of `b`, in ascending `b` candidate order, and 100 successors, each with `a` 4. Its charge is 101: one argument vector and 100 candidates. The same model with the reference clause `post A { (self.a = pre(self.a) + 1) = true }`, a comparison of the conjunction with `true` that is neither an equation nor a bound and so solves no field, so both fields are enumerated, charges 10,001 and has the same 100 successors as a set of state keys, with equal transition identities, equal `StepEffect`s and the same findings. Exploring both forms to depth 3 returns equal `Exploration` values. With `max_candidates` 300 the solved form completes and the enumerated form stops with `MaxCandidates`. The successors are compared as keyed sets, because exploration orders them by state-key bytes (FR-101), in which `b` 10 precedes `b` 2. | Test (TC-1418) |
| FR-120-AC-31 | Over AC-29's `Cell`, each of these models holds the one operation named and is ineligible, so it charges the 10^4 candidates of its enumeration and stops with `MaxCandidates` at `max_candidates` 1,000: `post A { self.a = self.b }` (reads the post-state); two clauses `post A { self.a = 1 }` and `post B { self.a = 2 }` (the same field); a frame `modifies a, b` and `deletes Cell` with `post A { self.a = pre(self.b) }`; and a clause that names `result` on an operation that declares a result. Separately, in a model whose one operation is `post A { self.a = pre(self.b) + 1 }`, the state with `b` 99 gives an eligible equation whose value 100 equals no value of `a`: the expansion has no successor and no finding, as the enumeration has no successor and no finding, and charges 1, the argument vector. A second clause does not by itself make an application ineligible: a clause is read as its conjuncts, so `post A { self.a = pre(self.b) }` with a second clause `post C { self.b > 0 }` solves `a` and narrows `b` to 1 to 99 by the FR-851 bound `C`, charges 100 (one argument vector and 99 candidates) and completes under `max_candidates` 1,000 with its enumeration's successor set; with `C` written `post C { self.b * 1 > 0 }`, which is no bound, `a` is still solved and `b` enumerated, charging 101. | Test (TC-1418) |
| FR-120-AC-32 | Over AC-29's `Cell`, in a model where `Cell` also declares the query operation `succ(): Int[0, 100]`, whose body is `self.a + 1` and whose precondition is `self.b != 5`, and whose one other operation has the equation clause `post A { self.a = pre(self.succ()) }`, from the state with `a` 3 and `b` 5, where the dispatched call's precondition is false and so `e` is `Undefined` with reason `precondition-false` (FR-301-AC-2; the `succ` application itself is not enabled and charges its one argument vector in both forms), and in one whose equation evaluation is `Incomplete` under a meter budget whose `work_units` is 0, the application is not solved. Each gives the result of its enumerated reference form (`(self.a = ...) = true`, as in AC-30): the `Undefined` case records `ContractUndetermined` for `A` with the candidate's state key and the same charge, and the `Incomplete` case stops with `resource_exhausted`/`insufficient-next-charge` naming `EvaluationMeter` with counter `work_units`. | Test (TC-1418) |
| FR-120-AC-33 | The `mc/frame_candidates` axis of `fsl-bench`, which QSL-1906 creates and which does not exist before it, builds AC-29's `swap` and AC-30's `step` models, each with its one operation, in a solved form and in the ineligible reference form. Its smallest-size test asserts, for the same state, the charges of AC-29 and AC-30 (2 and 101 solved, 10,001 enumerated for each) and equal successor sets of state keys; it asserts charges, not times. A speed claim rests on the A/B comparison of BENCHMARKING.md, and no stored figure is a threshold. | Test (TC-1418) |
| FR-120-AC-34 | A `Cell` with a `Float64` field `a` and an operation whose frame is `modifies a` and whose clause is `post F { self.a = e }` has, as the solved candidates of `a`: the one candidate `3ff0000000000000` for `e` `float64(bits: 0x3ff0000000000000)`; the two candidates `0000000000000000` then `8000000000000000` for `e` `float64(bits: 0x8000000000000000)` or `float64(bits: 0x0000000000000000)`; and none for `e` `float64(bits: 0x7ff8000000000000)`, an application with no successor and no finding. Each count equals the enumeration's for the same application, and the enumerated domain of `a` is never generated. A field typed by a record holding a `Float64` member is enumerated. | Test (TC-3006) |
| FR-120-AC-35 | In one EN-4 or EN-5 model-subject run with local `max_candidates` above each expansion's charge, two expansions that each fit `accounting.work_units = B` alone but whose combined candidate and clause work exceeds B stop at the first unpaid cumulative charge with `EvaluationMeter { counter: work_units }`; starting the second expansion does not reset the allowance. The same holds for two clause evaluations that fit separately but exceed B together, and for an expansion followed by a claim predicate. A separate run starts at zero; other accounting counters retain their existing scopes. | Test |
| FR-120-AC-36 | For an argument vector, candidate and evaluated result pair, a metered fixture observes exactly one additional cumulative work unit apiece, beyond its existing clause work; an operation with no result adds no pair charge. A local `max_candidates` denial remains `MaxCandidates` even when the same candidate unit would also exceed cumulative work; a cumulative denial with local capacity remaining names `EvaluationMeter { counter: work_units }`. Cancellation during candidate generation returns the existing cancelled stop before another candidate is generated, and no stopped expansion supplies a completed partial successor set. | Test |
| FR-120-AC-37 | For package `test/no-initial`, whose successful `NoInitial` model declares only population `cells` of object type `ix://test/no-initial/Cell` with `value: Int[0,1]`, the Cell declaration's model node key is `{package:"test/no-initial",path:["model","object_type","ix://test/no-initial/Cell"],ordinal:0}` by FR-322. A current `universe_snapshot` with `cells` complete and keys `{c1,c2}`, and an empty initial-snapshot list, defines exactly the four complete initial states `((c1,0),(c2,0))`, `((c1,0),(c2,1))`, `((c1,1),(c2,0))` and `((c1,1),(c2,1))`; it creates no other key or population. | Test (TC-3018) |
| FR-120-AC-38 | In a separate `test/no-initial` refusal fixture whose model declares `cells` of object type `ix://test/no-initial/Cell` followed by `unbounded_cells` of distinct object type `ix://test/no-initial/UnboundedCell`, both with `value: Int[0,1]`, a current snapshot with `cells` complete for `{c1,c2}` and `unbounded_cells` `complete: false` leaves only the latter root as `Population(None)`. Its declaration node id is `{package:"test/no-initial",path:["relation","population","ix://test/no-initial/unbounded_cells"],ordinal:0}` and its `DomainKey::Population` is `{member_type:{package:"test/no-initial",path:["model","object_type","ix://test/no-initial/UnboundedCell"],ordinal:0},ordinal:1}`. `explore_model` and `sample_model` return `NotSimulated::RequiresBound` naming that key before any state is expanded. | Test (TC-3018) |
| FR-120-AC-39 | Each reader of an operation string that has no checked package (the observed model step of a clause request, the certificate source-transition reader and the native run result's model arm), and the reference codec's transition restore and the temporal counterexample reader over no package, read an `operation` string spelled `true`, `false`, `null`, `1`, `[1]` or `ix://a/b/C/d` as a name, with that string's JCS text as the identity text; each refuses an empty string, the string `""` (quotes included), and a boolean, number, array or object member. Each also refuses a transition that lacks `receiver` or `arguments`, or whose `receiver` is neither `null` nor an object. | Test (TC-471) |
| FR-120-AC-40 | Every writer of a written transition—temporal counterexample steps, task transitions, certificate edges and verdicts, cause identities, the reference codec's transition encoder and a simulation item's trace steps—writes the `node` URI of `test/counters/Counter/increment` as `operation`; the name identity `"tick"` (quotes included) is written `tick`. The temporal counterexample reader, the task-product reader and the codec's transition restore, each holding the checked package, resolve the URI back to the same declaration identity text and refuse an `ix://` string that names no operation of the checked subject; the certificate source-transition reader and the native run result's model arm hold no package and read the URI as a name, and the two spellings of one operation compare equal by wire spelling; `tick` reads back as `"tick"` with its quotes. The name identity `"Cell::set"` is written `Cell::set` and reads back as itself, and a name identity whose content is itself an identity text, `"{}"`, is written as the identity text. The certificate source-transition reader reads `true`, `false`, `null`, `1` and `[1]` as names and refuses an object, boolean, number or array member. | Test (TC-471) |
| FR-120-AC-41 | Each scheduled identity in a probabilistic counterexample's witness scheduler writes `operation` as one string by the same rule: the node URI of its operation declaration, and the name identity `"tick"` as `tick`. | Test (TC-471) |
| FR-120-AC-42 | Over original source and strict-package states, temporary and emitted key entries produce identical original key bytes. Only final emitted chunks invoke the actual caller result callback, before growth and spare-capacity append; temporary sort keys and restoration comparison invoke none. The existing General/probability working-capacity quota still applies to temporary output, while ordinary no-quota physical permission consumes no result units. Preconsumed work and integer representation policy survive restoration on the same meter. A latched caller denial/cancellation or genuine native allocator failure preserves its original typed cause and admitted prefix before later cancellation, publishes no partial key, and retains the allocator request separately from malformed input. Malformed, limit, latched unsupported and other non-admission outcomes, as well as success, retain their original post-action cancellation precedence. | Test |
| FR-120-AC-43 | Over a `Battery` with a `Decimal` field `soc` of type `Decimal[0, 1, scale 2]` and an operation `charge()` whose frame is `modifies soc` and whose clause is `post A { self.soc = pre(self.soc) + 0.25 }`, from `soc` 0.50 the application has one successor (`soc` 0.75); from `soc` 0.90 the value 1.15 cannot be formed in the field's type, so the application has no successor and no finding, and the expansion does not stop. With the request sharing one evaluation meter, the solver's evaluation adds its work to that meter. The o2 plan of FSpec FR-810-AC-2 is unchanged. | Test (TC-1418) |

## Dependencies

- [FR-215](FR-215-implement-protocolsystem-as-a-transitionsystem.md): the
  record value domain and its order for protocol binders (ADR-027 ST-2,
  ST-11), whose order FR-120's record domain follows; FR-230 (clock
  places, record-literal reset).
- FSpec FR-181, its exploration contract, typed canonical form and AC-4 to
  AC-6; FSpec FR-013 (frames, including its Behavior's `modifies`, `creates`
  and `deletes` rules); FSpec FR-151 (the receiver, effective
  pre- and postconditions, conformance); FSpec `state-contract.md` and
  `shared-grammar.md` (anchor operations are caller-side);
  `native-diagnostics.md`.
- [FR-101](FR-101-explore-finite-models-with-canonical-order-and-the-fspec-sampler.md):
  the engine, its `TransitionSystem` trait, findings, `Outcome::Stopped`,
  `StopReason::Stopped` and replay.
- [FR-056](FR-056-admit-domain-package-model-declarations.md): the spine
  reads bound scalar field, parameter and result types such as `Int[0, 2]`
  through FR-056's `value-type/v1` scalar reader, which is on main. Every AC's fixture uses bound scalars.
- [FR-103](FR-103-admit-model-operations-and-frames-on-the-spine.md)
  (operations and effects), [FR-104](FR-104-check-state-clauses.md) (checked
  clauses and their S3 refusals),
  [FR-106](FR-106-admit-snapshots-and-invocations.md) (snapshot admission,
  its model views and value reader),
  [FR-107](FR-107-evaluate-state-clauses-at-s6a.md) (`evaluate_clause`).
- [FR-114](FR-114-bind-a-protocol-attempt-to-its-operation-frame.md) (an
  operation's one frame, including an inherited operation's) and
  [FR-115](FR-115-run-an-operation-frame-over-an-invocation.md) (the frame
  check over a pre and post observation, and its verdicts): the frame
  semantics FR-120 uses, through `population::decide_frame`.
- The S4 `CheckedPackage` and FR-056's package input, which are the
  simulator's whole input.

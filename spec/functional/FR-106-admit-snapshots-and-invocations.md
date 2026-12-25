---
id: FR-106
title: "Read and admit state snapshots and invocations as the spine clause-execution input"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-230
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-1040
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-995
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-850
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-940
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/US-003
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-012
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-084
    type: traces_to
  - target: ix://agent-ix/filament-semantic-value/FR-106
    type: depends_on
  - target: ix://agent-ix/filament-semantic-value/FR-130
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-001
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-038
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-056
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-103
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-364
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-141
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-142
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-144
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-148
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-153
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-205
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-207
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-208
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-415
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-829
    type: depends_on
---
# FR-106: Read and admit state snapshots and invocations as the spine clause-execution input

## Description

When the run entry receives a clause selection, the admission stage SHALL
admit the selected snapshot and invocation documents into one typed
observation set for S6a, or return exactly one refusal or incomplete result
with no truth value. It reads each document by its identity labels and admits
it against the compiled package and the selected clause (FR-107, FR-109). Admission
settles every input defect before S6a (ADR-011 E6: bad arguments are refused
at admission).

This is the E6 input ADR-011 §5 says native-run/1 has no spine equivalent for.
Native `run` reads `native-state-input/1` artifacts typed on IR and native
model types, which retire with M-6c (ADR-012 §15.8).
The spine has the model-layer admission already (`model::population::
admit_binding`, `admit_invocation` with its frame check, `ObjectEnvironment`),
but no document form, no per-observation field values, and a frame check
that compares only reference-valued fields (`PopulationMember::field_values`,
`field_values_equal` and `enforce_frame` in
`fsl-semantics-model/src/model/population.rs`).

## Inputs

- The compiled `CheckedPackage` and the selected checked state clause.
- A snapshot provision and an invocation provision: maps from the document's
  identity labels to document bytes.
- A `ClauseSelection`.
- `ObservationLimits`: document bytes (default 1 MiB), objects per
  document (default 10,000) and values per document (default 100,000),
  each named by its setting
  ([FR-255](FR-255-name-the-setting-that-raises-a-reached-limit.md)).
  Documents are read through `filament-canonical`'s shared reader at any
  nesting depth
  ([FR-261](FR-261-read-other-untrusted-json-at-any-depth.md)); the byte,
  object and value limits bound the read. Each relationship instance counts
  as one value against the values-per-document limit.

## Outputs

- An `AdmittedObservations` value: for an invariant, one current observation,
  its anchor and the self object; for a precondition selected by `PreCall`,
  the pre observation, the self object and the parameter values; for a
  precondition selected by `Invocation`, the same pre-call observation from
  the invocation's pre snapshot, `self` and parameters; for a postcondition
  selected by `Invocation`, the pre and post observations, the self object, the parameter values, the result value or
  none, and the admitted invocation delta. The value also names the selected
  invocation by its two identity labels, whatever kind `self` is, for a
  postcondition and for a precondition selected by `Invocation`, and none for
  an invariant over a current snapshot and for a precondition selected by
`PreCall`. FR-107 roots
  value paths at it. Each observation
  holds its `PopulationBinding`s and an `ObjectEnvironment` with every field
  value of every object and the relationship extents of the snapshot
  (FR-364), and keeps its document identity. An observation's occurrence identity is its document
  reference, the authority and identity labels of FR-001 (the authority-qualified
  observation identity FSpec FR-207 selects; FSL FR-049 names it
  `ObservationIdentity`). Two admissions of one snapshot's content under two
  distinct document references are two observations: each keeps its own
  authority and identity labels, and every object of each keeps the same complete
  model, universe, object-type and object identity; neither observation's
  document identity stands in for the other's. This holds for the `current`,
  `pre` and `post` observations alike. Admission also
  issues each observation's population manifest and bundle (FR-364): one row
  per population declaration of the package, `complete` exactly when the
  snapshot lists the population `"complete": true`, so a declared population
  the snapshot does not list is an incomplete row; the manifest is closed by
  exhausting that traversal of the package's declarations and by nothing the
  document says.
- For an invariant of a state machine, selected by `Context` (below): the
  machine's one context in the selected side of the invocation (its `pre` or
  its `post` snapshot), the invocation's identity labels, and no self object,
  parameter values or result. A state machine's context has no object identity
  (FSpec FR-208, State-machine context anchors), so an observation holds it as
  a value of the machine's effective fields next to its objects and
  relationships; for a precondition or postcondition of a state machine
  operation the same context stands where the self object stands for an object
  operation, and the self object is none. The context is not an object of the
  `ObjectEnvironment`, has no `PopulationBinding` and is never the target of a
  `reference`.
- Or an `AdmissionFailure`: `Refused(AdmissionRecord)` or
  `Incomplete(AdmissionRecord)`, each with the exact shared
  `filament_semantic_value::admission::AdmissionRecord`; an admission invariant
  break retains its existing `Fault(InternalFault)` arm. FR-106 SHALL use
  `filament_semantic_value::admission::PathStep` for nested paths and SHALL
  declare no local record or path copy. The shared record's `catalog` carries
  the original code/cause pair; `fields`, `path` and `kernel` retain the named
  input path and construction cause without rendering or reconstruction.

## Admitted current-observation authority for protocol slots

For [FR-390](FR-390-evaluate-a-protocol-node-expression-from-a-checked-package.md),
layer-4 `fsl-package` SHALL retain successful current-snapshot admission as an
opaque, immutable
`fsl_package::observation::AdmittedProtocolObservation<'view>` tied to the exact
`AdmittedEvaluationView` that selected the models. The authority SHALL retain
the admitted snapshot's document identity, its selected-model provenance,
the normalized model/type/population associations used by this admission,
the complete population manifest and bundles, the admitted object environment
and FR-106 population/reference closure facts. It SHALL retain the population
declarations' exact checked node identities, including empty and unlisted
populations; object presence is not evidence of population completeness.

The layer-4 construction entry SHALL be the following inherent method on
`AdmittedEvaluationView`, using the existing FR-106 input types:

```rust
pub fn admit_protocol_observation<'view>(
    &'view self,
    model: &DomainPackageRef,
    packages: &ModelPackageInput,
    model_limits: ModelNormalizationLimits,
    snapshots: &BTreeMap<DocumentRef, Vec<u8>>,
    selected: &DocumentRef,
    limits: ObservationLimits,
) -> filament_semantic_value::admission::ObservationAdmission<
    fsl_package::observation::AdmittedProtocolObservation<'view>,
>;
```

The entry SHALL reuse FR-106 current-snapshot admission with no clause,
invocation or anchor comparison. It SHALL verify that `model` is one of the
view's own selected models and bind the snapshot to that exact model using
FR-106's model-selection check. The view supplies its admitted type and model
associations; caller-supplied labels SHALL NOT substitute for them. A model
outside that selection or a snapshot bound to another model SHALL yield the
existing `invalid_model_binding`/`wrong-model-selection` record.
A successful authority SHALL
own its admitted observation data and borrow its originating view; it SHALL
borrow neither snapshot bytes nor caller-owned provisions. The entry SHALL
accept no evaluator controls, evaluate no expression and create no replacement
admission state. Its admission usage and limits SHALL remain FR-106-owned,
separate from S6a value/search limits. The authority SHALL expose
`usage(&self) -> AdmissionUsage`,
`identity(&self) -> &DocumentRef`, `model_selection(&self) -> &DomainPackageRef`
and `environment(&self) -> &ObjectEnvironment` as read-only accessors.

The observation result SHALL be the existing FSV
`filament_semantic_value::admission::ObservationAdmission<T>`, specialized with
`T = fsl_package::observation::AdmittedProtocolObservation<'view>`, as shared
[FR-130](ix://agent-ix/filament-semantic-value/FR-130) defines. Its existing
`Admitted(T)`, `Refused(AdmissionRecord)`, `Incomplete(AdmissionRecord)` and
`Fault(InternalFault)` arms SHALL retain their payloads unchanged. The existing
`authority(&self) -> Result<&T, &Self>` method SHALL expose the admitted
authority or the original non-admitted arm; FSL SHALL NOT implement another
authority query or flatten that result to `None`.

Layer-4 `fsl-package` SHALL import this generic directly from FSV. It SHALL
declare no observation-result enum or result alias and SHALL NOT import the
generic through `filament-eval`'s re-export. The authority and its factory remain
FSL layer-4 responsibilities; FSV owns the result, record and path vocabulary,
and `InternalFault` remains the existing fault vocabulary. This factory SHALL
introduce no layer-4 dependency on `filament-eval`.

An authority SHALL expose read accessors only: no public fields, mutable
environment, mutable completeness flag, mutable model provenance or mutable
population association. Only the successful FR-106 admission path SHALL
construct an authority; converting a caller-built `Observation`, an
`ObjectEnvironment`, a document identity or a model label into one SHALL be
impossible through the public API. Cloning an authority MAY retain the same
immutable admitted data and witness association, but SHALL NOT permit
retargeting it to another view or selected model.

The observation admission result SHALL retain a refused or incomplete FR-106
record without constructing an authority. When FR-390 reaches its observation
admission step, it SHALL preserve that record, including code, cause,
document/population/object/field components, typed nested path and kernel
construction cause, with no truth value or evaluation. A rejected
model selection SHALL remain `invalid_model_binding`/`wrong-model-selection`;
the call SHALL NOT replace it with an inferred foreign-reference result.

For a successfully admitted authority, FR-390 SHALL reuse checks 7 and 8 over
the retained population facts for the exact reference-valued supplied sources
of the selected slot. Required populations SHALL comprise those named by
those supplied references, including nested references, and the recursive
closure through reference fields and relationship ends specified by check 7.
Admission SHALL test required-population completeness before target presence,
even when every supplied reference already resolves to an admitted object.
The first required incomplete population in FR-106 walk order SHALL yield
`incomplete_population`/`incomplete-scope` naming its population declaration
node and retaining the original FR-106 record. An unrelated incomplete
population SHALL NOT make the call incomplete. Closure defects in complete
required populations SHALL retain check 8's dangling-reference record.
These are FR-106's existing model-admission checks over retained facts, not a
second evaluator checker, a new document reader or a new refusal vocabulary.

For these protocol-slot checks, FR-390 SHALL provide the exact checked
population declaration for each supplied reference occurrence through its
typed source supply. That declaration seeds check 7's required-population set
even when two declarations normalize to the same universe and effective type,
and whether the supplied key is present, absent or the declared population is
unlisted. Check 7 SHALL then combine the seed with reference fields and
relationship ends parsed into this authority's admitted observation, applying
its existing recursive closure and walk order. Check 8 SHALL resolve each
supplied reference against the exact seeded population's retained objects,
then use its existing walk order for reference fields and relationship ends.
Both checks use the authority's selected-model provenance and immutable
manifest/bundles; neither changes the shared `AdmissionRecord`,
`ObservationAdmission`, `PathStep` vocabulary or object-reference identity.
A defect retains the original shared record and the exact population
declaration node; no parallel checker or population inference is introduced.

Shared FR-130 governs the FSV record and `filament-eval`'s downstream call-record
and population-locus transport; FSL owns the observation API above and the
admission decision. Runtime delivery of that consumer transport is an
implementation dependency tracked as IR-1199; IR-1200 governs direct FSV
result ownership below both consumers. This requirement defines no future `filament-eval` field
or variant spelling. Complete AC-6 transport requires the full shared record
and population node; a flattened binder locus is not a replacement for them.

## Document forms

Both documents are UTF-8 JSON objects with closed member sets. A document is read by `filament-canonical`'s shared reader, so formatting does
not change its typed value. Integers are decimal strings in FR-038's integer spelling (an
optional leading `-`, no `+`, no leading zero, `0` for zero and never `-0`),
because RFC 8785 reads a JSON number as an IEEE double.

Snapshot, format `filament.state.snapshot/v1`:

```json
{
  "format": "filament.state.snapshot/v1",
  "identity": {"authority": "agent-ix", "identity": "ix://example/config-version/current/healthy-parent"},
  "observation": "current",
  "anchor": {"kind": "handler", "name": "validate"},
  "model": {"identity": "example/config-version"},
  "populations": [{
    "population": "ix://example/config-version/config_history",
    "complete": true,
    "objects": [
      {"key": "root", "type": "ix://example/config-version/ConfigVersion",
       "fields": {"versionNumber": {"integer": "1"}, "parent": {"absent": {}}}},
      {"key": "child", "type": "ix://example/config-version/ConfigVersion",
       "fields": {"versionNumber": {"integer": "2"},
                  "parent": {"present": {"reference": {"population": "ix://example/config-version/config_history", "key": "root"}}}}}
    ]
  }]
}
```

- `observation` is `current`, `pre` or `post`. `anchor` is present exactly
  when `observation` is `current`: the named initialization or handler
  observation the snapshot was taken at (`kind` `initialization` or
  `handler`), as FSpec's state contract requires of an invariant.
- `invocation` is optional on a `pre` or `post` snapshot: the two identity
  labels (`authority`, `identity`) of the
  invocation document the snapshot observes. A snapshot without it
  is unbound to any invocation.
- `population` and `type` are declaration identities of the selected
  package; `fields` is keyed by member name. Admission SHALL accept a
  population or object type the unit's own source declares (FR-569) named by
  its source identity, the declared name as the unit writes it
  (`"population": "nodes"`, `"type": "Node"`), here and in an object
  reference. Admission SHALL resolve a name with no `ix://` scheme only among
  the source declarations of the checked package and an `ix://` name only
  among its model declarations; a name that resolves to no population, or an
  object whose type is not a member type of its population, is check 6.1's
  `invalid_runtime_input`/`wrong-role-mapping`. Admission SHALL require
  `model` exactly when the checked package selects a domain package, and SHALL
  refuse a `model` member in a snapshot of a package that selects none
  `invalid_runtime_input`/`unknown-member` naming `model`. The `model` member
  is the closed object `{"identity": I}`; a `version`, `digest` or other
  member refuses as FR-868 states. A source-declared
  object's model component is the unit's source owner (authority, identity).
- `relationships` is optional on a snapshot. Each entry has exactly `relationship`, `complete` and
  `instances`. `relationship` is the declaration identity of a navigation
  relationship of the selected package
  (`ix://<package>/relationship/<Name>-<verb>-<TargetName>`), `complete` is a
  boolean, and `instances` is an array of objects with `source` and `target`,
  each an object reference `{"population": ..., "key": ...}` as in `self`.
  An instance MAY carry `positions`, an object whose only allowed members are
  `source` and `target`; each present value is a canonical `U64String`, the
  decimal spelling of an integer from 0 through `u64::MAX` (FR-364 "Positions
  of an ordered end"). A position is required only for an end that is ordered
  and has an upper bound above 1. An absent or empty `positions` object is
  valid when neither end requires a position; a supplied position for an
  unordered or single-valued end is refused by FR-364 condition 5. An instance
  MAY also carry `identity`, the
  non-empty lowercase-hex spelling of its producer-supplied
  `RelationshipIdentity` bytes, as reference identity bytes are encoded in
  FSpec FR-181 and FR-480. The reader SHALL decode those bytes exactly, without
  parsing, trimming, normalizing or deriving them. This member is optional for
  ordinary snapshot admission. When a `call.relationships` selection reads the
  instance as a candidate, `identity` SHALL be present and valid lowercase
  hex; otherwise admission SHALL refuse `invalid-request` at that instance's
  `identity` path, exit 20, before evaluation. An instance links a source object to a
  target object through the relationship; the entry's order and its
  instances' order carry no meaning (only `positions` order an ordered end),
  and a link between the same two objects listed twice is two instances. An
  entry with `"complete": true` and `"instances": []` states that the
  relationship has no link in this state. A relationship with no entry is
  unlisted: the snapshot says nothing about it, which is not the same as an
  empty entry (FR-364). A snapshot without `relationships` lists none.

  A snapshot of TC-1035's `orders` model lists two links of
  a `Sys` object `s1` to its `Pump` objects as:

  ```json
  "relationships": [{
    "relationship": "ix://test/orders/relationship/Sys-composition-Pump",
    "complete": true,
    "instances": [
      {"source": {"population": "ix://test/orders/Q", "key": "s1"},
       "target": {"population": "ix://test/orders/Q", "key": "p2"}},
      {"source": {"population": "ix://test/orders/Q", "key": "s1"},
       "target": {"population": "ix://test/orders/Q", "key": "p1"}}
    ]
  }]
  ```
- `contexts` is optional on a `pre` or `post` snapshot and is not a member of
  a `current` snapshot. A **context** is the state of one instance of a state
  machine in this observation: the values of the machine's effective fields,
  which is all FSpec binds (FR-208: no member binds the machine's current
  state, so the document carries no `state`, `states` or `transitions`
  member; a machine's declared states, transitions and guards are model
  declarations and a snapshot restates none of them). Each entry has exactly
  `machine` and `fields`. `machine` is the declaration identity of the
  most-specific state machine of the package the instance is of, and
  `fields` has exactly one entry for every effective field of that machine,
  own and inherited, in the exposed effective field order, keyed by the exact
  field name, each a value of the closed grammar below (an optional field is
  `{"absent": {}}` or `{"present": <value>}`, never omitted). The entries'
  order and the members' order carry no meaning. A context carries no key and
  no population, and its presence in a snapshot says nothing about any
  population. A snapshot without `contexts` holds no context of any machine,
  which is not an empty or default context.

  A `pre` snapshot of TC-1045's `OrderLifecycle` machine holds its context as:

  ```json
  "contexts": [{
    "machine": "ix://test/orders/OrderLifecycle",
    "fields": {"placed": {"boolean": false}, "cancelled": {"boolean": false}}
  }]
  ```
- A value is exactly one of `{"boolean": true|false}`,
  `{"integer": "<decimal>"}`, `{"absent": {}}`, `{"present": <value>}`,
  `{"reference": {"population": ..., "key": ...}}`,
  `{"sequence": [<value>, ...]}`, `{"set": [<value>, ...]}`,
  `{"bag": [<value>, ...]}`, `{"ordered-set": [<value>, ...]}`, the record,
  tuple and payload-bearing union forms below, the variant form of
  FR-360 and the eleven payload object forms below, `{"kind": "string",
  "text": "<any Unicode scalar sequence>"}`, `{"kind": "uuid", "text":
  "<canonical UUID>"}`, `{"kind": "timestamp", "nanoseconds":
  "<canonical decimal>"}`, `{"kind": "bytes", "text": "<canonical
  lowercase hexadecimal>"}`, `{"kind": "json_object", "text": "<canonical
  JCS text>"}`, `{"kind": "text", "text": "<any Unicode scalar
  sequence>"}`, `{"kind": "decimal", "coefficient": "<integer>",
  "scale": "<scale>"}`, `{"kind": "rational", "numerator": "<integer>",
  "denominator": "<integer>"}`, `{"kind": "float32", "bits": "<8 hex
  digits>"}`, `{"kind": "float64", "bits": "<16 hex digits>"}` and
  `{"kind": "quantity", "unit": "<unit>", "magnitude": <Rational or Decimal
  object>}`.

A stored clock-place reference uses the same `reference` value form above:
`population` names the owner's population and `key` carries the instance's
clock-place identity, rather than an object key. When its static declared
type is `Reference<Clock>` (the `scalar_type`/`clock_reference` node of
[FR-1040](FR-1040-check-and-lower-clock-place-references-and-presence-in-population-forms.md)),
admission SHALL resolve that identity against the selected model's declared
clock places for that owner instance and selectors. It SHALL retain the
reference as data, without resolving it as an object or population member.
The same rule applies inside `Option` and `Sequence` values, retaining their
presence and element order. No additional snapshot value form is introduced.

The full reference SHALL retain the authenticated outer K2 owner universe
as validation context and bind the original population declaration scope
and URI, the owner's local key, and FR-230's declared type/model scope,
canonical typed declared path and tagged selector indices. A root-type
`UniverseId` is not a population identity; populations of the same type
remain distinct through their original population descriptors, without
serializing a raw universe node key in the place id. FSL SHALL use the same
`place/v2` identity of FR-230 "Place identity" and declared-place table for
source and bare checked routes.
Admission SHALL NOT substitute an S3 allocation key or S4 node id for that
identity: removing `x` while retaining `y` makes an old `x` reference
undeclared even if `y` reuses its allocation position. Each route SHALL
refuse distinct declared places that collide within one model scope as
`conflicting_declaration`/`duplicate-declaration`, naming both declaration
origins and producing no partial place table or admitted observation.

For model checking, the candidate domain of a `Reference<Clock>` value SHALL
contain exactly the canonical `place/v2` identities of declared clock-place
templates for admitted owner objects in the same selected model universe and
their valid collection-slot selectors. A candidate SHALL be included only
when its owner is in the exact admitted population and each selector is
valid for the declared place template. The finite model
domain SHALL include both reference identities already admitted from the
input snapshots and identities producible by checked `ref(place)` terms; it
SHALL preserve every admitted input identity even when a slot selector is
outside the exploration-derived range or the slot is currently absent.
`model_check.max_clocks` bounds live clock valuations and selectors enumerated
for exploration; it SHALL NOT truncate or refuse otherwise-valid reference
data supplied by the input. An absent optional place can still have a
`Reference<Clock>` identity (`ref` of that declared optional place is defined
by FSpec FR-829); `deref` of an absent optional place or inactive slot remains
subject to FR-415's presence guards. Selectors not valid for the declared
place template SHALL NOT be admitted as input identities. The domain SHALL
use clock-place declarations, owner object identities and selectors, and
SHALL NOT derive place identity from a map key, allocation ordinal or
state-node id. The same rule applies recursively to `Option`, `Sequence`,
`Map` values, record, tuple and union carriers, preserving their value shape
and presence; Map keys do not identify clock places.

The candidate set SHALL be finite when the admitted owner populations are
finite and each traversed collection slot has a declared finite capacity.
When a generic model check has a clock-reference slot without a finite
selector maximum, it SHALL return `NotSimulated::RequiresBound` with the
corresponding `ClockReferenceDomain` (member, clock-place template and slot)
before exploring states. The timed engine SHALL derive selector maxima from
its `model_check.max_clocks` bound and SHALL apply those maxima before its
other refinement gates for identities producible by exploration. It SHALL
also retain all valid input reference identities as data, without treating
them as live places or charging them against `max_clocks`. If a timed state
exceeds the live-clock bound, the result SHALL be the existing incomplete
`TimedStop::MaxClocks` limit naming `model_check.max_clocks`; no partial state
enumeration is a completed analysis. A member whose ordinary type extent is
unbounded SHALL retain its existing `RequiresBound` refusal. A model without
the complete owner population authority needed to validate an input identity
SHALL retain its existing typed unbounded-domain refusal rather than inventing
a reference target.

Clock references SHALL remain data identities throughout evaluation. The
`filament.op.clock_reference.ref` value of `ref(self.x)` SHALL equal the
candidate for that exact declared place; `=` and `!=` SHALL compare canonical
place identities (including owner, declared path and selectors), never clock
readings. The state key SHALL include the full canonical reference value, so
states that differ only by the referenced place remain distinct while states
that differ only in clock readings and retain the same reference remain one
data identity, as FR-1040-AC-8 requires. Source and Bare snapshot admission
SHALL resolve transported references against that same declared-place table;
an old identity for a removed place SHALL refuse as
`dangling_reference`/`absent-target-in-complete-population`, even when a
retained place reuses an internal ordinal.

This contract applies FSpec FR-415's clock-place and cardinality rules and
`scalar_type`/`clock_reference` and `filament.op.clock_reference.ref` from
FSpec FR-829, using FR-230's canonical `place/v2` identity.

> Implementation state (QSL-2897 part 1): Source raw snapshot admission
> decodes a transported `place/v2` identity and validates it against the
> authenticated declaration table, the exact admitted owner population and the
> original scope. A population or scope that disagrees refuses
> `invalid_runtime_input`/`invalid-value`; an owner the complete population
> does not list, or an undeclared place, refuses
> `dangling_reference`/`absent-target-in-complete-population`; a selector the
> declared template does not admit (missing, extra, at the wrong path position,
> or at or above the declared maximum) refuses `invalid_runtime_input`/
> `invalid-value` (AC-80). An incomplete population tolerates an unlisted
> owner, with the scope, template and selector checks still applied. Running
> Source tests prove these refusals and the field and nested `maybe` and
> `refs` locus for removed-place and scope-disagreement identities. AC-72
> holds on the Source, Bare call-snapshot and Bare model-check routes for
> model-owned populations; the AC-73 and AC-76 loci above are proven on the
> Source route, and Bare is proven only for the declared-identity and
> undeclared-target refusals of `raw_clock_data_admits_declared_and_refuses_undeclared_identities`. The
> typed Rust `StateModel::observation` and `protocol_observation` interfaces
> accept only states produced or already admitted within the same model run;
> handcrafted Clock references are outside that trusted interface contract.
> Map-keyed Clock-reference identities remain unsupported.
>
> The Clock-reference domain is built from the model system's declaration
> table, which the package route supplies from its admitted package. A route
> that carries none (`ModelCheckInput.clock_declarations` is `None`) refuses
> the domain as `RequiresBound` with an empty slot rather than enumerating
> admitted seeds alone; a candidate count above `max_candidates`, a declared maximum that is
> not a machine integer, and an unbounded slot without a derived maximum each
> refuse typed (`ClockDomainRefusal`). Every enumeration route reads this one
> candidate set or refuses: field, parameter and result domains, the protocol
> event, finish, channel, role and compensation record domains, and the
> enumerability check of a compensation attempt type (a Clock leaf the set
> cannot supply is reported unenumerable). A model-based value function whose
> parameter holds a `Reference<Clock>` has no population to range it over and
> is refused `invalid_model_binding`, never run over absence alone. No route
> ranges a Clock reference over an empty or partial set.
>
> The Bare route over a model-owned `Call` admits raw Clock DATA and enumerates
> the same Clock-reference domain as the Source route: the package route supplies
> its declaration table and selects the `Call` model (`with_call_model`). A Bare
> package built without that selection refuses `unknown_required_feature`/
> `unsupported-feature`, naming `missing-type-representation`. Source-owned Bare
> object materialization remains QSL-2178.

> Current STEP2 implementation boundary: when two explicitly listed
> populations have the same declared type and local object key, admission
> retains one shared object only if that type owns no Clock and both records
> have identical admitted field values. Both population membership rows
> remain available. If the type owns a Clock or any field values differ,
> admission refuses the second population binding as
> `unknown_required_feature`/`unsupported-feature`, naming
> `population-qualified-object-identity`, both populations and the key.
> One population and populations with distinct keys remain supported;
> map-keyed clock identities also remain unsupported. Clock-reference
> enumeration follows the normative domain contract above; ordinary
> native-Clock timed simulation retains its existing bounds and selectors.
> Raw Clock DATA admitted under AC-72/73 does not grant a refinement row a
> clock origin: reading that value through an unseeded receiver may return the
> typed `unknown_required_feature`/`unsupported-feature` refusal with reason
> `clock-owner-population-authority`. A removed place remains dangling during
> admission under AC-73. Refinement rows do not mint place identities; seeded
> clause and protocol inputs remain the supported authority seams.
> Source-owned Bare raw object materialization also remains outside this
> implementation: it refuses the existing typed
> `unknown_required_feature`/`unsupported-feature`, naming
> `missing-type-representation`. Model-owned raw admission and the static
> SourceOwner declaration-path comparison do not establish that missing
> materialization capability. QSL-2178 retains this named remainder.

> Source and Bare admit transported Clock DATA over a model-owned population.
> This covers raw scalar, present optional and sequence Clock-reference values,
> not ordinary references or native-Clock timed simulation. A population the
> unit declares itself admits on the Source route under AC-90 with the same
> scope, template and selector checks.
> `raw_clock_data_admits_declared_and_refuses_undeclared_identities` exercises
> Source admission and its dangling and invalid-value refusals at the value
> locus.
>
> The Clock route and declaration-table criteria reviewed as AC-74/AC-75
> are now AC-76/AC-77. The relationship criteria on the repaired main branch
> retain AC-74/AC-75 and their existing text; the Clock wording is unchanged.
>
> Reference-origin metadata is a flat parent-linked typed-prefix arena
> populated by the existing admission walk, with at most one entry per
> visited path step and one population fact per reference occurrence.
> Ancestors are shared across sibling references, so retained metadata is
> linear in admitted input bytes rather than reference-count times depth.
> Stable-child selection uses the flat typed edge index with logarithmic
> lookup and no separate evaluator work accounting; reconstructing a diagnostic
> path walks only that selected path's actual depth. Typed supplied paths
> are consumed once into the same backing, and frames share it immutably.

A set, bag or ordered-set value is the native spelling of FSpec FR-181's
`set`, `bag` and `ordered-set` forms, with FSpec FR-144's "Supplied
collection values" admission:

- Each element is a value of this grammar for the declared element type. A
  bag is written as repeated elements, one array entry per occurrence, never
  as element-count pairs.
- The array length SHALL be checked against the declared inclusive bound,
  as an occurrence count for a bag and a member count for a set or ordered
  set, before any element is read; a length outside it SHALL refuse
  `cardinality_out_of_bound`/`below-minimum` or `above-maximum`, naming the
  collection type, the bound and the supplied count, at the field.
- Every element SHALL be read, in array order, before any duplicate is
  decided; an element of the wrong kind SHALL refuse
  `invalid_runtime_input`/`wrong-value-kind` at the element's path with its
  index.
- In a set or ordered set, an element that is the same member as an earlier
  one under FSpec FR-144's collection membership relation (FR-149 equality,
  with a float compared by its bits) SHALL refuse
  `invalid_runtime_input`/`duplicate-member` at the later element, naming the
  earlier; a supplied set is never deduplicated. A bag groups the elements
  that are the same member into one member whose multiplicity is their
  number.
- **Collection document members.** FR-106's collection document is the native
  counterpart of FSpec FR-181's tagged form (ADR-034 CS-1, CS-2): FR-181's `type`
  member (the kind) and `elements` member (the entries) are carried by one
  member, the tag, whose name is the kind (`sequence`, `set`, `bag` or
  `ordered-set`) and whose array value is the entries. FSpec FR-144-AC-16's
  causes therefore apply to the document as follows, in this order: a value
  that is not a JSON object is `invalid_runtime_input`/`wrong-value-kind` at
  the field; an object with no member named by the declared kind is
  `missing-member` naming that kind, except that an object whose one member is
  another collection tag is `wrong-value-kind` at the field (a `ids` written as
  a `sequence`), and an object whose two or more members are all collection tags
  other than the declared one is `missing-member` naming the declared kind; an object with the declared tag and any other member is
  `unknown-member` naming the first other member in document order, a second
  collection tag included; a tag whose value is not an array is
  `wrong-value-kind` naming the tag. An FSpec FR-181 tagged form
  `{"type": "set", "elements": [...]}` is no value of this grammar (ADR-034
  CS-1): it has no member named by the declared kind and is `missing-member`
  naming it. These checks run before the bound check and before any element
  is read.
- The array order of a set or bag is not part of its value: two documents
  whose set or bag elements differ only in order give the same typed
  observation and different documents. The
  array order of an ordered set is its order and is retained.
- When admission writes a set or bag value into the typed observation, it
  SHALL order its elements ascending by the JCS bytes of each element's
  FR-106 native encoding as this grammar writes it, taken from the admitted
  value (a reference `{"reference":{"key":...,"population":...}}`, so
  ordered by key and then population; a record with `fields` keyed by field
  name). An ordered set is written in its own order.
- Every Decimal inside an element of a set or bag SHALL be written with its
  normalized coefficient and scale (FSpec FR-181's canonical element
  encoding, FSpec FR-140's normalization), at any depth and through every
  nesting the grammar has: options, sequences, sets, bags, ordered sets,
  records and FR-360 variant payloads (FR-181's options, collections,
  records, tuples and unions). The set or bag element is ordered by that
  encoding, and the supplied coefficient and scale are not retained. This
  includes a Decimal in a sequence or ordered set that is itself inside a
  set or bag element. Every Decimal that is not inside a set or bag element
  keeps its supplied coefficient and scale.
- Every Rational and every Quantity magnitude inside an element of a set or
  bag is written as its normalized Rational (below); a Rational and a
  Quantity keep no supplied representation anywhere. A Float element keeps its
  exact bits, and a String element its exact scalar sequence. A set or bag of
  `String`, `Rational`, `Float32`, `Float64` or `Quantity` elements, or of a
  record, option, sequence or variant holding them at any depth, is read and
  ordered exactly as any other element type.
- A set, bag or ordered-set type whose element type is, or contains at any
  depth, a population (which is not a value and has no FSpec FR-181 form)
  SHALL refuse `unknown_required_feature`/`unsupported-feature` naming the
  element type (FSpec FR-144).

A record value is `{"record": {"type": "<declaration identity>",
"fields": {"<field name>": <value>, ...}}}`. The outer object has exactly
the `record` tag; its payload has exactly `type` and `fields`. A missing
payload member refuses `invalid_runtime_input`/`missing-member` and an extra
one `unknown-member`. `type` is the
IR node identity of the value's most-specific admitted record value type,
not a display name or an object reference. `fields` has exactly one entry
for every exposed effective field of that type that carries data, own and
inherited, keyed by the exact field name; an optional field is present with
`{"absent": {}}` or `{"present": <value>}`. A field that is a clock entry (the
clock rule below) has no entry, an optional one included, and an entry
supplied for it refuses `unknown-member`. Its field values use this same
closed value grammar, so nested records, optionals and sequence elements may
contain records. A record's actual type SHALL conform to the field, parameter
or result's declared record type by FSpec FR-208's record specialization rule.
The record carries no object key, population or identity, and an object
`reference` tag cannot stand in for it. Two admitted records compare under
FR-208 by most-specific type and every effective field; JSON member order
does not affect the typed value.

A tuple value is `{"tuple":{"type":"<declaration identity>","components":[<value>, ...]}}`.
The outer object has exactly the `tuple` tag, and its payload has exactly
`type` and `components`. `type` is the exact checked declaration identity of
the nominal tuple type selected from the admitted model; `components` is an
array in the tuple declaration's positional order, with exactly one value for
each declared component. A missing payload member refuses
`invalid_runtime_input`/`missing-member`, an extra one `unknown-member`, a
`type` naming another declaration `wrong-value-kind`, and a component count
other than the declared arity `invalid-value`. Admission checks each value
against the declared type at that position using this same closed value
grammar, including nested references. It retains the tuple declaration
identity and component order. A tuple value is not a record and cannot be
supplied with named fields.

A clock place carries no data (FR-230 "Clock-typed positions"; FSpec
FR-415's data part). A record field, tuple position or union payload position
that is a clock entry (FR-531: a `Clock` or an alias of it, an
`Option<Clock>`, or a clock collection whose element holds no data) therefore
has no entry in `fields` or `components`. In the tuple and union forms, a
component is a position that carries data, and the declared arity counts only
those. A tuple with no such position has `"components": []`.

A payload-bearing union value is
`{"variant":{"type":"<declaration identity>","case":"<member>","components":[<value>, ...]}}`.
The outer object has exactly the `variant` tag. Its payload has exactly
`type`, `case` and `components`; `type` is the exact checked declaration
identity of the nominal union type, and `case` is one declared member name.
`components` contains exactly one value for each of the active member's
declared components, in declaration order. The nullary form
`{"variant":{"type":"<declaration identity>","case":"<member>"}}`
is the spelling for a member with no components, which includes a member
whose payload positions are all clock entries (FR-230-AC-63's `Armed`), and
has exactly `type` and `case`. A missing `type` or `case`, or a missing
`components` on a member that declares components, refuses
`invalid_runtime_input`/`missing-member`. `components` on a member that
declares none, or any other extra payload member, refuses `unknown-member`. A
`type` naming another declaration refuses `wrong-value-kind`. A `case` that
names no declared member (FR-360 item 9) and a component count other than the
active member's declared arity refuse `invalid-value`. Admission checks each
component against the corresponding declared type using this same closed value
grammar, including nested references. The admitted value retains the nominal
union identity, active member and ordered components. A union value is not a
record or tuple and cannot be supplied using either carrier's tag.

A record, tuple or payload-bearing union value with several defects refuses
the first in this order, which extends FR-360 item 9's order to these forms.
Each refusal is `invalid_runtime_input`:

1. a value tag other than the slot's tag, a payload that is not an object, a
   `type` or `case` that is not a string, or a record's `fields` that is not an
   object: `wrong-value-kind`;
2. a missing `type`, then a missing `fields` (record), `components` (tuple) or
   `case` (union): `missing-member`;
3. an extra payload member: `unknown-member`. A union payload's `components`
   is judged at step 6;
4. a `type` naming a declaration the slot does not admit: `wrong-value-kind`;
5. for a union, a `case` that names no declared member: `invalid-value`;
6. for a union, `components` missing on a member that declares components:
   `missing-member`; `components` present on a member that declares none:
   `unknown-member`;
7. for a tuple or union, a `components` that is not an array:
   `wrong-value-kind`;
8. for a tuple or union, a component count other than the declared arity:
   `invalid-value`;
9. the contained values: each component in declaration order, or the record's
   fields under check 6.5.

A **native payload value** is a String, a UUID, a Timestamp, a Bytes or a
JsonObject, the closed wire objects of FR-056's K2 canonical native payloads
and "Native Bytes, JsonObject and Duration". The Bytes object is
`{"kind": "bytes", "text": "00ff"}` and the JsonObject object is
`{"kind": "json_object", "text": "{\"a\":1}"}`, each with exactly the members
`kind` and `text`, the text being the canonical payload of FR-056 and no other
spelling; a noncanonical text refuses `invalid_runtime_input`/`invalid-value`
at the value, and a Bytes or JsonObject object in a field of another native
type, and the reverse, refuses `wrong-value-kind`. A Duration field holds the
quantity form over the unit `s`. They take that requirement's
spelling unchanged: the String object is `{"kind": "string", "text":
"ready"}`, whose `text` is any Unicode scalar sequence, the empty one
included; the UUID object is `{"kind": "uuid", "text":
"00112233-4455-6677-8899-aabbccddeeff"}`, whose `text` is 32 lowercase ASCII
hexadecimal digits in groups `8-4-4-4-12` with four ASCII hyphens, and the
Timestamp object is `{"kind": "timestamp", "nanoseconds": "0"}`, whose
`nanoseconds` is a signed count on FR-056's POSIX-epoch scale in the
signed-128 domain, spelled `0`, or an optional `-` then a nonzero digit and
more digits. A value object with a `kind` member is a payload object (the
native payload objects above and the Text, Decimal, Rational, Float and
Quantity objects below); every other
value is a single-tag object. A UUID object has exactly
the members `kind` and `text`, a String object exactly `kind` and `text`, a
Text object exactly `kind` and `text`, and a Timestamp object exactly `kind`
and `nanoseconds`. The payload is a JSON
string, never a JSON number, and the canonical text is the only accepted
spelling of a UUID or a Timestamp: admission never case-folds, trims, inserts
or removes a hyphen, strips a `urn:uuid:` prefix or braces, reads a calendar
or offset text, or accepts an `Integer` for a Timestamp or a `String` for a
UUID. A String payload is the decoded Unicode scalar sequence and has no
narrower grammar: admission retains it exactly and never normalizes, case-folds,
trims, truncates, escapes or repairs it, so the empty String, leading and
trailing whitespace, NUL and other control characters, noncharacters and
text that looks like a UUID all admit unchanged, and a composed and a
decomposed spelling of one character (U+00E9 and U+0065 U+0301) are two
different Strings. A String has no length limit of its own: the document byte
limit and the values-per-document setting are its only bounds. JSON escape
spelling (`\u00e9` or the literal character, a surrogate pair or the literal
character) belongs to the document reader and does not change the payload. The one text a document cannot carry is a lone UTF-16 surrogate
escape, and a document with one, or with bytes that are not UTF-8, is a
document the shared reader refuses and check 1.3 settles, before any value is
read. Only a String slot reads a String object and only a Text slot a Text
object; the object `key` of an object, a record's `type`, a variant `case`
and every member name are identities, not String or Text values. UUID admission accepts every 128-bit payload, Nil and Max
included, and retains the version and variant bits. A String, UUID, Timestamp,
Text, Decimal, Rational, Float or Quantity object counts as one value against
the values-per-document setting; the magnitude object inside a Quantity is
part of that value and counts nothing further.
Two admitted String, UUID or Timestamp values of one kind are equal exactly
when their canonical payloads are equal (FSpec FR-149; FR-056 for String,
whose payloads are equal when the scalar sequences are identical), so the
frame check (check 11) compares a String, UUID or Timestamp field by payload,
as it does a scalar. A Decimal is not compared by its payload: two Decimals
are equal by value, and a Text by its retained sequence, as stated below. Payload
objects use the same closed value grammar anywhere a value may stand: a
field, a parameter, a result, a record field, a present option and a
sequence element.

A **Text value** is the object `{"kind": "text", "text": "<any Unicode scalar
sequence>"}`, the value of a field, parameter or result of declared type
`Text[min, max; profile]` (FSpec FR-141; FR-056 admits that type from a scalar
type bound to `Text`). FR-056 and FSpec define no wire object for Text: the
K2 payloads are String, UUID and Timestamp. The Text object is this
grammar's own, spelled with the String object's members, so one envelope rule
reads every payload object. `Text` is a distinct type from `String`. Its
`text` is the decoded scalar sequence of the runtime text input, with the
String object's rules for JSON escape spelling, lone surrogate escapes and
bytes that are not UTF-8, which the document reader and check 1.3 settle
before any value is read. The value retains the sequence under the
declared profile, as FSpec FR-141 states: the scalar sequence itself under
`unicode-scalars`, its normalization under `nfc`, `nfd`, `nfkc` and `nfkd`,
and its UTF-8 bytes under `binary-utf8`. Its length is the profile length of
the retained sequence: the scalar count, or the byte count under
`binary-utf8`. Admission normalizes a supplied text under a normalizing
profile and never refuses it for being unnormalized; it never case-folds,
trims, truncates, escapes or repairs a text. The empty text is a Text value
exactly when the declared minimum is `0`. Two Text values of one declared
type are equal exactly when their retained sequences are equal (FSpec FR-141
and FR-149), so the frame check compares a Text field by its retained
sequence: under `nfc`, U+00E9 and U+0065 U+0301 are one value, and under
`unicode-scalars` they are two. Two documents holding those spellings give one
typed value.

A **Decimal value** is the object `{"kind": "decimal", "coefficient":
"<integer>", "scale": "<scale>"}`, the value of a field, parameter, result or
element of declared type `Decimal` or `Decimal[lo, hi; smin, smax; mode]`
(FSpec FR-140). It carries the members of FSpec FR-181's `decimal` form and
denotes `coefficient × 10^-scale`. `coefficient` is the signed coefficient in
FR-038's integer spelling; `scale` is the nonnegative scale, spelled `0` or a
nonzero digit then more digits, at most `4294967295` (FSpec FR-140's `u32`).
A Decimal object has exactly the members `kind`, `coefficient` and `scale`.
Admission retains the supplied coefficient and scale as the value's
representation (FSpec FR-140's retained representation), except as the
element of a set or bag, which is normalized (above). Two Decimal values are
equal exactly when their mathematical values are equal (FSpec FR-149), so
`{"kind": "decimal", "coefficient": "150", "scale": "2"}` and `{"kind":
"decimal", "coefficient": "15", "scale": "1"}` are one value with two
representations, the frame check compares a Decimal field by value, and the
two in one set or ordered set are duplicates. Membership in a declared
`Decimal[lo, hi; smin, smax; mode]` is FSpec FR-140's, decided by value, so
the supplied representation never decides it.

A **Rational value** is the object `{"kind": "rational", "numerator":
"<integer>", "denominator": "<integer>"}`, the value of a field, parameter,
result or element of declared type `Rational` or `Rational[nmin, nmax; dmin,
dmax]` (FSpec FR-205). Both members are in FR-038's integer spelling, and a
Rational object has exactly the members `kind`, `numerator` and
`denominator`. Admission reduces the supplied pair to FSpec FR-205's
normalized form (greatest common divisor 1, positive denominator, zero as
`0`/`1`) and retains only that form, wherever the Rational stands:
`{"numerator": "2", "denominator": "4"}`, `{"numerator": "-1", "denominator":
"-2"}` and `{"numerator": "1", "denominator": "2"}` are one value `1/2`, and
`0`/`-7` is `0`/`1`. A zero denominator is refused before normalization. The
declared bounds are checked on the normalized components, every inclusive
boundary value admitting (FSpec FR-039). Two Rationals are equal exactly when
their normalized components are equal, so the frame check compares a
Rational field by value.

A **Float value** is the object `{"kind": "float32", "bits": "<hex>"}` or
`{"kind": "float64", "bits": "<hex>"}`, the value of a field, parameter,
result or element of declared type `Float32` or `Float64`, with or without a
rounding mode (the mode governs operations, not a stored value). `bits` is the
IEEE 754 binary32 or binary64 bit pattern as exactly 8 or 16 lowercase
hexadecimal digits, big-endian (FSpec FR-181), and a Float object has exactly
the members `kind` and `bits`. Every bit pattern is a Float value: admission
retains the bits unchanged, never rounds, canonicalizes a NaN or merges a
signed zero. Two Floats of one width are equal exactly when their bits are
identical (FSpec FR-148 `bitIdentical`), so `+0` and `-0` are two values, two
NaNs are one value only with the same payload, and the frame check compares a
Float field by bits. A set, bag or ordered set holds Floats by the same
relation (FSpec FR-144).

A **Quantity value** is the object `{"kind": "quantity", "unit": "<unit>",
"magnitude": <magnitude>}`, the value of a field, parameter, result or element
of declared type `Quantity<u>` (FSpec FR-142). `unit` is the qualified name of
the declared unit `u`, and `magnitude` is a Rational object or a Decimal object
that denotes the quantity's exact rational magnitude, which has no declared
bound: a Decimal magnitude `{"kind": "decimal", "coefficient": "5", "scale":
"1"}` and a Rational magnitude `1`/`2` denote the same value. Admission reads
the magnitude by the rules of its own object and retains the exact value as the
normalized Rational, so a Quantity keeps no supplied representation. A
Quantity object has exactly the members `kind`, `unit` and `magnitude`. Two
Quantities are equal exactly when their unit and exact magnitude are equal
(FSpec FR-149), so the frame check compares a Quantity field by value.

Each of these objects denotes one FSpec FR-181 form, which fixes its meaning in
a state key: a String object the `string` form with its `text` as `value`, a
Rational object the `rational` form, a `float32` or `float64` object the form
of that name with the same `bits`, and a Quantity object the `rational` form
with `unit`, over the normalized magnitude. A quantity value has one state key
whatever magnitude spelling was supplied: the exact normalized rational with its
unit (`1.50` metre and `3`/`2` metre are the one key), and a Decimal magnitude is
accepted on read and normalized to that key.

A field, parameter or result of declared type `String` admits only a String
object, one of declared type `UUID` only a UUID object, one of declared
type `Timestamp` only a Timestamp object, and one of declared type `Text[min,
max; profile]` only a Text object, and one of declared type `Decimal` or
`Decimal[lo, hi; smin, smax; mode]` only a Decimal object, one of declared
type `Rational` or `Rational[nmin, nmax; dmin, dmax]` only a Rational object,
one of declared type `Float32` only a `float32` object, one of declared type
`Float64` only a `float64` object, and one of declared type `Quantity<u>` only
a Quantity object of unit `u`. A String, UUID, Timestamp, Text, Decimal,
Rational, Float or Quantity object fits no other declared type, and no other
form fits those eight. A Text
object does not fit a `String` slot and a String object does not fit a Text
slot. Admission checks a payload object in this order and
refuses the first defect found, at the nested value path and naming the
member where one is listed, with `invalid_runtime_input` (the closed set of
FR-056's runtime-input adapter; the kernel's construction classes are not
catalog codes):

1. A `kind` member that is not a JSON string (a number, `null`, an object)
   refuses `wrong-value-kind`, naming `kind`.
2. A `kind` string other than `string`, `uuid`, `timestamp`, `text`,
   `decimal`, `rational`, `float32`, `float64` and `quantity`
   (including a letter-case variant such as `String`, `UUID` or `Text`)
   refuses `invalid-value`,
   naming `kind`. The members of such an object are not examined.
3. A missing payload member of the object's kind refuses `missing-member`,
   naming `text` (String, UUID, Text), `nanoseconds` (Timestamp), the
   first missing of `coefficient` and `scale` (Decimal), the first missing of
   `numerator` and `denominator` (Rational), `bits` (Float) or the first
   missing of `unit` and `magnitude` (Quantity). So
   `{"kind":"uuid","nanoseconds":"0"}`,
   `{"kind":"string","nanoseconds":"0"}` and
   `{"kind":"text","nanoseconds":"0"}` refuse `missing-member` naming
   `text`.
4. An unknown member of the object's kind refuses `unknown-member`, naming the
   first in document order. Here `nanoseconds` on a String, UUID or Text
   object is unknown.
5. A payload member that is not a JSON string, including a bare JSON number
   (even `0`) or `null`, refuses `wrong-value-kind`, naming the member. A
   Quantity `magnitude` is the one payload member that is an object: any other
   JSON kind refuses `wrong-value-kind`, naming `magnitude`.
6. A payload kind that differs from the slot's declared type (a `float32`
   object in a `Float64` slot included), a payload object in a slot of any
   other declared type, a single-tag object (such as `{"integer": "5"}`) in a
   `String`, `UUID`, `Timestamp`, `Text`, `Decimal`, `Rational`, `Float32`,
   `Float64` or `Quantity` slot, a Quantity `unit` that is not the qualified
   name of the slot's unit, and a Quantity `magnitude` whose `kind` is neither
   `rational` nor `decimal` each refuse `wrong-value-kind`, naming `kind`,
   `unit` or `magnitude`. A String object whose text spells a
   UUID or a Timestamp is still a String object and fits only a `String`
   slot, and a Text object holding the same scalars as a String fits only a
   `Text` slot; no payload is read as another kind.
7. A UUID or Timestamp payload that is not canonical refuses `invalid-value`,
   naming the payload member, with the kernel class `noncanonical-payload`. A
   canonical Timestamp text outside the signed-128 domain refuses
   `invalid-value` with the kernel class `payload-out-of-domain`.
   Noncanonical text takes precedence over the range check. A Text payload
   whose profile length, measured on the retained sequence, lies outside the
   declared `[min, max]` refuses `invalid-value`, naming `text`, the declared
   bounds, the profile and the measured length; FSpec FR-141's text-length
   refusal maps to this cause as the kernel's payload refusals do (FR-056),
   and no value is produced. A String payload has no defect to refuse here,
   because every Unicode scalar sequence is a String. A Decimal
   `coefficient` not in FR-038's integer spelling, or a `scale` not spelled
   as above or above `4294967295`, refuses `invalid-value`, naming the
   member. A well-spelled Decimal whose value is not a member of the
   declared `Decimal[lo, hi; smin, smax; mode]` refuses `invalid-value`,
   naming the declared type and the supplied coefficient and scale; the
   spelling check takes precedence over membership. A Rational `numerator` or
   `denominator` not in FR-038's integer spelling, and a `denominator` of
   zero, refuses `invalid-value`, naming the member; a well-spelled Rational
   whose normalized numerator and denominator lie outside the declared
   `Rational[nmin, nmax; dmin, dmax]` refuses `invalid-value`, naming the
   declared type and the normalized pair, the spelling and zero-denominator
   checks taking precedence. A Float `bits` that is not exactly 8 (`float32`)
   or 16 (`float64`) lowercase hexadecimal digits refuses `invalid-value`,
   naming `bits`. A Quantity `magnitude` is then checked by this same order at
   the nested path `magnitude`, as a Rational object or a Decimal object with
   no declared domain.

A repeated member name in a document, a lone surrogate escape in a `text` and
bytes that are not UTF-8 are settled earlier, by check 1.3's shared-reader
rule, and never reach this order.

Invocation, format `filament.state.invocation/v1`:

```json
{
  "format": "filament.state.invocation/v1",
  "identity": {"authority": "agent-ix", "identity": "ix://example/config-version/invocation/changed-version"},
  "model": {"identity": "example/config-version"},
  "context": "ix://example/config-version/ConfigVersion",
  "operation": "attemptUpdate",
  "self": {"population": "ix://example/config-version/config_history", "key": "child"},
  "pre": {"identity": {"authority": "agent-ix", "identity": "..."}},
  "post": {"identity": {"...": "..."}},
  "parameters": {},
  "result": {"boolean": true},
  "created": [],
  "deleted": []
}
```

- `result` is a value or JSON `null`; `created` and `deleted` list
  `{population, key}` object references.
- `self` is an object reference for an operation of an object type, and JSON
  `null` for an operation of a state machine, whose receiver is the machine's
  context and has no object identity. The context is the one the `pre` and
  `post` snapshots hold (`contexts`), so the invocation names no instance.

`ClauseSelection` names the clause by its `QualifiedName` and one
observation: `Current { snapshot: DocumentRef, anchor, self: ObjectRef }`,
`PreCall { snapshot: DocumentRef, self: ObjectRef, parameters }` or
`Invocation { invocation: DocumentRef }` or `Context { invocation:
DocumentRef, side }`, where `DocumentRef` is the two
FR-001 labels, `side` is `pre` or `post`, `anchor` is `{kind, name}`, and
`parameters` maps each declared parameter name to a value in the snapshot
value form, as an invocation's `parameters` member does. `Context` selects the
invariant of a state machine over one side of an invocation: FSpec FR-208-AC-10
holds that invariant in the pre observation and separately in the post
observation of every invocation of the machine's operations, so a caller
selects each side and gets one verdict per selection. For a clause whose
receiver is a state machine's context, `self` of `Current` and of `PreCall` is
none. `ValueInvariants { snapshot: DocumentRef, invocation: Option<DocumentRef> }`
selects no clause: it admits one current snapshot and, when given, one
invocation, for the evaluation of the type-level invariants of every type over
every value they range over (FR-366). The snapshot is read as a `Current`
snapshot is, and its anchor is not compared with any clause's. The invocation
is read as an `Invocation` selection of a postcondition reads it: its `pre` and
`post` snapshots, the `contexts` they hold, the parameters and the result,
admitted by the same checks. Checks that name the selected clause do not apply to it: check 4 compares
the document's model with the package's model, since there is no clause alias;
check 5 has no clause receiver, and check 9's `self` tests do not apply, there being no `self`, but its context rule does: each `pre` and `post` snapshot of the invocation holds exactly one context entry for the one machine the invocation's `context` names (an entry whose machine is that machine or a specialization of it, as check 9 reads it), else `invalid_model_binding`/`wrong-context` naming that machine and the snapshot, or `invalid_runtime_input`/`duplicate-member` at the later entry; no context is required of any other machine, whatever invariants it has, and a context of another machine is validated by check 6 and ignored; check 11's frame check runs on the invocation as it does for a postcondition; and check 7's
required population is every population of the snapshot, there being no
population holding `self`. The invocation's `context` and `operation` are
checked only against the package: `context` names a state machine, an object type or a process of it, and `operation` one of its effective operations. The admitted value holds no clause
identity and no `self` object; it holds the current observation and, for an
invocation, the observations, parameters, result and contexts as an `Invocation`
selection admits them. `PreCall` is the
observation of a call before the operation runs: the snapshot is the
operation's pre state, and a precondition reads only that state, `self` and
the parameters (FR-104, FR-107), so it has no post snapshot, result or
delta.

## Behavior

Admission runs the numbered checks in order and stops at the first failing
condition, returning its one record. Inside a check, the conditions run in the
order listed. Where a check walks the document, it walks populations in
document order, objects in document order within a population, and fields in
the object type's declared field order, and it reports the first failing
object and field. After the last object, it walks a snapshot's `relationships`
entries in document order, and the instances of each entry in document order,
and then a `pre` or `post` snapshot's `contexts` entries in document order, each
entry's fields in the machine's exposed effective field order.
For each entry it runs checks 6.6 and 6.7, then for each instance of the entry
it runs checks 6.8 and 6.9, and it stops at the first failing condition with
its relationship and zero-based instance index. A defect of an earlier
instance or entry is therefore reported before one of a later instance or
entry, whatever check number each has.

A `Context` selection with `side` `pre` reads the same documents as a
precondition selected by `Invocation` (the invocation and its `pre` snapshot)
and skips the same members and checks, and additionally skips the invocation's
`parameters` (an invariant binds no operation parameter, FSpec FR-208): check
10 does not run for it. A `Context` selection with `side` `post` reads the
documents of a postcondition (the invocation and its `pre` and `post`
snapshots) and runs every check including check 11, because the post side is
evidence only of an invocation whose frame and delta hold. Its parameters and
`result` are validated as for a postcondition, and the clause reads neither.
Its observation is the selected side's snapshot, which roots the clause's
value paths (FR-107).

A precondition's input is the pre-call observation (FSpec FR-046-AC-7,
FR-208-AC-13). For a precondition selected by `Invocation`, the selected
documents are the invocation document and its `pre` snapshot only. Admission SHALL
read the invocation's `self`, `parameters` and `pre` members and that
snapshot. Admission SHALL neither require, read nor check the invocation's `post`,
`result`, `created` or `deleted` members or its `post` snapshot: checks 1,
3, 4, 6 and 10 skip them, and check 11 does not run. A missing, malformed or
out-of-frame post side therefore changes nothing. Its admitted observation
and verdict SHALL equal those of a `PreCall` selection over the same pre
snapshot, `self` and parameters.

The **read contexts** of a clause whose receiver is a state machine's
context are, in each snapshot the clause reads (the `pre` snapshot, and for a
postcondition or `Context` with `side` `post` the `post` snapshot too), the
`contexts` entries whose `machine` is the clause's machine or specializes it.
They are decided from the entries' `machine` member alone, before any check.

A **required population** is the population holding `self`, every
declared population of the package that a reference in a parameter of an
invocation or `PreCall` selection names in the pre snapshot, including one
nested in a record, present optional or sequence, and,
repeatedly, every population named by a `reference` value anywhere in a field of
any object of a required population, and every population named by an end of an
instance of a listed relationship whose other end names an object of a required
population, in the observations the clause reads, and every population the clause names by `M::P` ([FR-391](FR-391-name-a-population-in-a-state-clause.md)).
A required population absent from its snapshot is not marked `complete`. A
parameter reference naming no declared population makes no population
required; check 10 settles it. A statically `Reference<Clock>`-typed value
does not name a population member and adds no required population through
its target; its declared-place validation is independent of population
completeness.

1. Read check. For each selected document (the snapshot of `Current` or
   `PreCall`; the invocation and then its `pre` and `post` snapshots for a
   postcondition and for `Context` with `side` `post`; the invocation and then
   its `pre` snapshot for a precondition selected by `Invocation` and for
   `Context` with `side` `pre`):
   1. If no document is in its provision under the selected identity labels, then
      admission SHALL return `Incomplete` with `unavailable_observation`/
      `missing-required-artifact` (missing observation evidence is
      incomplete input, FSpec state contract).
   2. If the bytes exceed the document byte limit, then admission SHALL
      refuse `stage_limit_exceeded`/`input-bytes-exceeded` naming setting
      `observation.input_bytes`. A byte error from check 3's read or
      encoding is this refusal too (FR-259 B4).
   3. If the shared reader (FR-261) refuses the document's bytes, then
      admission SHALL refuse `invalid_runtime_input` with the catalog cause
      `invalid-value` at the document root (`document_pointer` only, no
      member field); admission never reads a member of such a document.
      If a document the reader reads holds a number with no exact RFC 8785
      spelling, by FR-056's rule, then admission SHALL refuse
      `noncanonical_wire`, with cause `inexact-integer` or
      `inexact-number` and the `document_pointer` of the first such
      number in document order. The rule
      covers every number of the document, including members admission
      does not otherwise read, such as an invocation's `post`, `result`,
      `created` and `deleted` under a precondition.
      If reading the document cannot reserve
      memory, then admission SHALL refuse
      `resource_exhausted`/`allocation-failed`, carrying the bytes requested
      (FR-259 B6). This check comes before any member is read.
   4. If `format` is not the expected format, then admission SHALL refuse
      `unknown_wire`/`unsupported-wire`.
   5. If a required member is missing (for a precondition selected by
      `Invocation` and for `Context` with `side` `pre`, `post`, `result`,
      `created` and `deleted` are not required, and for the latter
      `parameters` is not either), then admission SHALL refuse
      `invalid_runtime_input`/`missing-member`, naming the first missing
      member in the member order above.
   6. If an unknown member is present, then admission SHALL refuse
      `invalid_runtime_input`/`unknown-member`, naming the first in document
      order.
   7. If a label of the document's identity is empty or consists only of
      Unicode `White_Space` scalars, then admission SHALL refuse
      `invalid_source_identity`/`blank-label`. Within this check, the labels
      are checked in the order `authority`, `identity`, and field `label`
      names the first blank one.
2. Selection form check. If `Current` selects a precondition or postcondition,
   `PreCall` selects an invariant or a postcondition, or `Invocation` an
   invariant, then admission SHALL refuse `wrong_snapshot`/
   `wrong-observation`. A `Context` selection of anything but an invariant
   whose receiver is a state machine's context, an invariant of a state
   machine selected by `Current`, `PreCall` or `Invocation`, a `Current` or
   `PreCall` selection that names a `self` for a machine clause, and a `Current`
   or `PreCall` selection of an object-receiver clause that names none, each
   refuse `wrong_snapshot`/`wrong-observation`.
3. Observation role and anchor check. If the current snapshot does not say
   `current`, a `PreCall` snapshot does not say `pre`, an invocation's
   `pre` snapshot does not say `pre`, or (for a postcondition, or a `Context`
   selection with `side` `post`) its `post` snapshot does not say `post`, then admission SHALL refuse `wrong_snapshot`/
   `wrong-observation`. If the current snapshot's `anchor` differs from the
   selection's, then admission SHALL refuse `wrong_snapshot`/`wrong-anchor`,
   naming both.
4. Model check. If a selected document's `model` differs from the package's model
   selection for the clause's alias, then admission SHALL refuse
   `invalid_model_binding`/`wrong-model-selection`.
5. Operation check. If the clause's receiver is an object and an
   invocation's `context` or `operation` differs from the clause's, then
   admission SHALL refuse `wrong_snapshot`/`wrong-invocation`. If the clause is
   a state machine's invariant, precondition or postcondition and the
   invocation's `context` is neither the clause's machine nor a
   specialization of it, or its `operation` is not an effective operation of
   that machine, or (for a precondition or postcondition) is not the clause's
   operation, then admission SHALL refuse `wrong_snapshot`/
   `wrong-invocation`. An invariant names no operation, so `Context`
   accepts any effective operation of the machine (FSpec FR-208-AC-10: every
   invocation of every operation). If a `pre` or `post` snapshot of the invocation
   names an `invocation` whose two labels differ from the selected
   invocation's own identity, then admission SHALL refuse `wrong_snapshot`/
   `wrong-invocation`, naming that snapshot, the selected invocation's
   identity and the one the snapshot names, `pre` before `post`. A snapshot
   that names none is not checked, and a `PreCall` selection has no
   invocation to compare.
6. **Populations and values**, per object of the selected documents in walk
   order:
   1. If the population names no population of the package, or the object's
      type is not one of its member types (FR-084), then admission SHALL
      refuse `invalid_runtime_input`/`wrong-role-mapping`.
   2. If the object's type declares a set, bag or ordered-set field whose
      element type is, or contains at any depth, a population (not a value,
      so a type with no FSpec FR-181 form), then admission SHALL refuse
      `unknown_required_feature`/`unsupported-feature` at that field.
   3. If an object's key repeats an earlier key of its population, then
      admission SHALL refuse `duplicate_object`/`duplicate-identity`, naming
      the later object, regardless of its type identity or field values.
   4. If a declared field is missing, then admission SHALL refuse
      `invalid_runtime_input`/`missing-member`; if an undeclared field is
      present, `invalid_runtime_input`/`unknown-member`. The refusal's
      `path` is the RFC 6901 pointer of the field: for a missing field the
      pointer of the absent member (`/populations/P/objects/O/fields/NAME`),
      not that of the containing object, so the pointer says what is missing.
   5. For each field in declared order: if the value's kind does not fit the
      declared type, then admission SHALL refuse `invalid_runtime_input`/
      `wrong-value-kind`; if an integer is not in FR-038's spelling, or lies
      outside its `Int[lower, upper]` (such as `"1001"` for
      `versionNumber`), then admission SHALL refuse `invalid_runtime_input`/
      `invalid-value`. A `reference` value fits a declared `Reference<T>`
      exactly when its target object's type conforms to `T` (FSpec FR-151:
      the same type, or a chain of declared supertypes leads from it to
      `T`). For `Reference<Clock>`, the document reader instead checks the
      target against the selected model's declared clock places as specified
      above; the object-conformance rule continues to apply to every ordinary
      object reference.
      For a record value, admission SHALL resolve its `type` to an admitted
      record declaration, check conformance to the expected record type,
      require exactly its effective data fields, and validate each field value
      under that field's declared type. A missing field refuses
      `missing-member`, an extra field `unknown-member`, an incompatible
      record type or value tag `wrong-value-kind`, and a malformed scalar
      payload `invalid-value`, all under `invalid_runtime_input` at the
      nested value path. A String, UUID, Timestamp, Text, Decimal, Rational, Float
      or Quantity object is checked by the payload rule above. The same rule applies to operation parameters and
      results in check 10.
      Inputs are refused, outputs are evidence: this refusal applies to
      every current snapshot, every pre snapshot and every operation
      argument. A postcondition invocation's post snapshot is what the
      subject produced, so, when the caller selects post-state witnessing
      (`ObservationLimits::post_state` is `Witness`), an integer in it
      outside its declared `Int[lower, upper]` is not refused. Admission SHALL
      admit the exact integer, never coerced or clamped.
      Admission SHALL report it as an out-of-range observation naming the object, the
      field (its declaring object type and name), the declared range and the
      observed value, in walk order, with the element's position when the
      field is a sequence, set, bag or ordered set: for every kind, the
      element's index in the supplied array, never its written order. For a
      nested record field it SHALL also retain
      the FR-207 field, option-value and index steps through the record to
      the integer. An out-of-range element of a post-state sequence
      field is evidence in the same way. The field's declared range is part
      of the operation's contract, so the observation is the witness of a
      violation; the caller settles it. A post-state value of the wrong
      kind, not in FR-038's spelling, or a String, UUID, Timestamp, Text, Decimal,
      Rational, Float or Quantity object that fails the payload checks above (a
      Text outside its declared length and a Decimal or Rational outside its
      declared domain included) is
      still refused. The default is
      `Refuse`, under which every snapshot refuses, and a `Frame` run's
      post snapshot always refuses. A clause that compares or orders the
      field, or does arithmetic on it, evaluates over the exact integer;
      only a value admission recorded as out of range is exempt from the
      evaluator's declared-type check, and any other operand outside its
      type is still an internal fault.
   6. If a `relationships` entry lacks a member, then admission SHALL refuse
      `invalid_runtime_input`/`missing-member`, naming the first missing of
      `relationship`, `complete` and `instances`. If an entry holds an unknown
      member, then admission SHALL refuse `unknown-member`. If `complete` is
      not a boolean or `instances` is not an array, then admission SHALL
      refuse `wrong-value-kind`.
   7. For each entry: admission SHALL decide FR-364's extent conditions 1 and 2
      at the entry: a `relationship` that names no navigation relationship of
      the package (a connection and an unknown identity included) refuses
      `invalid_runtime_input`/`wrong-role-mapping`, except that when the
      `call.relationships` correlation selection is active, an unknown
      relationship declaration refuses `invalid-request` at that reference's
      exact member path after snapshot read and before resolver evaluation. A
      second entry for one
      relationship refuses `invalid_runtime_input`/`conflicting-identity` at
      the later entry.
   8. For each instance of an entry, in document order: if a member of the
      instance or of `source` or `target` is missing or unknown, then
      admission SHALL refuse `missing-member` or `unknown-member`, and a
      non-string `population` or `key`, `wrong-value-kind`. If an end's
      `population` names no population of the package, then admission SHALL
      refuse `invalid_runtime_input`/`wrong-role-mapping`, `source` before
      `target`. If an end names an object the snapshot lists, and that
      object's type does not conform to the relationship's end type, then
      admission SHALL refuse `invalid_runtime_input`/`wrong-value-kind`,
      naming the relationship, the instance and the end (FR-364 condition 3).
      `positions` is a recognized relationship-instance member defined by
      FR-364. Its value SHALL be an object whose only keys are `source` and
      `target`, and each value SHALL be a canonical `U64String`; a wrong value
      kind refuses `wrong-value-kind` at the malformed member, a noncanonical
      or out-of-range spelling refuses `invalid-value`, and an unknown key
      refuses `unknown-member`, each at its exact pointer. These wire-shape
      checks follow condition 3's end-type check and precede FR-364 condition
      4's repeated-instance check; condition 5's semantic position checks
      follow condition 4. An end naming a key the snapshot does not list is
      not decided here; checks 7 and 8 decide it.
   9. If an instance repeats an earlier instance of its entry and the
      relationship's two ends do not both declare `unique: false`, then
      admission SHALL refuse `invalid_runtime_input`/`conflicting-identity`
      at the later instance (FR-364 condition 4). After that condition admits
      this instance, FR-364 condition 5 decides its ordered-end positions
      before admission advances to the next instance. No instance count is
      compared with an end's multiplicity bounds: a count outside `[lower,
      upper]` admits, and navigation refuses it (FR-364).
   10. If a snapshot says `current` and holds `contexts`, then admission SHALL
       refuse `invalid_runtime_input`/`unknown-member` naming `contexts`: a
       current observation names no invocation, so it holds no context. For
       a `contexts` entry of a `pre` or `post` snapshot, in document order:
       if `contexts` is not an array, or `machine` is not a string or `fields`
       not an object, then admission SHALL refuse `wrong-value-kind`; if
       `machine` or `fields` is missing, `missing-member`, naming the first
       missing in that order; if another member is present, `unknown-member`.
   11. For each entry: if `machine` names no state machine of the package (an
       object type, a process, a record value type or an unknown identity
       included), then admission SHALL refuse `invalid_runtime_input`/
       `wrong-role-mapping`; if an earlier entry of the snapshot names the
       same machine, then admission SHALL refuse `invalid_runtime_input`/
       `duplicate-member` at the later entry (FSpec FR-208: one context per
       machine in an observation).
   12. For each entry, over the machine's effective fields in exposed
       effective field order: if the machine declares a set, bag or
       ordered-set field whose element type is, or contains at any depth, a
       population (not a value, so a type with no FSpec FR-181 form), then
       admission SHALL refuse
       `unknown_required_feature`/
       `unsupported-feature` at that field; if a declared field is missing,
       `invalid_runtime_input`/`missing-member` naming it; if a field of
       `fields` is not an effective field of the machine, `unknown-member`
       naming the first in document order (a member named `state` or
       `transitions` is such a field unless the machine declares it); and,
       for each field in order, the value rules of check 6.5 apply to its
       value unchanged: kind fit, integer spelling and range, a record's
       effective fields, the payload order for String, UUID, Timestamp, Text,
       Decimal, Rational, Float and Quantity objects, and the nested path, which here starts at the context (root
       the machine, then the field). A reference value fits a `Reference<T>`
       field by the conformance rule of 6.5, and its target is resolved in
       check 8 against the objects of the same snapshot, except that a
       `Reference<Clock>` target is checked against declared clock places
       under the same rule as an object field. The post-state
       range witness of 6.5 applies to a context field of a `post` snapshot
       exactly as to an object field, and `OutOfRange` names the machine, the
       field, the declared range and the observed value.
7. Completeness check. If a required population is not marked `complete`, then
   admission SHALL return `Incomplete` with `incomplete_population`/
   `incomplete-scope`, naming the first such population in walk order. A
   required population with no row at all in the snapshot is a missing row, not
   an open extent, and returns `Incomplete` with `incomplete_population`/
   `missing-required-artifact` (FSpec FR-153-AC-14) naming that population; a
   listed row not marked `complete` keeps `incomplete-scope`. The first required
   population in walk order that is unlisted or not complete is the one named,
   with the cause of its own kind. This rule is about a required **population**;
   an unlisted relationship extent is not a population and keeps
   `incomplete-scope` when a clause reads it (FR-364, below).
   Admission SHALL skip the dangling check over an incomplete population.
   A `reference` value in a field of a read context also makes the population it names required, as a reference value in an
   object field does, because a context has no population of its own to mark
   complete or incomplete.
   An instance end that names a key its population does not list, where the
   population is not marked `complete`, also returns `Incomplete` with
   `incomplete_population`/`incomplete-scope` naming that population, because
   the end has no object to give the type component of its reference key; the
   first such end in walk order is named, after the populations above. (An end
   naming a listed key of an incomplete population admits.)
   An extent's own `complete` flag is not decided here: an entry with
   `"complete": false`, or an unlisted relationship, admits, and navigation
   returns `incomplete_population`/`incomplete-scope` when a clause reads it
   (FR-364).
8. Closure check. Admission SHALL tolerate a stored reference outside object
   closure only when its static type is `Reference<Clock>` and its target
   identity denotes a clock place declared by the selected model for the
   named owner instance and selectors. If such a typed reference names an
   undeclared clock place, admission SHALL refuse `dangling_reference`/
   `absent-target-in-complete-population`, naming the document, owner
   population and object, field and nested value path, and the target
   identity; it SHALL admit no observation and return no truth value.
   This exception does not relax any ordinary object-reference dangling
   check. If an ordinary object `reference` value names a key absent from its complete
   population, then admission SHALL refuse `dangling_reference`/
   `absent-target-in-complete-population`, naming the first such reference
   in walk order and its population. After the `reference` values, an instance
   end that names a key absent from its complete population refuses the same
   way, naming the relationship, the instance index, the end and the key and
   population; instances are walked as in check 6 and the ends of one instance
   are checked `source` before `target`. After the instance ends, a `reference` value in a field of the context the
   clause reads (a read context), `pre` before `post`, refuses the same way, naming
   the machine, the field path and the key and population, in effective field
   order. With check 7's rule for an end in an
   incomplete population, no stored end lacks an object: every admitted
   instance is a triple of full references, because only the object supplies
   the type component of its reference key (FR-364). The `resolve` of every
   stored end is therefore `present`; `dangling` and `undecidable` belong to
   model-layer extents. Checks 7 and 8 read the same `complete` flags the
   manifest rows carry.
   After the last closure condition, and so only once checks 7 and 8 have found
   every required population complete and every reference closed, and before
   check 9 resolves `self`, admission SHALL check each `subsets` the model
   declares (FSpec FR-151) over the admitted field values: for an object whose
   type conforms to the declaring type, every element of the subsetting
   field's value SHALL be among the elements of the subsetted field's value. An
   element is a whole typed value: an option contributes its payload and a
   collection each of its elements; an object reference is compared by its
   object, and any other element by every part of its value (every field of a
   record, the variant and payload of a union, a scalar), so `Pair(a: 1, b: 2)`
   and `Pair(a: 2, b: 1)` differ, and a nullary
   union member is one element. The check uses the population admission's
   stage-local discrete visit count, one definition for every route. Each
   candidate member is counted before its subsetting value is compared. A
   denied next visit returns the common `StopRecord` with setting, bound,
   needed count and member position before any comparison. The first violation
   is the result, `invalid_runtime_input`/
   `subsetting-violation` naming the object, the subsetting field and the
   subsetted field. The first-failure order is fixed per route:
   - Snapshot admission (a `current` snapshot, an initial state, a pre-call
     snapshot and an invocation's pre and post snapshots): populations in
     document order, objects in document order within a population, the
     subsetting fields of an object in ascending declaration key (the order of
     the declaration keys, not of the source text), and the elements of a field
     in its declared order. For an invocation the pre snapshot is checked, then
     the post snapshot, both after every required completeness check, every
     reference closure and the context closure of both. With two violating
     objects listed `z` then `a`, the result names `z`.
   - Binding admission (a population argument or a qualification vector):
     members in ascending reference-key order (FR-403-AC-8), fields as above.
     With two violating members listed `z` then `a`, the result names `a`.
   The limit source is owner-specific. Binding admission uses the caller's
   population admission limits cumulatively across its populations. Clause,
   initial and direct-invocation admission use the published population
   admission defaults with the caller's `ancestor_steps`, shared by an
   invocation's pre and post snapshots. These counts remain discrete and do
   not form a per-binding accounting protocol.
   `invalid_runtime_input`/`subsetting-violation` naming the object, the
   subsetting field and the subsetted field.
9. Self and context check. If the clause's receiver is an object and the
   selected self object is absent from the current snapshot, from the pre
   snapshot, or (for a postcondition) from the post snapshot, then
   admission SHALL refuse `invalid_runtime_input`/`wrong-role-mapping`. If
   the clause's receiver is an object and an invocation's `self` is `null`,
   then admission SHALL refuse
   `invalid_runtime_input`/`wrong-value-kind`. For a clause whose receiver is a state machine's
   context, admission checks first that the invocation's `self` is JSON
   `null`, else refuses `invalid_runtime_input`/`wrong-value-kind`; then, for
   each observation the clause reads (the `pre` snapshot of a precondition and
   of a `Context` selection with `side` `pre`; the `pre` and then the `post`
   snapshot of a postcondition and of a `Context` selection with `side`
   `post`), the read contexts of that snapshot: if there is none, then admission SHALL refuse
   `invalid_model_binding`/`wrong-context` naming the machine and the
   snapshot; if there are two (a machine and one of its specializations both
   listed), then admission SHALL refuse `invalid_runtime_input`/
   `duplicate-member` at the later entry (FSpec FR-208: exactly one context in
   each observation). The context found is the clause's `self`; a context of
   another machine in the snapshot is validated by check 6 and then ignored.
   A context is never marked incomplete: a snapshot that lists no context of
   the machine is refused here, not returned `Incomplete`.
10. Parameters and result check. If an invocation's or a `PreCall`
    selection's `parameters` lack a declared `required`
    parameter or hold an undeclared one, then admission SHALL refuse
    `invalid_runtime_input`/`missing-member` or `unknown-member`. An `optional`
    parameter (FR-056, FSpec FR-154 "Operation parameter presence") has type
    `Option<X>`: its value is `{"absent": {}}` or `{"present": V}`, `V` a value
    of `X`, and a `parameters` member that omits it is admitted as
    `{"absent": {}}`. A bare `X` value at an `optional` parameter is
    `wrong-value-kind` there, as it is at an optional field. A writer that
    restates an invocation's parameters writes an omitted `optional`
    parameter as `{"absent": {}}`, so one invocation has one written form; if a value
    does not fit its declared type, `wrong-value-kind` or `invalid-value`, by
    check 6's value rule. For a postcondition, if the result member is `null` for an
    operation that declares a result, or a value for one that declares none,
    then admission SHALL refuse `invalid_runtime_input`/`missing-member` or
    `unknown-member`. A `PreCall` selection carries no result. A reference
    value, including one nested in a record, optional or sequence, resolves
    against the pre snapshot's objects for a parameter (the
    `PreCall` snapshot, or the invocation's `pre`) and against the post
    snapshot's for a result. If one names a key absent from its complete
    population, or names a population that snapshot does not list (a
    population the package does not declare included), then
    admission SHALL refuse `dangling_reference`/
    `absent-target-in-complete-population`, naming it and its population
    (check 8's closure rule). If an argument of a `PreCall` or `Invocation`
    selection, or a result that admission reads, violates a unit bound on its
    parameter or on the operation's result (FSpec FR-154 "Unit bounds"), then
    admission SHALL refuse `invalid_runtime_input`/`invalid-value`, naming the
    parameter (or the result), the constraint, its keyword and its bound, at
    `/parameters/NAME` (or `/result`), whichever clause is selected. The
    parameters and result are those the type the operation is invoked on and
    its supertypes declare; for a state machine that type is the one the
    invocation's `context` names.
    A state-machine context field is bounded as an object field is: a context
    entry whose field holds a quantity beyond a unit bound SHALL refuse
    `invalid_runtime_input`/`invalid-value`, naming the snapshot, the entry, the
    machine, the field, the constraint, its keyword and its bound, at
    `/contexts/N/fields/NAME`, on the `pre` and the `post` side; a post value
    admitted under `PostStateRange::Witness` is the successor's and is not refused
    here. A unit bound applies whichever type node of the package carries it
    (FSpec FR-154 "Unit bounds"), and reaches the fields a record inherits and each
    value of a map.
11. Frame and delta check. For an invocation selected for a postcondition or
    by `Context` with `side` `post`, admission SHALL run the frame
    check (`enforce_frame` through `admit_invocation`, with the operation's
    `OperationEffect`, FR-103) once per population, in the pre snapshot's
    population document order and then any population only in the post
    snapshot, in its document order. `admit_invocation` admits one
    population per call, so admission calls it per population and reports
    the first population's first violation. For a population present in
    only one of the two snapshots, admission SHALL pass an empty document
    (no objects) for the missing side, so its objects are creations or
    deletions. The check SHALL compare every declared field of every
    surviving object, scalar, reference and record alike. The frame check SHALL
    compare a changed record value by its most-specific type and the fields
    exposed after FSpec FR-150 normalization, under FSpec FR-208. The frame
    check SHALL decide whether a field changed by comparing the pre and post
    values as admitted typed values under the equality of the field's
    declared type, never the document's raw JSON: JSON member order,
    whitespace, escape spelling and a supplied spelling that admission
    normalizes are no change. The equality of each declared type is: `Boolean`
    the same truth value; `Int[lo, hi]` the same integer; `String` the same
    scalar sequence, with no normalization; `Text[min, max; profile]` the same
    retained sequence under that profile (FSpec FR-141), so U+00E9 and U+0065
    U+0301 are one value under `nfc`, `nfd`, `nfkc` and `nfkd` and two under
    `unicode-scalars` and `binary-utf8`; `UUID` and `Timestamp` the same
    canonical payload; `Rational[..]` the same normalized numerator and
    denominator; `Float32` and `Float64` identical bits, so `+0` and `-0` and
    two NaN payloads are changes; `Quantity<u>` the same exact magnitude; `Reference<T>` the same population and key; `Option<T>`
    both absent, or both present with equal contents; `Sequence<T>` the same
    length with equal elements in order; `Set<T>` the same members and
    `Bag<T>` the same members with equal multiplicities, whatever their
    array order; `OrderedSet<T>` equal elements in the same order; a record the same most-specific type
    and equal effective fields; a variant the same case and, where it carries
    one, an equal payload. The frame check SHALL apply the
    selected FSpec FR-013 and FR-340 frame grant to
    the changed declared object field. A record value's member comparison
    detects changes to that field without introducing another frame grant.
    Within one population it SHALL report the first violation in this
    order, which is `enforce_frame`'s:
    1. walking the post snapshot's objects in ascending key order: an object
       absent from the pre snapshot that `creates` does not grant, or a
       surviving object whose most-specific type differs between pre and
       post (`FrameTypeChanged`; no frame authorizes a retype):
       `frame_violation`/`unauthorized-change`;
    2. an object of the pre snapshot absent from the post snapshot that the
       frame's `deletes` does not grant, in ascending key order:
       `frame_violation`/`unauthorized-change`;
    3. a changed field of a surviving object outside `modifies`, objects in
       pre document order and fields in ascending `DeclarationKey` order
       (`enforce_frame`'s `BTreeSet`, `fsl-semantics/src/model/
       population.rs:1488-1490`): `frame_violation`/`unauthorized-change`;
    4. over that population's entries of `created` and `deleted`: a repeated
       identity in either, an identity in both, then a list that differs
       from the computed one: `population_delta_mismatch`/
       `delta-disagreement`.
    5. once, after every population, over relationships rather than
       objects. If a relationship that both snapshots list with
       `"complete": true` is not in the frame's `modifies`, and an instance's
       count differs between the pre and post extents, then admission SHALL
       refuse `frame_violation`/`unauthorized-change` for the first such
       instance, naming the relationship, the instance and whether it was
       `added` or `removed`. Relationships are walked in ascending
       `DeclarationKey` order and instances in ascending order of source then
       target reference key. A `Frame` run (FR-115) reports the refusal as the
       evaluated `Link` change of its frame witness. An instance with an end at an object the
       invocation's `deleted` lists is left out, because a deleted object's
       links go with it as its fields do. An instance with an end at a
       created object is an added instance and needs the grant: unlike a
       created object's own fields, a link also changes what the object at
       its other end navigates to, and `creates` grants only the new object. A
       relationship that is not listed complete in both snapshots is not
       compared, because the snapshots do not say whether it changed.
    6. once, after the relationships, for a state machine clause: the pre
       and the post context (the read contexts of check 9) are compared field by field in the
       machine's exposed effective field order, as admitted typed values under
       the equality of the field's declared type, as an object's fields are. A
       pre context and a post context of different most-specific machines are
       a retype, which no frame authorizes: it refuses `frame_violation`/
       `unauthorized-change` naming both machines, before any field is
       compared. A
       changed field that the operation's frame does not grant in `modifies`
       (FSpec FR-013 and FR-340) refuses `frame_violation`/
       `unauthorized-change`, naming the machine and the field. A context
       needs no `creates` or `deletes` grant and has no entry in `created` or
       `deleted`.

- Admission SHALL read no path, environment variable, clock or search
  location. The same package, provisions, selection and limits SHALL give
  the same result.
- The document reader is a string edge (ADR-012 §9): `format`,
  `observation`, `anchor.kind`, member names and value tags are converted
  once, at read, to closed enums or typed identities.
- Value validation SHALL use an explicit work stack, walking populations
  and objects in document order, then relationship entries and their
  instances in document order, then context entries and their fields in
  that order, record fields in exposed effective field
  order and sequence, set, bag and ordered-set
  elements by ascending index. It SHALL count the record, each option
  wrapper, each sequence, set, bag and ordered set and each contained value
  against the
  declared values-per-document setting (a context entry counts as one value,
  and each of its field values as it would in an object), and stop at that limit before the next
  value with `stage_limit_exceeded`/`node-count-exceeded`, naming the
  setting `observation.values`, the bound and the count the next value would
  have reached (FR-255); finite recursive record
  declarations therefore admit only finite
  supplied values within the byte and value limits, with no call-stack or
  schema-depth limit. A nested refusal SHALL carry its exact FR-207 `field`,
  `option_value` and `index` steps from the root object or invocation binding.
  Invariant evaluation follows FSpec FR-208-AC-10 after admission, once for
  each reachable record value, with the same path; admission does not turn a
  false invariant into an input refusal.
- Admission re-runs the model walks of the selected domain packages. A
  ceiling of `ModelNormalizationLimitsV1` reached there refuses
  `resource_exhausted` with the compile path's cause (FR-255 Behavior 1).
- Every code and cause above is in FSpec `native-diagnostics.md`.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-106-AC-1 | The healthy-parent current snapshot above, selected with anchor `handler validate` and `self` = `child` for `ParentOrder`, admits: one observation with population `config_history` complete, objects `root` and `child` with `versionNumber` 1 and 2, `child.parent` present and naming `root`, and the snapshot's identity retained. Re-serializing the document with other whitespace and member order gives the same admitted value. Over a package variant where `Sub` specializes `ConfigVersion` and a second population `archive` has member type `Sub`, the same snapshot with `child.parent` naming `k`, a `Sub` object of a complete `archive`, admits with `child.parent` naming `k` typed `Sub`. | Test |
| FR-106-AC-2 | The changed-version invocation (pre: `child` at 2; post: `child` at 4; result `true`; no parameters, created or deleted) selected for `VersionAdvances` admits, with the pre and post observations distinct and `result` true; the advanced-version invocation (post: `child` at 3; result `true`) and the unchanged-version invocation (post: `child` at 2; result `false`) admit the same way with their own results. Admission reads the change against the frame only: each of the three changes only `versionNumber`, so none refuses, whatever the postcondition then decides. | Test |
| FR-106-AC-3 | Each condition of checks 1 to 6, 9 and 10 has one case that fails only it and returns exactly its code and cause, as TC-465 lists: among them an absent document, a 1 MiB + 1 byte document, bytes the shared reader refuses (`invalid_runtime_input`/`invalid-value` at the document root), `format` `native-state-input/1` (`unknown_wire`/`unsupported-wire`), a missing `populations`, an extra member, a blank `authority`, `Current` selecting `VersionAdvances`, a `pre` document selected as current, anchor `handler other`, another model identity, operation `other`, an unknown population, a duplicate `root` key regardless of its type identity or field values (`duplicate_object`/`duplicate-identity`), a field typed a set of `String`, `versionNumber` `{"boolean": true}`, `"01"`, `"-1"` and `"1001"`, `self` = `ghost`, a `result` of `null` for `attemptUpdate`, an object of a type that is not a member type of its population, a missing declared field, an undeclared field, `child.parent` naming an object of a type unrelated to `ConfigVersion` (`wrong-value-kind` at `child`, `parent`), and, for an operation `probe(target: ConfigVersion)` with no result, a missing, an unknown and an ill-typed parameter, and a result value on an invocation selected for a postcondition on `probe` (a precondition selected by `Invocation` reads no result, AC-9). | Test |
| FR-106-AC-4 | The incomplete-population snapshot (`complete: false`, `child.parent` naming `missing`) gives `Incomplete` with `incomplete_population`/`incomplete-scope` and no dangling refusal; the same snapshot with `complete: true` gives `Refused` with `dangling_reference`, naming `missing` and `config_history`. A second, incomplete population that no reference value names does not make a healthy case incomplete. | Test |
| FR-106-AC-5 | The forbidden-parent-change invocation (post sets `child.parent` absent) refuses `frame_violation`/`unauthorized-change` naming `child` and `parent`. A package whose `attemptUpdate` frame modifies only `parent`, with an invocation that changes only `versionNumber`, refuses `frame_violation`/`unauthorized-change` naming `versionNumber` (a scalar field). An invocation declaring `created: [child]` refuses `population_delta_mismatch`/`delta-disagreement`. A post snapshot that adds a population `archive` absent from the pre snapshot, holding `a1`, refuses `frame_violation`/`unauthorized-change` naming the creation of `a1` (the pre side is an empty document). | Test |
| FR-106-AC-6 | Running admission twice over the same inputs gives equal results, and admission builds its result without reading the filesystem (the provisions are in-memory maps; a test with no files on disk passes). | Test |
| FR-106-AC-7 | Multi-defect documents report the first defect by the order above: a document with a lone surrogate escape that also adds an unknown member refuses `invalid-value` at the document root; a snapshot with `root.versionNumber` `"-1"` and `child.versionNumber` `"1001"` refuses `invalid-value` at `root`; an invocation whose post both deletes `root` and changes `child.parent` refuses the deletion; over a package where `Sub` specializes `ConfigVersion`, an invocation whose post changes `child`'s type to `Sub` and deletes `root` refuses the type change, naming `child`; an invocation whose pre and post list `archive` before `config_history`, with a change outside the frame in each, refuses naming the `archive` object; a snapshot whose `authority` and `identity` are both blank refuses `invalid_source_identity`/`blank-label` with `label` `authority`. | Test |
| FR-106-AC-8 | Over TC-466 step 3's `probe` unit, `PreCall { snapshot, self: a, parameters: {target: a} }` over the chain `a -> b -> c` pre snapshot, selected for `ReachesTarget`, admits one pre observation, `self` `a`, the parameter `target` naming `a`, no post observation, result or delta, and runs no frame check. The same selection for `VersionAdvances` refuses `wrong_snapshot`/`wrong-observation`; with a snapshot that says `post` it refuses `wrong_snapshot`/`wrong-observation`; with no `target` it refuses `invalid_runtime_input`/`missing-member`; with `target` naming `ghost`, absent from the complete `config_history`, it refuses `dangling_reference`/`absent-target-in-complete-population`; over the same unit in a package variant where `Sub` specializes `ConfigVersion` and a second population `archive` has member type `Sub` (so `config_history` stays the one population covering `ReachesTarget`), `target` naming `a1` in `archive`, which the snapshot lists with no objects and marks `complete: false`, and which no field of `a`, `b` or `c` reaches, returns `Incomplete` with `incomplete_population`/`incomplete-scope` naming `archive`; with its snapshot marked `complete: false` it returns `Incomplete` with `incomplete_population`/`incomplete-scope`. In that variant, `target` naming a `Sub` object of a complete `archive` admits, typed `Sub`. Over the base `probe` unit plus an object type `Other` unrelated to `ConfigVersion` and a population `others` over it, `target` naming an `Other` object of a complete `others` refuses `invalid_runtime_input`/`wrong-value-kind`; over the variant plus an operation `probeSub(target: Sub)` on `ConfigVersion` and a precondition on it, `PreCall` with `target` naming `a` refuses `invalid_runtime_input`/`wrong-value-kind`. | Test |
| FR-106-AC-9 | The forbidden-parent-change invocation (its post sets `child.parent` absent, outside `attemptUpdate`'s frame) selected for a precondition admits the pre observation, `self` and parameters with no post observation, result or delta and no frame check, and the precondition's verdict equals its verdict under `PreCall` over the same pre snapshot, `self` and parameters. The same invocation whose `post` snapshot is absent from the provision, and the same invocation whose `post` snapshot bytes are malformed (not JSON), each admit and give that same verdict, with no `unavailable_observation` or other refusal. Beyond check 1.3's number rule (FR-106-AC-11), admission neither requires nor reads the invocation's `post`, `result`, `created` or `deleted` members: the same invocation with those four members removed, and with each of them ill-formed, admits and gives that same verdict, and a `probe` invocation whose `result` is `{"boolean": true}`, selected for `ReachesTarget`, admits and gives `ReachesTarget`'s verdict under `PreCall` over the same pre snapshot, `self` and parameters. | Test |
| FR-106-AC-11 | The authorized-change invocation selected for the precondition `AttemptUpdatePre` refuses `noncanonical_wire` in check 1.3 when its `post` is `9007199254740993` (`inexact-integer`, `document_pointer` `/post`), its `result` is `0.1000000000000000000001` (`inexact-number`, `/result`), its `created` is `[0,1e-400]` (`inexact-number`, `/created/1`) or its `deleted` is `[{"a/b":18446744073709551616}]` (`inexact-integer`, `/deleted/0/a~1b`), although admission reads none of those members further; with those members `2`, `0.1`, `[0,1e-300]` and `[{"a/b":9007199254740992}]` it admits. | Test |
| FR-106-AC-12 | Inputs are refused, outputs are evidence. Over a package whose operation declares a parameter `Int[0, 1000]`, an invocation or `PreCall` argument of `-1` refuses `invalid_runtime_input`/`invalid-value` naming the parameter, both under the default limits and under `PostStateRange::Witness`; `1000` admits. Over the ConfigVersion model's `versionNumber` (`Int[0, 1000]`), a postcondition invocation's post snapshot holding `-1` under `PostStateRange::Witness` admits, and the post observation reports one `OutOfRange` naming the object `child`, the field `versionNumber`, the range `[0, 1000]`, the exact observed -1 and no index; a pre snapshot holding `-1` or `1001` under `Witness` still refuses `invalid-value`. A sequence field of `Int[0, 1000]` elements holding `5`, `1001` in a post snapshot under `Witness` admits exactly and reports the element at index 1; under `Refuse` it refuses. An in-range value reports nothing. | Test |
| FR-106-AC-13 | The default is `Refuse`. The wrapping debit (`child.versionNumber` 0 to -1) refuses `invalid_runtime_input`/`invalid-value` naming `child` and `versionNumber` under `admit_observations` with default limits, through `run_clause`'s `Clause` selection of `VersionAdvances`, and through `run_clause`'s `Frame` selection of `attemptUpdate`. | Test |
| FR-106-AC-14 | A current snapshot of `Account` whose required `address: Address` field is `{"record":{"type":"ix://example/model/PostalAddress","fields":{"street":{"present":{"record":{"type":"ix://example/model/Street","fields":{"name":{"integer":"7"}}}}},"zip":{"integer":"42"}}}}` admits when `PostalAddress` specializes `Address`, its effective `street` field is optional `Street`, its `zip` field is `Integer`, and `Street.name` is `Integer`. Reordering JSON object members yields the same typed observation. The two nested records retain their most-specific types and are reached by distinct FR-207 field and option-value paths. | Test |
| FR-106-AC-15 | A record payload with a missing effective data field refuses `invalid_runtime_input`/`missing-member`; one with an extra field refuses `unknown-member`; a `type` naming an object type, an unrelated record subtype, or no selected record refuses `wrong-value-kind`; and an object reference in place of a record refuses `wrong-value-kind`. Each refusal names the first nested path reached in field order, including an index for a sequence element. The same cases in a parameter or result use the invocation binding as the path root. | Test |
| FR-106-AC-16 | A finite `Node { next?: Node }` value nested through 10,000 present `next` fields admits when byte and value limits allow it, with no reader or validator stack-depth refusal. At the exact values-per-document bound the document admits; one more nested value returns `stage_limit_exceeded`/`node-count-exceeded` naming `observation.values`, the bound and the count reached, before that value is admitted. A false invariant on one nested `Node` is reported as a logical violation at its FR-207 runtime value path after admission, not as an input refusal. | Test |
| FR-106-AC-17 | An invocation changing `Account.address` from one admitted record value to another admits its frame when the selected `modifies` grant covers that declared object field. Without that grant it refuses `frame_violation`/`unauthorized-change` naming `Account.address`, whether the change is to a record member or its most-specific type. The existing FSpec FR-013 and FR-340 receiver and grant semantics apply. | Test |
| FR-106-AC-18 | Over the TC-1029 fixture, a current snapshot whose `child` holds `token` `{"kind":"uuid","text":"00112233-4455-6677-8899-aabbccddeeff"}` and `stamp` `{"kind":"timestamp","nanoseconds":"0"}` admits both as a UUID and a Timestamp value of the retained canonical payloads; reordering the members of either object, and the whitespace of the document, gives the same typed observation. Nil (`00000000-0000-0000-0000-000000000000`), Max (`ffffffff-ffff-ffff-ffff-ffffffffffff`), a UUID whose version nibble is `0`, outside RFC 9562's version table (`00112233-4455-0677-8899-aabbccddeeff`), and Timestamps `1`, `-1`, `170141183460469231731687303715884105727` and `-170141183460469231731687303715884105728` admit unchanged. A present optional `prior`, each element of a `Sequence<Timestamp>` field `seen`, and the `id` and `at` parameters and a UUID `result` of an invocation admit by the same rule, and each object counts as one value toward `observation.values`. | Test (TC-1029) |
| FR-106-AC-19 | A UUID `text` in uppercase (`00112233-4455-6677-8899-AABBCCDDEEFF`), mixed case, hyphenless, braced, `urn:uuid:`-prefixed, with a moved hyphen, with a non-hex digit, of the wrong length, padded with whitespace or holding a non-ASCII digit refuses `invalid_runtime_input`/`invalid-value` naming `child`, `token` and member `text`, with kernel class `noncanonical-payload`. A Timestamp `nanoseconds` of `-0`, `+1`, `01`, `-01`, the empty string, ` 1`, `1.0`, `1e3` and `2026-10-15T00:00:00Z` refuses `invalid-value` with class `noncanonical-payload`. `170141183460469231731687303715884105728` and `-170141183460469231731687303715884105729` refuse `invalid-value` with class `payload-out-of-domain`; `0170141183460469231731687303715884105728` refuses with `noncanonical-payload`, never the range class. No refusal produces a value or a repaired spelling. | Test (TC-1029) |
| FR-106-AC-20 | Native payload objects refuse in the listed order: `kind` as `1` or `null` refuses `wrong-value-kind` naming `kind`, even beside a missing payload member; `kind` `String`, `UUID` and `uuidv4` refuse `invalid-value` naming `kind`, and `{"kind":"String","nanoseconds":"0"}` refuses the same way, its members unexamined; a UUID object with no `text` (and `{"kind":"uuid","nanoseconds":"0"}`) and a Timestamp object with no `nanoseconds` refuse `missing-member` naming that member; an extra member refuses `unknown-member` naming it; `nanoseconds` as the JSON number `0`, and `text` as `null` or `5`, refuse `wrong-value-kind` naming the member. An object with both an extra member and a noncanonical `text` refuses `unknown-member`. | Test (TC-1029) |
| FR-106-AC-21 | A Timestamp object in the UUID field `token`, a UUID object in the Timestamp field `stamp`, `{"integer":"5"}` in `stamp`, `{"integer":"5"}` and `{"boolean":true}` in `token`, a UUID object in the integer field `versionNumber` and in a `Reference` field, a Timestamp object inside `{"present": ...}` of the optional UUID `prior`, and a UUID object as an element of `seen` each refuse `invalid_runtime_input`/`wrong-value-kind` at the nested path (the sequence element with its index), including a Timestamp object with `nanoseconds` `"01"` in `token` and a UUID object with `text` `"X"` in `stamp`, which are `wrong-value-kind`, never `invalid-value`. The same cases in a parameter or result use the invocation binding as the path root. | Test (TC-1029) |
| FR-106-AC-22 | An invocation changing `token` or `stamp` between two admitted payloads admits its frame when the selected `modifies` grant covers the field and refuses `frame_violation`/`unauthorized-change` naming `child` and the field without it; one whose post holds the same payload, with differently ordered members, is no change. Under `PostStateRange::Witness`, a post snapshot holding a noncanonical UUID or Timestamp still refuses `invalid-value`. With `observation.values` set to the exact count of a document holding a `token` and a `stamp`, the document admits; one less returns `stage_limit_exceeded`/`node-count-exceeded` at the last of those values in walk order. | Test (TC-1029) |
| FR-106-AC-23 | TC-1035's `orders` snapshot of population `Q` (`s1`, `s2`, `p1`, `p2`, `p3`, `t1`) lists `Sys-composition-Pump` complete with instances `s1`-`p2` then `s1`-`p1`, and `Pump-housing-Tank` complete with `p1`-`t1` and `p2`-`t1`. Selected for an invariant on `Sys` with `self` `s1`, it admits one observation whose composition extent reads `targets` `[p1, p2]` and whose housing extent reads `sources` of `t1` `[p1, p2]`; reordering the entries, the instances and the JSON members gives the same admitted value. The same snapshot with no `relationships` member admits with both relationships unlisted (`complete` false); with `Sys-composition-Pump` listed `"complete": true` and `"instances": []` it admits with that extent complete and empty. A snapshot listing four instances `s1`-`p1` to `s1`-`p4` through `parts`, whose destination end is `{0,3}`, and one with no `Pump-housing-Tank` instance for `p3` through `home`, whose destination end is `{1,1}`, admit. | Test (TC-1035) |
| FR-106-AC-24 | Each of checks 6.6 to 6.9 has one case that fails only it and returns exactly its code and cause, naming the relationship and the zero-based instance index: an entry without `instances`, an entry with an unexpected member, a `complete` of `"yes"`; a `relationship` that is a connection, and separately an unknown identity; two entries for one relationship; an instance without `target`, an instance with an unexpected member other than FR-364's `positions`, with a numeric `key`; a `population` naming no population of the package; a `Tank` `t1` at the `source` end of `Sys-composition-Pump`, and separately at its `target` end; a repeated `s1`-`p1` instance where the ends are unique. A repeated instance admits as two instances when both ends of the relationship declare `unique: false`, and refuses when only one does. Checks run entry by entry and instance by instance: a repeat at instance 1 with a wrong end type at instance 2 refuses the repeat, and a wrong end type at instance 0 of the first composition entry refuses before a second composition entry does. | Test (TC-1035) |
| FR-106-AC-25 | A target `t9` of a `Pump-housing-Tank` instance that `Q` does not list, with `Q` complete, refuses `dangling_reference`/`absent-target-in-complete-population` naming the relationship, the instance and end `target`, `t9` and `Q`; the same snapshot with `Q` `"complete": false` returns `Incomplete` with `incomplete_population`/`incomplete-scope` and no dangling record. A dangling `reference` value and a dangling instance end in one snapshot report the `reference` value. Over a variant in which the `Tank` object `t1` lives in a second population `Tanks` marked `"complete": false`, an instance `p1`-`t1` makes `Tanks` required and returns `Incomplete` naming `Tanks`, while the same snapshot without the instance admits. An extent listed `"complete": false` admits. An instance end naming an unlisted key of a population that is not complete, with no end in a required population, returns `Incomplete` naming that population; the same end naming a listed key admits. | Test (TC-1035) |
| FR-106-AC-26 | An invocation of the operation `rehome` on `Pump`, selected for its postcondition `RehomePost`, whose pre snapshot lists `Pump-housing-Tank` complete with `p1`-`t1` and `p2`-`t1` and whose post lists it complete with `p1`-`t2` and `p2`-`t1` admits its frame when `rehome` modifies `Pump-housing-Tank`, and refuses `frame_violation`/`unauthorized-change` naming the relationship and the instance `p1`-`t1` `removed` when it does not. A post that deletes `p2` and drops `p2`-`t1` admits under a frame that deletes `Pump` and does not modify the relationship; a post that creates `p3` with `p3`-`t1` under a frame that creates `Pump` and does not modify the relationship refuses naming `p3`-`t1` `added`. A relationship listed in only one of the two snapshots changes nothing. | Test (TC-1035) |
| FR-106-AC-27 | Each value form counts one against `observation.values`, and each relationship instance counts as one such value: a snapshot whose value forms and instances reach the bound exactly admits and one more instance returns `stage_limit_exceeded`/`node-count-exceeded` naming `observation.values`, the bound and the count reached. An invocation selected for a precondition admits and gives its `PreCall` verdict when its `post` snapshot lists a malformed `relationships` entry. | Test (TC-1035) |
| FR-106-AC-28 | Over the TC-1036 fixture, a current snapshot whose `child` holds `label` `{"kind":"string","text":"ready"}`, an absent `note` and an empty `tags` admits `label` as a String value of the retained scalar sequence; reordering the members of the object, and the whitespace of the document, gives the same typed observation. These `label` texts each admit unchanged: the empty String, `"  ready  "`, `"READY"`, `"\u00e9"` (U+00E9), `"e\u0301"` (U+0065 U+0301), `"00112233-4455-6677-8899-aabbccddeeff"`, `"\u0000"`, `"a\u001fb"`, `"\ufffe"`, `"a;b>>>c"`, a text of 65,536 scalars and the paired escape `"\ud83d\ude00"`, which gives the value of the literal U+1F600. U+00E9 and U+0065 U+0301 are two unequal values. A present `note`, each element of `tags` and the `name` parameter and the String `result` of an invocation admit by the same rule, and each object counts as one value toward `observation.values`. | Test (TC-1036) |
| FR-106-AC-29 | String objects refuse in the order of the native payload rule: `kind` as `1`, `null` or `{}` refuses `wrong-value-kind` naming `kind`, even beside a missing `text`; `kind` `"String"`, `"STRING"` and `"Text"`, and `{"kind":"blob","value":"x"}`, refuse `invalid-value` naming `kind`, the members unexamined; `{"kind":"string"}` and `{"kind":"string","nanoseconds":"0"}` refuse `missing-member` naming `text`; `{"kind":"string","text":"x","extra":1}` refuses `unknown-member` naming `extra` and `{"kind":"string","text":"x","nanoseconds":"0"}` naming `nanoseconds`; `text` as `5`, `null`, `true`, `["x"]` and `{}` refuses `wrong-value-kind` naming `text`; an object with both an extra member and a `text` of `5` refuses `unknown-member`. No `text` makes a String object refuse `invalid-value`: every Unicode scalar sequence is a String. | Test (TC-1036) |
| FR-106-AC-30 | A String object in the UUID field `token`, the Timestamp field `stamp`, the integer field `versionNumber`, the `Reference` field `parent`, a `{"present": ...}` of the optional UUID `prior` and as an element of `seen`; a UUID object, a Timestamp object, `{"integer":"5"}`, `{"boolean":true}`, `{"absent":{}}` and the bare JSON string `"ready"` in the String field `label`; and a String object whose text is a canonical UUID in `token` each refuse `invalid_runtime_input`/`wrong-value-kind` at the nested path (the sequence element with its index) and read the text as no other kind. `{"kind":"string","text":5}` in `token` refuses `wrong-value-kind` naming `text`, and `{"kind":"string","text":"x","extra":1}` in `versionNumber` refuses `unknown-member`, because both defects come before type fit. The same cases in a parameter or result use the invocation binding as the path root. | Test (TC-1036) |
| FR-106-AC-31 | An invocation changing `label` between two admitted payloads admits its frame when the selected `modifies` grant covers the field and refuses `frame_violation`/`unauthorized-change` naming `child` and `label` without it, including a change from U+00E9 to U+0065 U+0301 and from `ready` to `Ready`; one whose post holds the same payload with differently ordered members, or written `"\u0072eady"`, is no change. Under `PostStateRange::Witness`, a post snapshot holding a `label` of the wrong kind still refuses `wrong-value-kind`. With `observation.values` set to the exact count of a document whose `child` holds a present `note` as its last value in walk order, the document admits; one less returns `stage_limit_exceeded`/`node-count-exceeded` naming `observation.values`, the bound and the count the String object inside `note` would have reached. | Test (TC-1036) |
| FR-106-AC-32 | A `label` text holding a lone high surrogate escape `\ud800`, a lone low surrogate escape `\udc00` or the byte `0xC0` refuses `invalid_runtime_input`/`invalid-value` at the document root at check 1.3, before any value is read: the same document with a wrong-kind `token` elsewhere gives that refusal and not `wrong-value-kind`. A `label` text that brings the document over the byte limit refuses `stage_limit_exceeded`/`input-bytes-exceeded` naming `observation.input_bytes` at check 1.2. | Test (TC-1036) |
| FR-106-AC-33 | Over the TC-1038 fixture, a current snapshot whose `child` holds `title` `{"kind":"text","text":"Ready"}`, an absent `subtitle`, `code` `{"kind":"text","text":"abc"}` and an empty `aliases` admits `title` as a Text value of the retained sequence; reordering the members of the object, and the whitespace of the document, gives the same typed observation. These `title` texts each admit: `"a"` (the declared minimum), `"abcdefgh"` (the declared maximum), `"a;b>>>c"`, U+00E9, U+0065 U+0301, `"\u0000"`, and the paired escape `"\ud83d\ude00"`, which gives the value of the literal U+1F600. Under `nfc`, U+00E9 and U+0065 U+0301 retain one sequence and so are one equal value, and eight pairs of U+0065 U+0301 (sixteen supplied scalars) retain eight scalars and admit. A present `subtitle`, each element of `aliases` and the `name` argument and the Text `result` of an invocation admit by the same rule, and each Text object counts as one value toward `observation.values`. | Test (TC-1038) |
| FR-106-AC-34 | Text objects refuse in the order of the payload rule: `kind` as `1`, `null` or `{}` refuses `wrong-value-kind` naming `kind`, even beside a missing `text`; `kind` `"Text"`, `"TEXT"` and `{"kind":"blob","value":"x"}` refuse `invalid-value` naming `kind`, the members unexamined; `{"kind":"text"}` and `{"kind":"text","nanoseconds":"0"}` refuse `missing-member` naming `text`; `{"kind":"text","text":"Ready","extra":1}` refuses `unknown-member` naming `extra` and `{"kind":"text","text":"Ready","nanoseconds":"0"}` naming `nanoseconds`; `text` as `5`, `null`, `true`, `["x"]` and `{}` refuses `wrong-value-kind` naming `text`; an object with both an extra member and a `text` of `5` refuses `unknown-member`. | Test (TC-1038) |
| FR-106-AC-35 | A String object in the Text field `title`, as a `{"present": ...}` of the Text field `subtitle` and as an element of `aliases`; a Text object in the String field `label`, the UUID field `token`, the Timestamp field `stamp`, the integer field `versionNumber` and the `Reference` field `parent`; a UUID object, a Timestamp object, `{"integer":"5"}`, `{"boolean":true}`, `{"absent":{}}` and the bare JSON string `"Ready"` in `title`; and a Text object holding the canonical UUID text in `token` each refuse `invalid_runtime_input`/`wrong-value-kind` at the nested path (the sequence element with its index) and read the text as no other kind. A Text object whose text is longer than `title`'s maximum, placed in `label`, refuses `wrong-value-kind`, never `invalid-value`, because type fit comes before the length check. `{"kind":"text","text":5}` in `token` refuses `wrong-value-kind` naming `text`, and `{"kind":"text","text":"x","extra":1}` in `versionNumber` refuses `unknown-member`, because both defects come before type fit. The same cases in a parameter or result use the invocation binding as the path root. | Test (TC-1038) |
| FR-106-AC-36 | Text length is measured on the retained sequence under the declared profile and refuses `invalid_runtime_input`/`invalid-value` naming `text`, the declared bounds, the profile and the measured length, nested at the field. Over `title` (`Text[1, 8; nfc]`): `""` (length 0), `"abcdefghi"` (9), nine pairs of U+0065 U+0301 (nine retained scalars) and a text of 65,536 `a` refuse, while eight pairs of U+0065 U+0301 admit. Over `subtitle` (`Text[0, 4; unicode-scalars]`): `"abcd"` and four U+00E9 admit; `"abcde"` and three pairs of U+0065 U+0301 (six scalars, nothing normalized) refuse. Over `code` (`Text[0, 4; binary-utf8]`, length in bytes): `"abcd"`, two U+00E9 and one U+1F600 admit; three U+00E9 (six bytes) and two U+1F600 refuse. The same refusals hold for the `name` argument and the `result` of `retitle`, and under `PostStateRange::Witness` a post snapshot holding an over-length Text still refuses `invalid-value` and one holding a String object in `title` still refuses `wrong-value-kind`. | Test (TC-1038) |
| FR-106-AC-37 | An invocation changing `title` between two admitted payloads admits its frame when the selected `modifies` grant covers the field and refuses `frame_violation`/`unauthorized-change` naming `child` and `title` without it; one whose post holds the same text with differently ordered members, written `"\u0052eady"`, or changed from U+00E9 to U+0065 U+0301 under `nfc`, is no change and admits without the grant. A change of `subtitle` from U+00E9 to U+0065 U+0301 under `unicode-scalars` is a change and refuses naming `child` and `subtitle` when `retitle`'s frame does not grant it. With `observation.values` set to the exact count of a document whose `aliases` holds one Text element as the last value in walk order, the document admits; one less returns `stage_limit_exceeded`/`node-count-exceeded` naming `observation.values`, the bound and the count the Text object inside `aliases` would have reached. | Test (TC-1038) |
| FR-106-AC-38 | A `title` text holding a lone high surrogate escape `\ud800`, a lone low surrogate escape `\udc00` or the byte `0xC0` refuses `invalid_runtime_input`/`invalid-value` at the document root at check 1.3, before any value is read: the same document with a wrong-kind `token` elsewhere gives that refusal and not `wrong-value-kind`. A `title` text that brings the document over the byte limit refuses `stage_limit_exceeded`/`input-bytes-exceeded` naming `observation.input_bytes` at check 1.2, not `invalid-value`. | Test (TC-1038) |
| FR-106-AC-39 | Over TC-1035's base snapshot **B** in a package that also declares population `Spare` (member type `Pump`), which **B** does not list, admission issues a closed manifest with the rows `Q` complete and `Spare` incomplete in ascending declaration-key order; with `Spare` listed `"complete": false` the rows are the same, and listed `"complete": true` both rows are complete. The admitted observation's `resolve` for each stored instance end is `present`. | Test (TC-1041) |
| FR-106-AC-40 | Over TC-1044's fixture, the frame check decides each declared type by its own equality: a `String` changed from U+00E9 to U+0065 U+0301 is a change; a `Text[0, 8; nfc]` changed so is no change and a `Text[0, 8; unicode-scalars]` changed so is a change; a `Text[0, 8; nfc]` changed from `a` to `b` is a change; a `UUID` changed to another canonical payload is a change; an `Option` changed from absent to present is a change and present to present with equal contents is none; a `Sequence` reordered is a change and the same elements in the same order with the document's whitespace changed is none; the members of an object written in another order are no change. A change not covered by the grant refuses `frame_violation`/`unauthorized-change` naming the object and the field, and an unchanged field admits without any grant. An optional member one side leaves out and the other spells `{"absent": {}}` is unchanged, in either order, and a present value that becomes either is a change. The Text rows depend on the validator applicability change of FR-056's Text paragraph. | Test (TC-1044) |
| FR-106-AC-41 | Over TC-1045's `Orders` fixture, the invocation `i1` of `place` (`self` `null`, `flags` `{placed: true}`) with `pre` context `{placed: false, cancelled: false}` and `post` context `{placed: true, cancelled: false}`, selected by `Context` side `pre` for the invariant `Consistent`, admits one observation holding the pre context, the identity labels of `i1`, no self object, no parameter and no result; selected side `post` it admits the post context. Both runs give `Completed(true)`. Reordering the `fields` members and the `contexts` entries gives the same typed observation and reordering `fields` members and whitespace gives the same typed observation. | Test (TC-1045) |
| FR-106-AC-42 | The same invocation with a `post` context `{placed: true, cancelled: true}` admits side `post` and `Consistent` evaluates `Completed(false)`: a false invariant is a logical violation after admission, never an input refusal. Side `pre` over the same invocation still gives `Completed(true)`, and gives it with the `post` snapshot absent from the provision or malformed, with `parameters` ill-formed and with `result`, `created` and `deleted` removed. Side `post` with the `post` snapshot absent returns `Incomplete` with `unavailable_observation`/`missing-required-artifact`. | Test (TC-1045) |
| FR-106-AC-43 | A snapshot holding no `contexts` member, or none for `OrderLifecycle`, refuses `invalid_model_binding`/`wrong-context` naming `OrderLifecycle` and that snapshot, for the invariant on side `pre` (the `pre` snapshot), on side `post` (the `pre` snapshot first, then the `post`), for the precondition `PlaceRequires` selected by `Invocation` or `PreCall`, and for the postcondition `FlagsPlaced`. No empty or default context is made, and the result is never `Incomplete`. Two entries naming `OrderLifecycle` in one snapshot refuse `invalid_runtime_input`/`duplicate-member` at the second; an entry for `OrderLifecycle` and one for its specialization `ExpressLifecycle` in one snapshot refuse the same way at check 9. A context of the unrelated machine `Billing` in a snapshot is validated and ignored. | Test (TC-1045) |
| FR-106-AC-44 | Each condition of checks 6.10 to 6.12 has one case that fails only it and returns exactly its code and cause, naming the snapshot and the entry: `contexts` on a snapshot that says `current` (`unknown-member` naming `contexts`); `contexts` as an object (`wrong-value-kind`); an entry without `machine`, without `fields`, with an extra member, with a numeric `machine`, with an array `fields`; a `machine` naming the object type `Pump`, the process `Fulfilment` and the unknown identity `ix://test/orders/Missing` (`wrong-role-mapping`); a field missing from `fields` (`missing-member` naming it); an undeclared field, a `state` member and a `transitions` member among them (`unknown-member` naming the first in document order); `placed` as `{"integer": "1"}` (`wrong-value-kind` at the context path `OrderLifecycle`, `placed`). Defects in two entries report the first entry's, and a defect in a context after a bad object reports the object's (objects, relationships, then contexts). | Test (TC-1045) |
| FR-106-AC-45 | The post-state range witness reaches a context: over `ExpressLifecycle` with a field `retries: Int[0, 5]`, a `post` context holding `-1` under `PostStateRange::Witness` admits side `post` and reports one `OutOfRange` naming the machine `ExpressLifecycle`, the field `retries`, the range `[0, 5]` and the observed `-1`; the same value in a `pre` context, and in a post context under `Refuse`, refuses `invalid_runtime_input`/`invalid-value` at `ExpressLifecycle`, `retries`. A context field of a record, String, UUID, Timestamp or Text type follows the value rules and payload order of the object fields. | Test (TC-1045) |
| FR-106-AC-46 | The frame check compares contexts: with `place` modifying `placed` and `cancelled`, a post context changing both admits; with `place` modifying only `placed`, a post context that also changes `cancelled` refuses `frame_violation`/`unauthorized-change` naming `OrderLifecycle` and `cancelled`, for the postcondition and for the invariant on side `post`, and side `pre` runs no frame check and admits. A `post` context equal to the `pre` context in every field, written in another member order, is no change. An invocation whose `self` is an object reference for a state-machine operation, and one whose `self` is `null` for an object operation, refuse `invalid_runtime_input`/`wrong-value-kind`. A machine invariant selected by `Current`, `PreCall` or `Invocation`, an object invariant selected by `Context`, and a `Current` selection naming a `self` for a machine precondition refuse `wrong_snapshot`/`wrong-observation`. | Test (TC-1045) |
| FR-106-AC-47 | A context field `owner: Reference<Pump>` of the machine `Owned` naming `p9`, absent from the complete population `Q` of the same snapshot, refuses `dangling_reference`/`absent-target-in-complete-population` naming `Owned`, `owner`, `p9` and `Q`; with `Q` marked `"complete": false` it returns `Incomplete` with `incomplete_population`/`incomplete-scope` naming `Q`, and the same field naming a listed key of `Q` admits. A second population `Spare` listed incomplete that no reference names admits. Each context entry and each of its field values counts toward `observation.values`: a document at the exact bound admits and one more value returns `stage_limit_exceeded`/`node-count-exceeded` naming `observation.values`. A `filament.state.snapshot/v1` environment document supplied to replay (FR-098) that holds `contexts` refuses `invalid_runtime_input`/`unknown-member` naming `contexts`, because an environment document is a current snapshot. | Test (TC-1045) |
| FR-106-AC-48 | `ValueInvariants` over TC-235 K2 with `Order` given `quoted`, `history`, `discount` and operation `requote(amount: Money)` admits observation `s1` holding `o1` and invocation `i1` of `requote` with `amount` `{amount_minor: -7, currency: "EUR"}`, and names `s1`, `i1`'s `pre` snapshot and `i1`'s parameter `amount`; the same selection with a `pre` document as `snapshot` refuses `wrong_snapshot`/`wrong-observation`, and with an `i1` whose `amount` is missing refuses `invalid_runtime_input`/`missing-member`. | Test (TC-1051) |
| FR-106-AC-49 | Over TC-1044's fixture with the record `Address { street: Title }` held by the field `address`, the frame check compares a record's field by that field's declared type: `street` changed from U+00E9 to U+0065 U+0301 under `nfc` is no change and admits without a grant, and `street` changed to another text is a change and refuses `frame_violation`/`unauthorized-change` naming `child` and `address`. | Test (TC-1044) |
| FR-106-AC-50 | Over TC-1171's fixture (object type `Tagged` with fields `ids: Set<UUID>[0, 3]`, `counts: Bag<Int[0, 9]>[0, 4]`, `order: OrderedSet<Int[0, 9]>[0, 3]`, `stamps: OrderedSet<Timestamp>[0, 2]` and `peers: Set<Reference<Tagged>>[0, 2]`; populations `ix://test/tagged/T` holding `t1` and `z1` and `ix://test/tagged/U` holding `a1`), a current snapshot whose `t1` holds `ids` `{"set": [{"kind":"uuid","text":"00000000-0000-0000-0000-000000000002"}, {"kind":"uuid","text":"00000000-0000-0000-0000-000000000001"}]}`, `counts` `{"bag": [{"integer":"2"}, {"integer":"1"}, {"integer":"2"}]}`, `order` `{"ordered-set": [{"integer":"3"}, {"integer":"1"}]}`, `stamps` `{"ordered-set": [{"kind":"timestamp","nanoseconds":"5"}, {"kind":"timestamp","nanoseconds":"-1"}]}` and `peers` `{"set": [{"reference":{"population":"ix://test/tagged/T","key":"z1"}}, {"reference":{"population":"ix://test/tagged/U","key":"a1"}}]}`, and whose `z1` and `a1` each hold `ids` `{"set": []}`, `counts` `{"bag": []}`, `order` `{"ordered-set": []}`, `stamps` `{"ordered-set": []}` and `peers` `{"set": []}`, admits: `ids` has two members, `counts` member `1` with multiplicity 1 and `2` with multiplicity 2, `order` the order `3, 1`, `stamps` the order `5, -1`, and `peers` is written `a1` of `U` before `z1` of `T` (ordered by key, then population). The same document with `ids`, `counts` and `peers` elements in reversed order gives an equal typed observation; with `order` reversed it gives an unequal typed observation. | Test (TC-1171) |
| FR-106-AC-51 | Over TC-1171's fixture: `order` `{"ordered-set": [{"integer":"1"}, {"integer":"1"}]}` and `ids` holding one UUID twice refuse `invalid_runtime_input`/`duplicate-member` at element 1 naming element 0; `counts` with five elements refuses `cardinality_out_of_bound`/`above-maximum` naming the bound `[0, 4]` and the count 5, before any element is read; `ids` `{"set": [{"integer":"1"}]}` refuses `invalid_runtime_input`/`wrong-value-kind` at element 0; `ids` written `{"sequence": [...]}` refuses `wrong-value-kind` at `ids`; `ids` holding `{"kind":"uuid","text":"00000000-0000-0000-0000-00000000000A"}` (uppercase hex) and `stamps` holding `{"kind":"timestamp","nanoseconds":"01"}` each refuse `invalid_runtime_input`/`invalid-value` at element 0; `counts` `{"bag": [{"integer":"x"}, {"integer":"1"}, {"integer":"1"}]}` refuses `invalid-value` at element 0, not `duplicate-member`. The same cases in a parameter or a state-machine context field use their own path roots. | Test (TC-1171) |
| FR-106-AC-52 | Over TC-1171's fixture, an invocation whose post `ids` holds the pre members in another order, or whose post `counts` holds the same multiset reordered, is no change and admits without a grant; one whose post `counts` drops one `2`, or whose post `order` is `1, 3`, is a change and refuses `frame_violation`/`unauthorized-change` naming the object and the field when the frame does not grant it. Under `PostStateRange::Witness`, a post `counts` `{"bag": [{"integer":"1"}, {"integer":"10"}, {"integer":"2"}]}` admits and reports one `OutOfRange` with index 1, the supplied array index. With `observation.values` set to the exact count of a document whose last value in walk order is an element of `order`, the document admits; one less returns `stage_limit_exceeded`/`node-count-exceeded` naming `observation.values`. | Test (TC-1171) |
| FR-106-AC-53 | Over TC-1171's decimal fixture (TC-1171's `Tagged` also declaring `price: Decimal[0, 10000; 2, 2; exact]`, `rates: Set<Decimal[0, 10000; 2, 2; exact]>[0, 3]`, `tallies: Bag<Decimal[0, 10000; 2, 2; exact]>[0, 3]`, `steps: OrderedSet<Decimal[0, 10000; 2, 2; exact]>[0, 2]`, `opts: Set<Option<Decimal[0, 10000; 2, 2; exact]>>[0, 2]` and `runs: Bag<Sequence<Decimal[0, 10000; 2, 2; exact]>[0, 2]>[0, 2]`, with `z1` and `a1` holding `price` `{"kind":"decimal","coefficient":"0","scale":"0"}` and the empty value of each collection), a current snapshot whose `t1` holds `price` `{"kind":"decimal","coefficient":"150","scale":"2"}`, `rates` `{"set": [{"kind":"decimal","coefficient":"2","scale":"0"}, {"kind":"decimal","coefficient":"150","scale":"2"}]}`, `tallies` `{"bag": [{"kind":"decimal","coefficient":"150","scale":"2"}, {"kind":"decimal","coefficient":"15","scale":"1"}]}`, `steps` `{"ordered-set": [{"kind":"decimal","coefficient":"150","scale":"2"}, {"kind":"decimal","coefficient":"1","scale":"0"}]}`, `opts` `{"set": [{"present": {"kind":"decimal","coefficient":"150","scale":"2"}}, {"absent": {}}]}` and `runs` `{"bag": [{"sequence": [{"kind":"decimal","coefficient":"150","scale":"2"}, {"kind":"decimal","coefficient":"100","scale":"2"}]}]}` admits: `price` keeps coefficient `150` and scale `2`; `rates` is written `[{"coefficient":"15","kind":"decimal","scale":"1"},{"coefficient":"2","kind":"decimal","scale":"0"}]`, normalized and ordered by those bytes; `tallies` has the one member `{"coefficient":"15","kind":"decimal","scale":"1"}` with multiplicity 2 and is written `[{"coefficient":"15","kind":"decimal","scale":"1"},{"coefficient":"15","kind":"decimal","scale":"1"}]`; `opts` is written `[{"absent":{}},{"present":{"coefficient":"15","kind":"decimal","scale":"1"}}]`; `runs` is written `[{"sequence":[{"coefficient":"15","kind":"decimal","scale":"1"},{"coefficient":"1","kind":"decimal","scale":"0"}]}]`, the Decimals inside the bag's sequence element normalized and in the sequence's order; `steps` keeps the order `1.50, 1` with coefficient `150` and scale `2` for its first element. `price` `{"kind":"decimal","coefficient":"1000","scale":"3"}` (`1.000`) admits, a member of `Decimal[0, 10000; 2, 2; exact]` by value. A `retag` invocation whose post `price` is `{"kind":"decimal","coefficient":"15","scale":"1"}` is no change and admits without a grant; one whose post `price` is `{"kind":"decimal","coefficient":"151","scale":"2"}` refuses `frame_violation`/`unauthorized-change` naming `t1` and `price`. | Test (TC-1171) |
| FR-106-AC-54 | Over TC-1171's decimal fixture, each refuses `invalid_runtime_input` with the cause and path given and nothing is admitted: `rates` `{"set": [{"kind":"decimal","coefficient":"150","scale":"2"}, {"kind":"decimal","coefficient":"15","scale":"1"}]}` and `steps` holding the same two elements, `duplicate-member` at element 1 naming element 0; `price` `{"kind":"decimal","coefficient":"1","scale":"3"}` (`0.001`, scale above `smax`) and `{"kind":"decimal","coefficient":"10001","scale":"2"}` (`100.01`, coefficient above `hi`) and a `rates` element `{"kind":"decimal","coefficient":"-1","scale":"0"}`, `invalid-value` naming `Decimal[0, 10000; 2, 2; exact]`; `price` with `coefficient` `"01"` or `"-0"`, or with `scale` `"-1"`, `"01"` or `"4294967296"`, `invalid-value` naming that member; `scale` given as the JSON number `2`, `wrong-value-kind` naming `scale`; `scale` removed, `missing-member` naming `scale`; an added member `unit`, `unknown-member` naming `unit`; `kind` `"Decimal"`, `invalid-value` naming `kind`; `price` written `{"integer": "1"}` and a Decimal object as an element of `order`, `wrong-value-kind`. Under `PostStateRange::Witness`, a `retag` post `price` `{"kind":"decimal","coefficient":"10001","scale":"2"}` still refuses `invalid-value` and reports no `OutOfRange`. | Test (TC-1171) |
| FR-106-AC-55 | Over TC-1171's numeric fixture (TC-1171's `Tagged` also declaring `ratio: Rational[-10, 10; 1, 12]`, `ratios: Set<Rational[-10, 10; 1, 12]>[0, 3]`, `weights: Bag<Rational[-10, 10; 1, 12]>[0, 3]`, `lane: OrderedSet<Rational[-10, 10; 1, 12]>[0, 2]` and `gain: Float64`, `levels: Set<Float64>[0, 6]`, `taps: Bag<Float32>[0, 3]`, `reach: Quantity<Units::metre>`, `spans: Set<Quantity<Units::metre>>[0, 3]`, `loads: Bag<Quantity<Units::metre>>[0, 3]`, with `z1` and `a1` holding the zero of each scalar and the empty value of each collection), a current snapshot whose `t1` holds `ratio` `{"kind":"rational","numerator":"2","denominator":"4"}` admits `ratio` as the value `1`/`2`; `{"numerator":"-1","denominator":"-2"}` and `{"numerator":"0","denominator":"-7"}` admit as `1`/`2` and `0`/`1`; `ratios` `{"set": [2/4, 1/3, -3/1]}` (each element a Rational object, written here as numerator/denominator) is written `[{"denominator":"1","kind":"rational","numerator":"-3"},{"denominator":"2","kind":"rational","numerator":"1"},{"denominator":"3","kind":"rational","numerator":"1"}]`, each element normalized and the elements ordered by those bytes; `weights` `{"bag": [2/4, 1/2]}` has the one member `1`/`2` with multiplicity 2; the boundary values `-10`/`1` and `10`/`1` admit. A `retag` invocation whose post `ratio` is `{"numerator":"3","denominator":"6"}` over a pre `ratio` of `1`/`2` is no change and admits without a grant, and one whose post `ratio` is `1`/`3` refuses `frame_violation`/`unauthorized-change` naming `t1` and `ratio`. | Test (TC-1171) |
| FR-106-AC-56 | Over TC-1171's numeric fixture, each refuses `invalid_runtime_input` with the cause and path given and nothing is admitted: `ratios` `{"set": [2/4, 1/2]}` and `lane` holding the same two elements, `duplicate-member` at element 1 naming element 0; `ratio` with `denominator` `"0"` and `{"numerator":"0","denominator":"0"}`, `invalid-value` naming `denominator`; `numerator` `"01"`, `"+1"` or `"-0"`, `invalid-value` naming `numerator`; `ratio` `11`/`1`, `22`/`2` (which normalizes to `11`/`1`) and `1`/`13`, `invalid-value` naming `Rational[-10, 10; 1, 12]` and the normalized pair; `denominator` given as the JSON number `2`, `wrong-value-kind` naming `denominator`; `denominator` removed, `missing-member` naming `denominator`; an added member `unit`, `unknown-member` naming `unit`; `kind` `"Rational"`, `invalid-value` naming `kind`; `ratio` written `{"integer": "1"}`, a Decimal object, a `float64` object or a Quantity object, `wrong-value-kind`; a Rational object as the value of `gain`, `wrong-value-kind`. Under `PostStateRange::Witness`, a `retag` post `ratio` of `11`/`1` still refuses `invalid-value` and reports no `OutOfRange`. | Test (TC-1171) |
| FR-106-AC-57 | Over TC-1171's numeric fixture, a current snapshot whose `t1` holds `gain` `{"kind":"float64","bits":"3ff0000000000000"}` admits `gain` as the `Float64` with those bits; `gain` `{"kind":"float64","bits":"7ff8000000000001"}` (a quiet NaN of payload 1) admits with exactly those bits; `levels` `{"set": [fff0000000000000, bff0000000000000, 8000000000000000, 0000000000000000, 3ff0000000000000, 7ff0000000000000]}` (each as a `float64` object) admits six members written `[{"bits":"0000000000000000","kind":"float64"},{"bits":"3ff0000000000000","kind":"float64"},{"bits":"7ff0000000000000","kind":"float64"},{"bits":"8000000000000000","kind":"float64"},{"bits":"bff0000000000000","kind":"float64"},{"bits":"fff0000000000000","kind":"float64"}]`, ordered by those bytes; `levels` holding `7ff8000000000001` and `7ff8000000000002` has two members; `taps` `{"bag": [3f800000, 3f800000]}` (each as a `float32` object) has the one member `3f800000` with multiplicity 2. A `retag` invocation whose post `gain` has the pre `gain`'s bits is no change; one whose post `gain` is `8000000000000000` over a pre `0000000000000000`, or `7ff8000000000002` over `7ff8000000000001`, refuses `frame_violation`/`unauthorized-change` naming `t1` and `gain`; one whose post `levels` holds the pre members in another order is no change. | Test (TC-1171) |
| FR-106-AC-58 | Over TC-1171's numeric fixture, each refuses `invalid_runtime_input` with the cause and path given and nothing is admitted: `levels` holding `0000000000000000` twice or `7ff8000000000001` twice, `duplicate-member` at element 1 naming element 0, while `+0` and `-0` together admit; `gain` `bits` `"3FF0000000000000"` (uppercase), a 15-digit string, a 17-digit string, `"3ff000000000000g"` and `"0x3ff0000000000000"`, `invalid-value` naming `bits`; a `float32` object whose `bits` has 16 digits, `invalid-value` naming `bits`; `bits` given as the JSON number `0`, `wrong-value-kind` naming `bits`; `bits` removed, `missing-member` naming `bits`; an added member `value`, `unknown-member` naming `value`; `kind` `"Float64"`, `invalid-value` naming `kind`; a `float32` object in the `Float64` field `gain`, a `float64` object in a `Float32` element of `taps`, `{"integer": "1"}` in `gain`, and a `float64` object in `ratio`, `wrong-value-kind`. Every bit pattern, signalling NaNs included, admits; under `PostStateRange::Witness` a Float is never an `OutOfRange` observation. | Test (TC-1171) |
| FR-106-AC-59 | Over TC-1171's numeric fixture, a current snapshot whose `t1` holds `reach` `{"kind":"quantity","unit":"Units::metre","magnitude":{"kind":"rational","numerator":"3","denominator":"6"}}` admits as `1`/`2` metre, and the same with the Decimal magnitude `{"kind":"decimal","coefficient":"5","scale":"1"}` is the same value; `spans` holding the first and the Decimal-magnitude spelling refuses `duplicate-member` at element 1 naming element 0, while `loads` holding them has the one member `1`/`2` metre with multiplicity 2, written `[{"kind":"quantity","magnitude":{"denominator":"2","kind":"rational","numerator":"1"},"unit":"Units::metre"},{"kind":"quantity","magnitude":{"denominator":"2","kind":"rational","numerator":"1"},"unit":"Units::metre"}]`. A `retag` invocation whose post `reach` is the Decimal magnitude spelling over the Rational pre `reach` is no change, and one whose post magnitude is `2`/`3` refuses `frame_violation`/`unauthorized-change` naming `t1` and `reach`. Each of these refuses `invalid_runtime_input` and admits nothing: `unit` `"Units::second"` and `unit` as the JSON number `1`, `wrong-value-kind` naming `unit`; `unit` removed or `magnitude` removed, `missing-member` naming the member; `magnitude` as a String object, `{"integer": "1"}` or a JSON string, `wrong-value-kind` naming `magnitude`; `magnitude` with `denominator` `"0"`, `invalid-value` naming `denominator` at the path `magnitude`; `magnitude` Decimal with `scale` `"-1"`, `invalid-value` naming `scale` at the path `magnitude`; an added member `bits`, `unknown-member` naming `bits`; a Quantity object in `ratio` and a Rational object in `reach`, `wrong-value-kind`. A Decimal magnitude outside any `Decimal[..]` domain admits, because a Quantity magnitude has no declared bound. | Test (TC-1171) |
| FR-106-AC-60 | Over TC-1171's numeric fixture (also declaring `names: Set<String>[0, 4]`, `notes: Set<Option<String>>[0, 2]` and `lines: OrderedSet<String>[0, 3]`), a current snapshot whose `t1` holds `names` `{"set": [b, "", "\u00e9", "e\u0301"]}` (each as a String object) admits four members, the composed and the decomposed spelling of `é` being two, written `[{"kind":"string","text":""},{"kind":"string","text":"b"},{"kind":"string","text":"e\u0301"},{"kind":"string","text":"\u00e9"}]` ordered by those bytes; `notes` `{"set": [{"present": {"kind":"string","text":"x"}}, {"absent": {}}]}` is written `[{"absent":{}},{"present":{"kind":"string","text":"x"}}]`; `lines` keeps its order. `names` holding `a` twice and `lines` holding `a` twice refuse `invalid_runtime_input`/`duplicate-member` at element 1 naming element 0; a Text object `{"kind":"text","text":"a"}` as an element of `names`, a UUID object, and `{"kind":"string","text":1}` refuse `wrong-value-kind` at element 0, the last naming `text`; `names` with five elements refuses `cardinality_out_of_bound`/`above-maximum` before any element is read. A `retag` invocation whose post `names` holds the pre members in another order is no change, and one whose post `names` replaces U+00E9 by U+0065 U+0301 refuses `frame_violation`/`unauthorized-change` naming `t1` and `names`. | Test (TC-1171) |
| FR-106-AC-61 | A snapshot whose object type has fields `blob: Bytes`, `doc: JsonObject` and `span: Duration` (the unit of compilation declaring `dimension Time; unit s : Time = rational(1, 1);`) admits `blob` `{"kind":"bytes","text":"00ff"}`, `doc` `{"kind":"json_object","text":"{\"a\":1}"}` and `span` as the quantity form of `3/2` over `s`, and two snapshots differing only in JSON member order of the enclosing document have one typed observation. `blob` `00FF`, `doc` `{"a": 1}` refuse `invalid_runtime_input`/`invalid-value`; the Bytes object in `doc`, the JsonObject object in `blob` and a String object in either refuse `wrong-value-kind`; an object with an extra member or a non-string `text` refuses as the String object does. | Test (TC-1231) |
| FR-106-AC-62 | A current snapshot admitted through the view entry returns FSV `ObservationAdmission::Admitted`; its authority retains the exact selected model, document identity, population manifest/bundles and admission usage after the caller drops the provisions. Public struct construction, mutation of its environment or completeness/provenance, and conversion from a caller-built `Observation` fail to compile; reading the documented accessors compiles. The factory's result type is FSV's generic specialized to the opaque FSL authority; no local result declaration/alias or layer-4 dependency on `filament-eval` exists. | Test |
| FR-106-AC-63 | A snapshot of another model yields `Refused` with the original FSV `AdmissionRecord` and `invalid_model_binding`/`wrong-model-selection`; a nested-value refusal preserves every `catalog`, `fields`, `path` and `kernel` component. `authority()` on `Refused`, `Incomplete` and `Fault` returns that same distinct arm and payload; `Fault` preserves the original `InternalFault`. The FSL admission implementation uses FSV's record/path types with no local copies. | Test |
| FR-106-AC-64 | Over TC-1071 row 20, an authority retaining `n5` but marking its required `nodes` population incomplete yields `incomplete_population`/`incomplete-scope` naming that population's exact node, before any dangling check. With `nodes` complete and a second unreferenced population incomplete, the same supplied source admits. A recursively required incomplete population is reported in FR-106 walk order; completing it exposes any subsequent check-8 dangling defect. | Test |
| FR-106-AC-65 | For FR-390's reference-occurrence seeds, two same-universe, same-effective-type populations retain distinct checked declaration nodes, including when one is empty or unlisted. A supplied ghost reference attributed to the empty/unlisted declaration makes only that declaration and its recursive check-7 closure required; with its row listed and incomplete, the original `AdmissionRecord` is `incomplete_population`/`incomplete-scope` at that node before check 8, with no row for it `incomplete_population`/`missing-required-artifact` at that node before check 8, and with it complete check 8 reports the ghost against that same population. Snapshot reference fields and relationship ends extend the recursive closure in existing walk order. No object key, normalized type/universe pair, caller label, or mutable authority state substitutes for the declaration identity. | Test |
| FR-106-AC-66 | Over TC-1171's fixture, `ids: Set<UUID>[0, 3]` written `{}` and written `{"type": "set", "elements": []}` each refuse `invalid_runtime_input`/`missing-member` naming `set`, as does `ids` written `{"bag": [], "sequence": []}` (two collection tags, neither the declared one); the same cases in a parameter or a state-machine context field use their own path roots. This is the native counterpart of FSpec FR-144-AC-16's absent `type` or `elements`. | Test (TC-1171) |
| FR-106-AC-67 | A snapshot with a required population `P` that has no row returns `Incomplete` with `incomplete_population`/`missing-required-artifact` naming `P` and no collection; the same snapshot with a `P` row marked `"complete": false` returns `incomplete_population`/`incomplete-scope`; with both an unlisted required population and a listed incomplete one, the first in walk order is named with the cause of its own kind. | Test (TC-1076) |
| FR-106-AC-68 | Over TC-1171's fixture, `ids` written `{"set": [], "extra": 1}` refuses `unknown-member` naming `extra`, and `counts: Bag<Int[0, 9]>[0, 4]` written `{"bag": [], "set": []}` refuses `unknown-member` naming `set`; the first other member in document order is named. This is the native counterpart of FSpec FR-144-AC-16's extra member. | Test (TC-1171) |
| FR-106-AC-69 | Over TC-1171's fixture, `order: OrderedSet<Int[0, 9]>[0, 3]` written `{"ordered-set": 1}`, `ids` written `[]`, and `ids` written `{"bag": []}` each refuse `wrong-value-kind` (naming the tag for the non-array, the field otherwise). This is the native counterpart of FSpec FR-144-AC-16's wrong-kind tag. | Test (TC-1171) |
| FR-106-AC-70 | One snapshot's content admitted under two distinct document references gives two observations whose `identity` values are those two references, each holding the same populations, completeness flags and `ObjectEnvironment`, with the selected `self` object carrying the same universe, object type and object identifier in both. The same holds for the `pre` and `post` observations of one invocation admitted under two pairs of references. Neither observation reports the other's document identity. | Test (TC-1308) |
| FR-106-AC-71 | Over FSpec TC-2054's `test/refunds` unit and a pre snapshot holding `Staff` objects `s1` (`badge` `1`) and `s2`, an invocation of `Order.note` with `parameters` `{firstApprover: s1, secondApprover: {"absent": {}}}`, one with `secondApprover` `{"present": <reference to s2>}`, and one omitting `secondApprover` are admitted, the third with `secondApprover` absent, so `NoteBy` evaluates false for the first and third and true for the second. The same invocation with `secondApprover` a bare `{"reference": ...}` refuses `invalid_runtime_input`/`wrong-value-kind` at `parameters.secondApprover`, and one omitting `firstApprover` refuses `invalid_runtime_input`/`missing-member` at `parameters.firstApprover`. | Test (TC-3040) |
| FR-106-AC-72 | Over [TC-464](../test-cases/TC-464-snapshots-and-invocations-admit.md) step 7's dense-time `Call` fixture, a raw snapshot storing the actual per-instance place identities of `c1.x` and `c2.x` in `r: Reference<Clock>`, `maybe: Option<Reference<Clock>>` and `refs: Sequence<Reference<Clock>>` admits, retaining those identities as data, the optional presence and the sequence order. Neither place identity is an object key, and neither target is resolved as a population member. Reading the admitted fields distinguishes `c1.x` from `c2.x`; the required evaluation of the stored `self.r` under FR-1040-AC-3 and FR-1040-AC-8 remains in force. | Test (TC-464) |
| FR-106-AC-73 | Over [TC-464](../test-cases/TC-464-snapshots-and-invocations-admit.md) step 8's model variant without `x`, storing the formerly declared `c1.x` identity in `r`, in the present value of `maybe`, or at element 0 of `refs` refuses `dangling_reference`/`absent-target-in-complete-population`, naming the snapshot, owner population `calls`, object `c1`, the affected field and nested value path, and that undeclared target identity, with no admitted observation or truth value. A target's clock-reference static type or native Clock target alone does not make it declared. | Test (TC-464) |
| FR-106-AC-74 | A relationship instance with producer-supplied identity bytes written in lowercase hex preserves the exact decoded bytes as `RelationshipIdentity`; ordinary snapshot admission accepts an instance without `identity`, but a `call.relationships` selection that reads the instance as a candidate (its entry is mapped by `relationship_identities`) with an absent, empty, non-string, uppercase, odd-length or invalid lowercase-hex identity refuses `invalid-request` at that instance's `identity` path after snapshot read and before resolver evaluation. | Test (`fsl-command/tests/it/native_run_relationships.rs::relationship_identity_is_optional_without_correlation`, `fsl-command/tests/it/native_run_relationships.rs::snapshot_relationship_identity_round_trips_exact_bytes`, `fsl-command/tests/it/native_run_relationships.rs::invalid_relationship_identity_refuses_after_snapshot_read`) |
| FR-106-AC-75 | A relationship declaration absent from the selected package refuses `invalid-request` at its exact snapshot reference path after read and before resolver evaluation when `call.relationships` is selected; with no correlation selection the same reference keeps `invalid_runtime_input`/`wrong-role-mapping`. | Test (`fsl-command/tests/it/native_run_relationships.rs::unknown_relationship_type_in_correlation_is_invalid_request_after_snapshot_read`, `fsl-command/tests/it/native_run_relationships.rs::unknown_relationship_type_without_correlation_keeps_wrong_role_mapping`) |
| FR-106-AC-76 | On source and bare checked routes, TC-464 steps 7 and 8 use the same authenticated declarations and actual evaluated references. Raw scalar, present optional and sequence values retain equal full canonical references across routes, including their outer universe; equal local owner keys in two populations remain distinct. With `x` declared before `y`, removing `x`, retaining `y` and preserving scope, population, owner and data-field declarations refuses every stored old `x` reference under AC-73, regardless of internal allocation order; none is admitted as `y`. | Test (TC-464) |
| FR-106-AC-77 | For each route, TC-464 step 9's declared-table/admission entry over two distinct declaration origins whose normalized scope and full declared path coincide refuses `conflicting_declaration`/`duplicate-declaration`, naming both origins, and produces no partial place table, admitted observation or truth value. Two aliases of the same authenticated declaration and canonical normalized declared path instead supply one table view and admit the otherwise valid snapshot. | Test (TC-464) |
| FR-106-AC-78 | Over `fsl-analyze/tests/it/timed_refinement.rs::clock_reference_selectors_use_the_timed_profile_before_refinement_gates`, the generic concrete model check without timed selector maxima returns `NotSimulated::RequiresBound` and names the `ClockReferenceDomain` for `r` and its unbounded place slot. The timed refinement derives selector maxima from `model_check.max_clocks` before refinement gates and admits the hidden abstract field. With `max_zone_bytes` set to 4 MiB, the timed check stops exactly at `TimedStop::Zone(ZoneCheckLimit::MaxZoneBytes(4 MiB))`, not at the generic bound refusal. The distinct over-range input-reference case is specified in AC-81. | Test (TC-3084) |
| FR-106-AC-79 | Over TC-464 steps 7 and 8's `Call` fixture, `r: Reference<Clock>`, `maybe: Option<Reference<Clock>>` and `refs: Sequence<Reference<Clock>>` store the canonical `place/v2` identity produced by `ref(self.x)` for that exact owner and place; Source and Bare admit the same full reference values, and calls reading those fields return them as data. `actual_clock_references_roundtrip_as_data_through_source_and_bare` checks the roundtrip and place-identity equality; `removing_x_never_rebinds_its_actual_reference_to_y_at_the_reused_ordinal` checks that a removed declaration stays dangling when `y` reuses its ordinal; `clock_reference_scope_disagreement_is_invalid_input_on_source_and_bare` checks authenticated scope mismatch. Distinct owners and declared places remain distinct even when clock readings are equal; changing only clock readings does not change the reference value, while `=` and `!=` compare place identity, never clock readings. | Test (TC-464) |
| FR-106-AC-80 | A finite reference domain includes identities producible within the declared or exploration-derived selector range plus every valid `Reference<Clock>` identity admitted from the initial snapshots, including identities for absent slots with indices greater than the `model_check.max_clocks`-derived selector maximum. Those seed values remain available for equality, state-key encoding and data propagation without being truncated, refused or counted as live clocks; selectors invalid for the declared template still refuse `invalid_runtime_input`/`invalid-value`. The generic model check without a selector maximum returns `NotSimulated::RequiresBound` with the relevant `ClockReferenceDomain`; the timed check derives exploration selectors from `model_check.max_clocks`, and a state exceeding the live-clock limit stops incomplete with `TimedStop::MaxClocks` naming `model_check.max_clocks`, without a completed or partial state result. An unbounded ordinary carrier or missing complete owner-population authority retains its existing typed `RequiresBound` refusal. The out-of-range seed value is exercised by AC-81, not by AC-78. | Test (TC-3084, TC-464) |
| FR-106-AC-81 | In the planned `fsl-eval/tests/it/clock_reference_v2.rs::clock_reference_seed_ref_outside_timed_selector_range_remains_admitted` vector, extend the TC-464 `Call` fixture with `q: Sequence<Clock>` having no declared maximum, use a complete `calls` population containing `c1` with `q` empty, and set `r` to `{"reference":{"population":<calls declaration> ,"key":<canonical place/v2 id>}}`. Construct that id from `P` = `Call`'s `calls` population declaration, `K` = `c1`, `S` = the selected `Call` model scope, `T` = the declared `Call.q` collection-of-Clock path, and `J` = `[["slot","1","7"]]`. With `model_check.max_clocks` 4 and the fixture's four live scalar places, slot 7 is outside the derived selector range but valid for the unbounded declared template. Source and Bare admission retain `r` as the exact reference data value; `q[7]` is not a live clock, and a stored-field read, equality comparison and state-key encoding preserve the identity. The timed engine admits the input without refusing or truncating that reference. | Test (TC-464) |
| FR-106-AC-82 | Over TC-465's `ConfigVersion` snapshot with `versionNumber` removed from the first object, admission refuses `invalid_runtime_input`/`missing-member` with `object` `root`, `field` and `member` `versionNumber`, and `path` `/populations/0/objects/0/fields/versionNumber`, the pointer of the absent member; the unknown, invalid-value and wrong-kind field refusals name `/populations/0/objects/0/fields/NAME` and a duplicate key `/populations/0/objects/2/key`; the native result retains the same `path`. | Test (TC-465) |
| FR-106-AC-84 | Over TC-464 step 11's `Box`, `Pair` and `Holder` fields, admit a record using the existing `record`/`fields` carrier, a nominal tuple using `{"tuple":{"type":"<Pair declaration identity>","components":[<Reference<Ring> value>,{"boolean":true}]}}`, and the `Holder::Has` union case using `{"variant":{"type":"<Holder declaration identity>","case":"Has","components":[<Reference<Ring> value>]}}`; retain the selected declaration identities and component order, and recursively admit each nested reference as the same checked reference value. The `Holder::Empty` nullary case is `{"variant":{"type":"<Holder declaration identity>","case":"Empty"}}`. An extra record, tuple or variant payload member refuses `invalid_runtime_input`/`unknown-member`; a tuple component count other than two, a `Has` component count other than one, and an unknown case each refuse `invalid_runtime_input`/`invalid-value`; each refusal occurs before an observation is produced. | Test (TC-464) |
| FR-106-AC-85 | With `Item` carrying `max` `3` on `ix://filament/unit/ms` and an operation `meter(q: ms): ms` (FSpec FR-154 "Unit bounds"), an argument `4 ms` refuses `invalid_runtime_input`/`invalid-value` naming parameter `q`, the constraint, keyword `max` and bound `3`, with `field` `q` and `path` `/parameters/q`, under a `PreCall` selection, under an `Invocation` selected for a precondition or a postcondition and under a `Frame` run; `3 ms` admits under each. | Test (TC-465) |
| FR-106-AC-86 | With TC-1045's `Pump` carrying `max` `3` on `ix://filament/unit/ms` and an operation `expedite(q: ms): ms` of `ExpressLifecycle`, which `OrderLifecycle` does not declare, `Consistent` of `OrderLifecycle` selected by `Context` with `side` `post` over an invocation of `expedite` refuses `invalid_runtime_input`/`invalid-value`, keyword `max` and bound `3`, for the argument `4 ms` at `/parameters/q` and for the result `4 ms` at `/result`; `3 ms` for both admits. | Test (TC-1045) |
| FR-106-AC-87 | With TC-1045's `Pump` carrying `max` `3` on `ix://filament/unit/ms` and `ExpressLifecycle` declaring the context field `delay: ms`, `Bounded` selected by `Context` over `expedite` admits `3 ms` on both sides and refuses `4 ms` with `invalid_runtime_input`/`invalid-value`, naming the snapshot, entry `0`, the machine, the field `delay`, the constraint, `max` and `3`, at `/contexts/0/fields/delay`, in the pre snapshot on side `pre` and in the post snapshot on side `post`. | Test (TC-1045) |
| FR-106-AC-88 | A unit bound is read from the type node that carries it, whichever kind it is: carried by a state machine it bounds that machine's operation's parameter and result as FR-106-AC-86 states; carried by a record value type it bounds an object field of its unit; and one whose `appliesTo` names an alias bounds the members typed by that alias and no other member of the unit. | Test (TC-465, TC-1045) |
| FR-106-AC-89 | A unit bound reaches a quantity held by a field a record inherits from the record it specializes, and each value of a map: over `Span` specializing `Base { d: ms }` the bound applies at `d`, and over `Map<Text, ms>` holding `1 ms` and `4 ms` under `max` `3` the second entry violates it. | Test (TC-465) |
| FR-106-AC-90 | Over a unit that declares `object Order { c: Clock; r: Reference<Clock>; population orders; }` under a dense `time Order` source and selects no domain package, a snapshot whose `orders` population lists `o1` with `r` holding the canonical `place/v2` identity of the declared clock `c` of `o1` (its population and scope each a SourceOwner declaration) admits on the Source route. The admitted `r` reads back as that exact clock-place reference; the identity is not an object key and its target is not resolved as a population member. | Test (`fsl-eval/tests/it/source_clock_scope.rs::source_route_admits_transported_clock_data_of_a_source_declared_population`) |
| FR-106-AC-91 | A model unit declaring `object Box { labels: Item [0, 3]; warnings: Item [0, 3] subsets labels; }` over `object Item { }`, run through `native-run/1`: a snapshot whose box `b1` has `labels` `{i1}` and `warnings` `{i2}` refuses `invalid_runtime_input`/`subsetting-violation` (exit `20`) naming object `b1`, subsetting field `warnings` and subsetted field `labels`; `labels` `{i1, i2}` with `warnings` `{i2}`, and `warnings` empty, admit (exit `0`). With violating boxes `z1` then `a1` listed in that order, the refusal names `z1`. Scalars compare by value: over `object Base { items: Integer [0, 5]; } object Child extends Base { few: Integer [0, 2] subsets items; }`, a child with `items` `{1}` and `few` `{2}` refuses the same way, and `items` `{1, 2}` with `few` `{2}` admits. Records compare whole: over a record `Pair { a: Integer; b: Integer; }` held in subsetting and subsetted collections, `Pair(a: 1, b: 2)` against `{Pair(a: 2, b: 1)}` refuses and an equal pair admits. The check follows checks 7 and 8: with `items` required and not complete the violating snapshot returns `incomplete_population`/`incomplete-scope`, and with a complete `items` row lacking `i2` it refuses `dangling_reference`/`absent-target-in-complete-population`. | Test |
| FR-106-AC-92 | Over an operation of that `Box` with a `post` clause and an invocation document, an invocation whose pre snapshot violates `subsets` refuses `subsetting-violation` naming the pre object, one whose post snapshot violates it refuses the same for the post object, and a valid pair admits; when the pre snapshot violates and the post snapshot has an unclosed reference, the post `dangling_reference` is the result, and when both snapshots violate the pre violation is. | Test |
| FR-106-AC-93 | Population admission uses discrete owner-local counts, not per-binder charge categories. Binding admission of the `r06` fixture counts its three candidate members under `admission.population_members` and the stage-local `admission.work_units` visit count. At the exact member and visit bounds it examines all three and reports the semantic `subsetting-violation`; one below either required bound returns the common `StopRecord` naming that setting, bound, needed count and the next member position, with no partial binding. With two violating members listed `z` then `a`, binding admission names `a` in reference-key order (FR-403-AC-8), while snapshot admission of the same objects names `z` in source order. Clause, initial and direct-invocation admission use their own published defaults and `admission.ancestor_steps`; no `binding.member` or `binding.subset-value` counters are exposed. | Test |

## Dependencies

- FR-230: the canonical place-identity grammar and declaration scope.
- FR-1040: route-neutral declared-table uniqueness and ambiguity refusals.
- FR-995, FR-850 and FR-940: source declaration provenance and the admitted
  bare package read boundary.

- FR-084 and FR-089 (population binding and identity), FR-103 (operation
  effect), FR-001 (the two labels; FSpec STD-150), FR-056 (the K2 String, UUID and Timestamp payloads and their runtime-input
  refusals), FR-038 (integer spelling).
- FSpec FR-208 (State-machine context anchors: the context, exactly one per
  machine in each observation, `wrong-context` and `duplicate-member`; AC-10:
  the invariant in the pre and post observation of every invocation), FR-207
  (the receiver binding path), FR-013 and FR-340 (frame grants). FR-107
  (receiver path of a context) and FR-098 (the environment document is a
  current snapshot).
- FR-364 (relationship extents: the instance model, its admission conditions
  and the read contract navigation uses).
- FSpec FR-141 and FR-149 (the `Text[min, max; profile]` retained sequence, its
  length and its equality; the Text object's profile semantics).
- FSpec FR-153 and `state-contract.md` (anchors, completeness and closure),
  `native-diagnostics.md` (every code and cause above).
- FSpec FR-046-AC-7 and FR-208-AC-13 make a precondition's input the
  pre-call observation; `PreCall` and a precondition selected by
  `Invocation` both admit exactly that observation.

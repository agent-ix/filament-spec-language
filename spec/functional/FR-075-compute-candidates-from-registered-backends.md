---
id: FR-075
title: "Compute lowering-target candidates from a registered-backend registry"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-011
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-012
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-057
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-062
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-097
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-290
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-193
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-390
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-272
    type: depends_on
---
# FR-075: Compute lowering-target candidates from a registered-backend registry

## Description

FSL SHALL provide a registry, the layer-R `route` module's `Registry`
(ADR-011 §6.1), that backends populate by registering a `BackendDescriptor`
under one contract. FSL SHALL compute each requested item's candidate set
from that registry's current contents, matching on capability kind, for
`probabilistic-satisfaction` the item's exact evidence kind (ADR-012 §7.1,
§7.2; FR-290, "Evidence kinds"), and for `temporal-satisfaction` the item's
dynamics (FSpec FR-193 "Routing a hybrid item"). A state-graph item also
matches only a registration that advertises that item's exact state-graph
form (FSpec FR-331, FR-390; ADR-022 QS-7).

Resolving a backend by `BackendId` in `route` is this requirement's work
(#185). The native `lowering` module and its fixed `ProjectionTarget` catalog
are deleted.
The registry SHALL define no local capability-kind type. The registry SHALL
consume the canonical `Capability` value type
([filament-spec-language#213](https://github.com/agent-ix/filament-spec-language/issues/213)),
whose members are the twelve labels FR-290 fixes and FR-057 admits into FSL.

## Inputs

- A `BackendDescriptor` per registration, with backend identity, provider
  origin, advertised `(Capability, mode)` pairs, retained
  `domains` (present or absent), the admitted `evidence_kinds` set
  supplied when it advertises `probabilistic-satisfaction`, and, when it
  advertises `temporal-satisfaction`, its `dynamics` set, a nonempty subset
  of {`discrete`, `hybrid`} that reads `{discrete}` when the descriptor
  supplies none, and its optional `state_graph_forms` set of typed
  `StateGraphFormKind` values, a nonempty subset of the exact FR-390 forms
  `Possible`, `AlwaysPossible` and `UniquePath`, serialized as `possible`,
  `always-possible` and `unique-path` (FSpec FR-331). Absence means it
  advertises no state-graph form; a non-temporal descriptor cannot supply
  this member. `mode` is
  `bounded` or `unbounded` (ADR-012 §7.1). `BackendId` is the backend
  identity alone (ADR-013 O-19); origin, pairs, domains, evidence kinds,
  dynamics and state-graph forms are descriptor members, not identity
  components (FR-288-AC-5/6). The descriptor holds no copy of the manifest. The registry's
  uniqueness key is `BackendId` (FR-290 "Candidate set and negotiation": "a
  backend identity is unique within a registry"), so a second registration
  under an already-held `BackendId` is judged against the held descriptor:
  when the equality-compared members are equal, the repeat is one
  registration and is not refused
  (FR-075-AC-7);
  when they differ in any equality-compared member, the identity conflicts
  (FR-290 "Candidate set and negotiation"): the registry refuses the
  identity once, withdraws the held registration, and the identity is
  permanently unregistered (FR-075-AC-4).
- A requested item's capability kind (the `Capability` value FR-057's
  admission recorded for it), its evidence kind when its capability is
  `probabilistic-satisfaction`, its state-graph form when it is a state-graph
  item (the form of its checked FR-390 claim, without its predicate or
  instance operands), its requirements (`hybrid-dynamics` for the item of a
  hybrid claim, FR-447 "The provider request"; none otherwise), and,
  optionally, a named `BackendId`.
- For the request builder: a checked package's requirement records
  (FR-062-AC-13), optionally one named `BackendId` for the request, and
  optionally the request's evidence selection for probabilistic records:
  one evidence kind, or both.
- The registry's current contents at the moment candidates are computed.

## Outputs

- From the request builder: one `RequirementItem` per requirement record,
  in record key order, followed, when the request names both evidence
  kinds, by one second-kind item per `probabilistic-satisfaction` record,
  in record key order; each with its request index, occurrence key, node,
  kind, extent classification, unbounded domains, result bound, direct
  conversion context, its `StateGraphFormKind` when the record is a
  state-graph claim (derived from the checked claim's `StateGraphForm` without
  its predicate or instance operands), and candidate outcome.
- A candidate set per item: zero, one or more `BackendId`s, ordered
  bytewise by identity (FR-290 "Candidate set and negotiation").
- A distinct unknown-backend marker, carrying the named identity, when the
  request names a `BackendId` the registry does not hold -- including an
  identity whose registrations have conflicted (FR-075-AC-4).
- One registration refusal per backend identity whose admitted
  registrations are not all equal, keyed by that identity (FR-075-AC-4);
  every such refusal the registry currently holds is available from
  `Registry::refusals`, ordered bytewise by identity.

## Behavior

### State-graph form identity

`StateGraphFormKind` SHALL be the registry's typed, payload-free identity for
the checked state-graph form, with exactly `Possible`, `AlwaysPossible` and
`UniquePath`, corresponding respectively to FSpec FR-390's `possible`,
`always-possible` and `unique-path`. The request builder derives this value
from the checked claim's `StateGraphForm`; it SHALL NOT compare claim names,
predicate operands, instance bindings or source spelling.

### Candidate computation matches probabilistic evidence exactly

For each requested item, the registry SHALL compute the candidate set as
follows, matching a registration to the item's capability kind and, when that
kind is `probabilistic-satisfaction`, the item's evidence kind. A probabilistic
registration is a candidate only when its admitted evidence-kind set contains
the item's exact evidence-kind label. `statistical` SHALL NOT substitute for
`exact`, nor `exact` for `statistical`. If a probabilistic item has no evidence
kind or a label other than `statistical` or `exact`, this stage SHALL produce
no candidates and SHALL preserve the item evidence value for the downstream
negotiation stage to refuse as `absent-evidence-kind` or
`unknown-evidence-kind` (FR-290, "Evidence kinds"); it SHALL NOT convert that
invalid request into a supported candidate.

For a state-graph item, the candidate set SHALL additionally include only
registrations whose typed `state_graph_forms` set contains the item's exact
`StateGraphFormKind`. The comparison is by form identity (`Possible`,
`AlwaysPossible` or `UniquePath`), not by predicate, claim name, instance or
other operands. A
temporal descriptor with no `state_graph_forms` is not a candidate for any
state-graph item. A state-graph item uses both the temporal-dynamics rule
below and this exact-form rule; a non-state-graph temporal item does not read
`state_graph_forms`. Other capability kinds are unaffected.

For a `temporal-satisfaction` item, a registration SHALL be a candidate only
when its `dynamics` set holds `hybrid` for an item carrying the
`hybrid-dynamics` requirement, and `discrete` for an item carrying none
(FSpec FR-193 "Routing a hybrid item", FSpec FR-290 "Candidate set and
negotiation"). So EN-6, whose descriptor supplies no `dynamics`, is never a
candidate for a hybrid item, a hybrid provider whose `dynamics` is `{hybrid}`
is never a candidate for a temporal item without hybrid dynamics, and a
registration with `{discrete, hybrid}` is a candidate for both. An item of
any other kind carries no requirement, and its candidates do not read
`dynamics`.

For a `schedulability` item, the request builder SHALL carry the record's
release-backed marker (FR-246) as the item requirement `task-product` when
the marker is `true`, and no such requirement otherwise. EN-6's registration
(`en-6`), which advertises `schedulability` for task-automaton products
(FR-249), SHALL match a `schedulability` item exactly when the item carries
`task-product`; every other registration advertising `schedulability`,
including `en-7`, matches a `schedulability` item whether or not it carries
the requirement. So a claim over a task set with no checked release has the
matching set `[en-7]`, and a release-backed claim has `[en-6, en-7]`, ordered
bytewise by identity as every candidate set is. When such an item names no
backend, FR-962 narrows that set to `[en-7]`, so EN-7's closed-form answer
remains the default and EN-6 runs only when the request names `en-6`.

For other items, matching remains by capability kind alone, subject to the
probabilistic evidence and temporal dynamics rules above. In every case,
candidate matching SHALL NOT use mode, display name or registration order. A
registration *matches* an item when it advertises the item's capability kind
and meets the applicable evidence-kind, dynamics and state-graph-form rules:

- When the request names a registered `BackendId`, the set SHALL contain that
  backend only when it matches the item; otherwise the set is empty.
- When the request names a `BackendId` the registry does not hold, the
  result SHALL be the unknown-backend marker carrying that identity, and
  SHALL NOT be reported as an empty candidate set.
- When the request names no backend, the set SHALL be every registered
  backend that matches the item, narrowed by FR-962.

Mode (`bounded`/`unbounded`) SHALL NOT affect which backends are candidates;
comparing a candidate's advertised mode against the item's extent is
`negotiate_*`'s work, after candidates are computed (ADR-012 §1.1, §7.2 step
3), and this requirement's registry SHALL NOT perform it.

For an admitted linked implementation item, FR-057's operation-to-tool
rule governs the selection or refusal before the generic candidate table.
The registry retains the authored backend, exact matching identities and
bytewise ordering. It does not infer a provider from option keys or assign
an order of preference to generic capabilities.

### Requested items from a package's requirement records

`route`'s request builder (design name
`fsl_route::request::items_from_requirements`; the implementing ticket
chooses the Rust spelling) SHALL take a checked package's requirement
records (`CheckedPackage::graph().requirements()`, FR-062-AC-13), the
registry, at most one `BackendId` the request names, and the request's
evidence selection for probabilistic records, when it names one. It SHALL
return
one `RequirementItem` (design name) per record, in the records' bytewise
occurrence-key order, followed by the second-kind items of "Evidence kind
of a probabilistic item" when the request names both evidence kinds. Each `RequirementItem` SHALL carry:

- its request index, its position in that order (ADR-012 §13.5); a
  second-kind item's index is past the last record's (below);
- the record's occurrence key, and that key's node (`WireNodeId`);
- the record's capability kind;
- its extent classification, as `RequestWriter::item` computes it from the
  record's `ClaimExtent` (FR-097);
- its unbounded domains: the `DomainKey` and kind of each domain of an
  `Unbounded` extent, in key order, and none for a `Bounded` one;
- the record's result bound, as the `WireNodeId` of its FR-092 type node;
- its direct conversion context, as `Option<OccurrenceKey>`: the canonical
  `OccurrenceKey` of the `expression` occurrence for the narrow that
  directly wraps this record's scalar application, or `None` when the
  record's result bound is the application's own result type;
- the record's `Option<PathConditionFrameId>` terminal reference, also
  exposed by `RequirementItem::path_condition_frame()`, and its borrowed
  `path_condition()` view of canonical `PathGuard` values obtained by walking
  the shared frame table once per iteration. `RequirementMap::path_condition_frames()`
  exposes that table by borrow to consumers such as the driver; items built
  from one map share it;
- for a `probabilistic-satisfaction` record, its evidence kind, by the
  rule of "Evidence kind of a probabilistic item" below;
- its requirements: `hybrid-dynamics` for a `temporal-satisfaction` record
  whose claim is a hybrid claim (FR-447), `task-product` for a release-backed
  `schedulability` record (FR-246), none for every other record;
- its candidate outcome, `Registry::candidates(kind, evidence kind when
  probabilistic, requirements, named backend)` by this requirement's
  candidate rules.

#### Evidence kind of a probabilistic item

- When the request names no evidence selection, the request builder SHALL
  write one item for a `probabilistic-satisfaction` record, carrying the
  record's evidence kind (FR-195: `exact` for an exact-only claim,
  `statistical` otherwise).
- When the request names one evidence kind, the request builder SHALL
  write one item for each `probabilistic-satisfaction` record, carrying
  that kind, whatever the record's evidence kind.
- When the request names both evidence kinds, the request builder SHALL
  write each `probabilistic-satisfaction` record's item at the record's own
  request index carrying the record's evidence kind, and SHALL then append,
  after the item of the last record, one second-kind item per such record
  in record key order, carrying the other evidence kind, the record's
  occurrence key and node, and the next request index (FSpec FR-290: "One
  claim may be requested twice, once per evidence kind"). With `n` records
  and the `j`-th probabilistic record (from 0) in key order, its
  second-kind item's request index is `n + j`. The two items of one claim
  settle separately.
- The evidence selection SHALL leave the request index of every record's
  item unchanged: the item at index `i` is the item of the record at
  position `i` in key order under every selection, so FR-395's pairing key
  names the same item whichever evidence kinds a request names.
- The request builder SHALL write no evidence kind on an item of any other
  capability kind, and the evidence selection SHALL leave those items
  unchanged.
- An item the request builder writes SHALL always carry exactly one of the
  labels `statistical` and `exact`; the absent and unknown evidence-kind
  refusals of FR-290 arise only for an item a caller builds without the
  request builder.

An item whose candidate set is empty or whose extent is unbounded is
written like any other and settles at negotiation (`unsupported` or
`requires-bound`). Two records at one node (two occurrences of one
application) are two items with their own request indices and occurrence
keys.

An item's request index is its position in the package order; a
second-kind item's index follows every record's (see "Evidence kind of a
probabilistic item"). FR-395's call
association names an item by the package's `package_id` and this request
index (FR-395, "Pairing key"), and the item written at that index carries the member's key.

The path condition is the record's guard chain, outermost first. Each guard
is the canonical `PathGuard` value: the guard expression's `OccurrenceKey`
and required Boolean outcome (`holds`). `RequirementItem::path_condition()`
SHALL expose a borrowed `PathConditionView` over the shared parent-linked
frame table and that item's terminal frame id. Its iterator yields the same
ordered `PathGuard` values without translating or changing them; it SHALL
NOT allocate or retain an expanded `Vec<PathGuard>` per item. Items built
from one requirement map share the frame table. An unguarded requirement
record yields an empty view.

`RequirementItem::conversion_context()` SHALL expose the record's direct
conversion context as `Option<&OccurrenceKey>`. This value is carried once
per requirement occurrence, independently of the `WireNodeId` shared by the
scalar application. For each item, the driver SHALL associate the context
with the item by its occurrence key/request index; it SHALL NOT select a
conversion by expression node alone. A record whose result bound comes from
the application's own result type yields `None`. A record whose result bound
comes from a narrow carries exactly the direct (innermost) narrow's
occurrence key; no outer conversion replaces it. The narrow is context only
and does not add a requested item, routed item or claim. The driver's mapping
passes that occurrence's conversion context to IR together with the item's
root. A bare `lower([add])` call remains governed by the Contract IR API and
this requirement does not make FSL discover a reverse narrow for it.

The orchestrating driver (T-13) reads nothing else about items from FSL. It
writes each item's kind, extent classification, named backend and
candidates into the FR-331 request, and joins CG's settlements to items by
request index. For a `requires-bound` item, it answers with a bounded
follow-up, a new FR-331 request (ADR-014 §4 "Bounded request"): it
supplies one `FiniteBound` for each of the item's unbounded `DomainKey`s,
and a fresh `RequestWriter` writes the follow-up as that request's single
item, index 0. `RequestWriter::bounded_item` SHALL take the originating
occurrence key as a parameter (design-level signature
`bounded_item(occurrence: OccurrenceKey, requirements: &Requirements,
bounds: BTreeMap<DomainKey, FiniteBound>) -> Result<RequestIndex,
BoundRefusal>`), and the item it writes SHALL carry that occurrence key,
with the occurrence key's node as its node. The driver writes at most one bounded follow-up per
record, so each record has at most one follow-up settlement, and joins it
to the record by occurrence key. Writing several bounded items for one
domain set with different bounds (FR-097-AC-3) stays a capability of the
writer; the driver uses one and writes no second follow-up for a record.
That driver rule is tested in agent-ix/filament-driver. It
passes the `supported` items to `routing::route`, and hands CG generation
each routed item's request index, occurrence key, node and result bound,
with the package's requirement records keyed by occurrence key (ADR-011
E7), resolving the node in the admitted v2 package.

### One capability type, no local duplicate

The registry SHALL import the capability-kind labels a backend advertises,
and the capability kind a requested item carries, from the one canonical
`Capability` type. The FSL source tree SHALL define no second type, in the
registry module or elsewhere in `#185`'s scope, whose variants name FR-290's
capability-kind labels.

### Probabilistic evidence kinds are checked at descriptor admission

When a `BackendDescriptor` advertises `probabilistic-satisfaction`,
`descriptor_from_manifest` (and `BackendDescriptor::new` for already-typed
input) SHALL require a nonempty evidence-kind set whose
members are each byte-equal to `statistical` or `exact` (FR-290, "Evidence
kinds"). If the set is absent or empty, or any member is not one of those two
labels, `descriptor_from_manifest` SHALL refuse the registration with
`invalid_capability`/`unknown-evidence-kind`, keyed by the descriptor's
`BackendId`. This check SHALL finish before the descriptor is inserted into the
registry or used for candidate computation. The refused descriptor contributes
no registration, and any registration already held under that identity stands.

`descriptor_from_manifest` SHALL judge the evidence-kind labels after every
advertised pair, `domains` and `fairness_kinds`, so a registration with an
earlier defect and an evidence defect refuses with the earlier cause. It SHALL
ignore evidence-kind labels supplied for a backend that advertises no
`probabilistic-satisfaction` kind, so the descriptor holds none, defective or
not. It SHALL read a label repeated within the labels as one member, because
FSpec FR-290 states the evidence kinds as a set; this differs from `domains`
and `fairness_kinds`, whose repeat FR-057 and FR-134 refuse.

A descriptor that advertises no `probabilistic-satisfaction` kind SHALL NOT
require evidence-kind labels for admission. FSL SHALL preserve the accepted
labels on the admitted descriptor for the registered backend contract; this
requirement assigns no new evidence-kind vocabulary or alias.

### Dynamics are checked at descriptor admission

When a `BackendDescriptor` advertises `temporal-satisfaction` and supplies
`dynamics`, `descriptor_from_manifest` (and `BackendDescriptor::new`) SHALL
refuse the registration with `invalid_capability`/`invalid-dynamics`, keyed
by the descriptor's `BackendId`, when the member is not a list
(`not-a-list`), is empty (`empty`), holds a label other than `discrete` and
`hybrid` (`unknown-label`), repeats a label (`duplicate-label`), or holds
`hybrid` while the descriptor's `bounds` lack `max_solver_steps` or
`max_solver_time` (`missing-bounds`, naming the first absent limit in that
order), reporting the first defect in that order (FSpec FR-193 "Routing a
hybrid item"). It SHALL judge `dynamics` after every advertised pair,
`domains`, `fairness_kinds` and the evidence kinds, so a registration with an
earlier defect refuses with the earlier cause, and SHALL ignore a `dynamics`
supplied for a backend that advertises no `temporal-satisfaction`, so the
descriptor holds none. The check SHALL finish before the descriptor is
inserted into the registry; the refused descriptor contributes no
registration, and any registration already held under that identity stands.
An admitted descriptor SHALL keep `dynamics` exactly as supplied: a
descriptor that supplies none holds none, and every FR-331 manifest FSL
writes from it carries no `dynamics` member, so the descriptor of such a registration (the production engines en-1 and en-6 both supply none) and the request identity (FSpec FR-331, "Request identity") of
every temporal request over it are those it has without this member.
`{discrete}` is only how candidate computation reads an absent member. A
descriptor that supplies `["discrete"]` explicitly holds a different
`dynamics` set, so two registrations of one identity
that differ only in absent and explicit `["discrete"]` conflict as
FR-075-AC-4 states.

### Memory models are checked at descriptor admission

When a supplied `memory_models` member is empty, repeats a model, or belongs
to a descriptor that does not advertise `temporal-satisfaction`,
`descriptor_from_manifest` SHALL refuse the registration with
`invalid_capability`/`invalid-memory-models`, keyed by `BackendId`
([FSpec FR-272](ix://agent-ix/filament-specification/FR-272)). The refusal SHALL retain respectively `empty`,
`duplicate-label` with the repeated model's label, or `non-temporal` as its
typed defect. For a supplied member, the non-temporal check precedes the
empty and duplicate checks; an absent member remains admitted and advertises
`sc` only ([FR-226](FR-226-state-the-code-link-preconditions-of-a-weak-memory-verdict.md)).

The conversion SHALL judge `memory_models` after advertised pairs,
`domains`, `fairness_kinds` and evidence kinds, before reductions and before
the wrapper's dynamics or `max_cases` checks, preserving the earlier cause
when more than one member is defective. The refused descriptor SHALL NOT
be inserted, contribute a candidate, or withdraw an earlier registration
under its identity. `invalid-dynamics` continues to name dynamics defects;
this requirement changes no other member's cause.

### Reading a `backend` member

A candidate's wire form is ADR-013 O-19's `backend` member, the backend
identity string alone. When FSL reads one, it SHALL keep the identity
verbatim, with no normalization (ADR-013 C-27). If the member is empty, then
FSL SHALL refuse it.

Writing a candidate's identity and reading it back SHALL give the same
candidate.

### A repeated identity conflicts whatever its manifest

If a registration names a `BackendId` the registry already holds, the
registry SHALL refuse the identity, whatever the two registrations'
manifests and even when every member is equal (FSpec FR-290-AC-10, TC-282).
A different identity is a different registry key and is not a
duplicate-registration conflict:

- If the two are equal in every member, the registry SHALL still refuse the
  identity; an equal repeat is not merged (FR-075-AC-7).
- If the two differ in any member, the registry SHALL refuse the identity
  once with `invalid_capability`/`duplicate-backend`, keyed by the identity,
  SHALL withdraw the held registration, and SHALL treat the identity as permanently
  unregistered: a later registration of it, even one identical to an earlier
  registration, is refused on arrival, and a request naming it receives the
  unknown-backend marker (FR-075-AC-4).

The registry snapshot SHALL be a function of the set of admitted
registrations it has received, independent of the order they arrived in:
two registries built from the same registrations in different orders SHALL
be equal, SHALL report the same registration refusals in the same order,
and SHALL compute identical candidate sets for every item (FR-075-AC-2,
FR-075-AC-4, FR-075-AC-7).

### The registry is an ordinary value, not ambient state

The registry SHALL be an ordinary value (for example a `BTreeMap` keyed by
`BackendId`) built by the orchestrating driver and passed as an argument to
every consumer (ADR-012 §7.1). No registry consumer SHALL read backend
registrations through a global, a `static`, a `OnceLock`, a `thread_local!`,
or a plugin-discovery mechanism such as `inventory`, `linkme` or `ctor`
(ADR-012 §5.3; FR-080 records the gates that enforce this).

### Registries agree regardless of build order

Two registries built from the same set of `BackendDescriptor` values, added
in any order, SHALL be equal, SHALL report the same registration refusals in
the same order, and SHALL compute the identical candidate set, in the
identical order, for every item. This holds whether or not the set contains
two or more registrations of one identity: candidate
computation, and the conflict/refusal state, SHALL depend only on the
registry's contents and the requested item, never on the order registrations
were added.

## Constraints

| ID | Constraint | Type | Validation |
|----|------------|------|------------|
| FR-075-CON-1 | The registry module SHALL depend on no ambient global, thread-local, or link-time registration mechanism (`inventory`, `linkme`, `ctor`) | Design | Test (TC-205, TC-206) |

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-075-AC-1 | For a non-probabilistic item, given a registry holding one backend that advertises the item's capability kind and no named backend, the candidate set is exactly that backend; a backend not advertising the kind is excluded. For `probabilistic-satisfaction`, a backend is a candidate only when it advertises both the kind and the item's exact evidence kind; neither `statistical` nor `exact` substitutes for the other. A state-graph item is also matched by exact form as FR-075-AC-21 specifies. | Test (TC-193) |
| FR-075-AC-2 | Given two registries built by adding the same set of `BackendDescriptor` values in two different orders, the two registries are equal, they report the same registration refusals in the same order, and computing candidate sets for the same set of items against each yields identical sets in identical order for every item -- including probabilistic items and a set that contains two registrations of one identity with equal complete descriptors and a conflicting pair under another. | Test (TC-194) |
| FR-075-AC-3 | Given a request naming a `BackendId` the registry does not hold, the result is the unknown-backend marker carrying that identity, distinguishable from an empty candidate set (which arises when a registered backend does not advertise the item's kind or exact probabilistic evidence kind, or no registrant advertises that required combination). | Test (TC-195) |
| FR-075-AC-4 | Given a registration naming a `BackendId` already held by the registry with an unequal descriptor, including one differing in `state_graph_forms`, the identity is refused once with `invalid_capability`/`duplicate-backend`, keyed by the identity; the held registration is withdrawn, the identity is permanently unregistered (a later registration of it, even an identical one, is refused on arrival, and a request naming it receives the unknown-backend marker), and registrations of other identities are unaffected. | Test (TC-196, TC-447, TC-193) |
| FR-075-AC-5 | The registry module's public and internal capability-kind matching uses only the canonical `Capability` type; no enum defined inside `#185`'s scope carries variants named for an FR-290 capability-kind label. | Test (TC-193) |
| FR-075-AC-6 | A `backend` member written from a candidate and read back equals it, an identity with leading and trailing spaces is kept verbatim, and an empty identity refuses. | Test (TC-433) |
| FR-075-AC-7 | Given a registration naming a `BackendId` already held by the registry with equal identity, provider origin, advertised pairs, retained `domains`, evidence-kind set, dynamics set and `state_graph_forms` set, the identity is refused once with `invalid_capability`/`duplicate-backend`, keyed by the identity, exactly as FR-075-AC-4 states: the registry holds no registration of it, a request naming it receives the unknown-backend marker, and registrations of other identities stand; two or more equal registrations are not merged. A different identity is a different registry key. | Test (TC-447, TC-448, TC-982, TC-193) |
| FR-075-AC-8 | Given the checked package of FR-062's RR-5 (`function sq using v(x: Int[0, 9]): Integer pure { (x + 1) * (x + 1) }`) and a registry holding one backend advertising `value-validity` in `bounded` mode, and no named backend, the request builder returns exactly one `RequirementItem` per requirement record, in bytewise occurrence-key order with request indices 0, 1, 2: the two `+` records are two items with the same node and distinct occurrence keys, and every item is `value-validity`, classified `bounded`, with no unbounded domain, its record's result bound, and that one backend as its candidate set. With RR-6 (`n + 1` over `n: Integer`), the one item is classified `unbounded` with `finite_bound_available` true and carries one unbounded domain, `Integer` at `n`'s parameter node, and a bounded follow-up that supplies an `IntegerRange` for that key is a new request whose single item has request index 0, is classified `bounded` and carries the occurrence key passed to `bounded_item`, the original item's, and the follow-up request holds exactly one item for that occurrence key. With RR-16, the two `+` items carry result bounds `Int[0, 10]` and `Int[0, 20]`. With a registry advertising no `value-validity`, every item is still returned, each with an empty candidate set. With a named unregistered backend, every item carries the unknown-backend marker. A package with no records gives no items. | Test (TC-449) |
| FR-075-AC-9 | For the checked function `function f using v(x: Int[0, 9], p: Boolean): Integer pure { if p then x + 1 else x + 1 }`, the two `x + 1` records share the same application node and have distinct occurrence keys. Their items preserve the two terminal frame ids and each item's borrowed `path_condition()` view yields the exact `if p` guard occurrence, with holds true for the then occurrence and false for the else occurrence. The table is shared by both items; neither item stores an expanded guard vector, and an unguarded item's view is empty. | Test |
| FR-075-AC-10 | A descriptor advertising `probabilistic-satisfaction` with evidence kinds `{statistical}`, `{exact}` or `{statistical, exact}` is admitted and retains exactly the supplied set on the descriptor. | Test |
| FR-075-AC-11 | A descriptor advertising `probabilistic-satisfaction` with an absent evidence-kind set, an empty set, or any member other than the exact labels `statistical` and `exact` is refused by `descriptor_from_manifest` with `invalid_capability`/`unknown-evidence-kind`, keyed by `BackendId`, before registry insertion; it contributes no candidate and leaves any earlier registration under that identity standing. The same conversion judges the labels after every advertised pair, `domains` and `fairness_kinds` (a registration with an earlier defect refuses with the earlier cause), ignores labels supplied for a backend advertising no probabilistic kind, and reads a repeated label as one member. | Test |
| FR-075-AC-12 | A descriptor that advertises no `probabilistic-satisfaction` kind is admitted without evidence-kind labels, and its admission is unaffected by whether it advertises any of the other eleven kinds. | Test |
| FR-075-AC-13 | For a probabilistic item naming `statistical` or `exact`, the candidate set contains exactly registrations advertising that same evidence kind; a registration advertising only the other evidence kind is excluded, including when it is the only registration. Missing or unknown evidence remains available to downstream negotiation for the corresponding invalid-request refusal and is not substituted. | Test (TC-980, TC-983) |
| FR-075-AC-14 | Two registrations identical in every descriptor member except that their evidence-kind sets differ are conflicting descriptors: the registry refuses the identity with `invalid_capability`/`duplicate-backend`, withdraws its registration, and reports no candidate for it; equal complete descriptors are refused as well under FR-075-AC-7. A request naming a registered backend with the nonmatching evidence kind has an empty candidate set. | Test (TC-981, TC-983) |
| FR-075-AC-15 | For every request item, `conversion_context()` returns the record's direct conversion context as `Option<&OccurrenceKey>`, separate from `result_bound()`. In FR-062 RR-16, the two requirement records share the `+` node but have distinct occurrence keys and directly wrapping narrow occurrence keys; the builder returns two items in occurrence-key order, and each item's `conversion_context()` equals its own record's narrow occurrence key while its `result_bound()` is respectively `Int[0, 10]` or `Int[0, 20]`. A record with no directly wrapping narrow returns `None`; when the same application node occurs multiple times, each item retains its own site's context and no context is selected by the shared expression node key. The two narrow contexts add no `RequirementItem`, routed item or claim. | Test (TC-449) |
| FR-075-AC-16 | For `function f using v(a: Int[0, 9]): Int[0, 10] pure { a + 1 }`, the driver's IR call includes roots `[item.node(), conversion_context.node()]` (or the equivalent contextual entry point), with context paired to the item by request index and occurrence key. For RR-16, the driver makes this mapping independently for both items, which share the `+` node but have different request indices and conversion contexts: each item passes its own narrow context root, and neither context is swapped or selected by node key. In both vectors, the narrow is context only; it creates no additional requirement item, routed item or claim, and the routed claim remains the scalar application occurrence. A bare `lower([add])` call still returns the behavior specified by Contract IR and is not changed by this criterion. | Test (TC-449) |
| FR-075-AC-17 | For every `CallRequirement` of FR-395 over fixture K, `items_from_requirements` over the package's records yields at the member's request index an item whose `occurrence()` equals the member's key. | Test (TC-1089) |
| FR-075-AC-18 | Over a registry holding one registration advertising `probabilistic-satisfaction` with `{statistical}` (EN-4's manifest) and one with `{exact}` (EN-5's), and a package whose records in key order are FR-186's `P95` claim (index 0, record evidence kind `statistical`), FR-195's `FairTerminates` (index 1, record evidence kind `exact`) and a `value-validity` record (index 2): with no evidence selection the builder writes three items, `P95`'s naming `statistical` with candidates the EN-4 registration only and `FairTerminates`'s naming `exact` with candidates the EN-5 registration only; with the selection `exact` it writes three items, `P95`'s and `FairTerminates`'s each naming `exact` with candidates the EN-5 registration only, `statistical` never substituting; with both kinds it writes five items, indices 0 to 2 equal to the no-selection items, index 3 `P95`'s `exact` item (EN-5 only) and index 4 `FairTerminates`'s `statistical` item (EN-4 only), each with its record's occurrence key. The `value-validity` item is at index 2 and carries no evidence kind under every selection, and no written item settles `absent-evidence-kind` or `unknown-evidence-kind`. Each probabilistic item's unbounded domains are its record's, naming its claim, under every selection. | Test (TC-1163) |
| FR-075-AC-19 | Over a registry holding the fixture registration `fsl-model-check`, a discrete-only temporal-satisfaction registration like the production engines en-1 and en-6, advertising `temporal-satisfaction` with no `dynamics`, and a fixture hybrid registration `hybrid-fixture` advertising it with `dynamics` `{hybrid}` and `bounds` `{max_solver_steps: 1000000, max_solver_time: 60}`, the item of FR-447's `SlowEnough`, carrying `hybrid-dynamics`, has the candidate set `[hybrid-fixture]`, and the item of a temporal clause over a model without hybrid dynamics `[fsl-model-check]`; with `hybrid-fixture`'s `dynamics` `{discrete, hybrid}` the second item's set is `[hybrid-fixture, fsl-model-check]`; with only `fsl-model-check` registered the hybrid item's set is empty; naming `fsl-model-check`, the hybrid item's set is empty; a `value-validity` item's set is unchanged by every `dynamics`. Two registries built from these registrations in either order compute equal sets. | Test (TC-193) |
| FR-075-AC-20 | `descriptor_from_manifest` refuses a `temporal-satisfaction` descriptor whose `dynamics` is `[]`, `["hybrid", "hybrid"]`, `["continuous"]`, `"hybrid"`, or `["hybrid"]` with `bounds` lacking `max_solver_time`, with `invalid_capability`/`invalid-dynamics` keyed by `BackendId`, retaining `empty`, `duplicate-label`, `unknown-label`, `not-a-list` and `missing-bounds` naming `max_solver_time`, before insertion and leaving an earlier registration of that identity standing; one with a `fairness_kinds` defect as well refuses `invalid-fairness-kinds`; a `dynamics` on a descriptor advertising only `value-validity` is ignored and the descriptor is admitted holding none; a descriptor with no `dynamics` is admitted holding none and is read as `{discrete}` for candidates, and the manifest FSL writes from the fixture registration `fsl-model-check`'s descriptor carries no `dynamics` key, its RFC 8785 bytes equal to those of the same descriptor written without the member, so a temporal request over it keeps its request identity; a registration of the fixture's identity supplying `dynamics` `["discrete"]` beside one supplying none is refused `duplicate-backend`. Two registrations of one identity differing only in `dynamics` conflict as FR-075-AC-4 states. | Test (TC-193) |
| FR-075-AC-21 | For each FR-390 state-graph form, the request builder carries its exact `StateGraphFormKind` derived from the checked claim's `StateGraphForm`, and the candidate set contains exactly registrations whose typed `state_graph_forms` includes that value, subject to the temporal-dynamics rule; a descriptor with no `state_graph_forms` matches no state-graph form; a temporal-formula item and every other capability kind is unaffected by `state_graph_forms`; two otherwise identical descriptors with different form sets conflict under FR-075-AC-4. | Test (TC-193) |
| FR-075-AC-22 | `descriptor_from_manifest` admits a temporal descriptor with any nonempty, duplicate-free subset of `possible`, `always-possible` and `unique-path`, admits the member absent as no state-graph forms, and refuses an empty, duplicate or unknown list, a present non-array member, or the member on a descriptor without `temporal-satisfaction` with `invalid_capability`/`invalid-state-graph-forms`, keyed by backend identity, before registry insertion and leaving an earlier registration standing. | Test (TC-193) |
| FR-075-AC-23 | Over `Engines::fsl()`'s registry, a `schedulability` record with release-backed `false` gives an item with no `task-product` requirement whose unnamed candidate set is `[en-7]`, and naming `en-6` gives the empty set (the item settles `unsupported`); the same record with release-backed `true` carries `task-product`, its matching set is `[en-6, en-7]`, unnamed it narrows to `[en-7]` (FR-962) and never settles `ambiguous-backend`, and naming `en-6` gives `[en-6]`. Swapping the registration order changes none of these sets. | Test (TC-3009) |
| FR-075-AC-24 | An empty temporal `memory_models`, a temporal list repeating `sc`, and a supplied member on a non-temporal descriptor refuse with `invalid_capability`/`invalid-memory-models`, retaining the backend identity and respectively `Empty`, `DuplicateModel("sc")` and `NonTemporal`; the catalog code and displayed refusal name that same dedicated cause. An absent member remains admitted, an earlier evidence-kind defect wins, an earlier registration stands, and the dynamics wrapper preserves both valid memory models and this refusal. Other member causes are unchanged. | Test |
| FR-075-AC-25 | A descriptor with FSpec FR-349 `obligation_forms` retains its exact nonempty typed set alongside the independently advertised capability and mode pairs. The FR-331 manifest projects those forms under its existing member with stable ordering and preserves omission when the descriptor does not declare forms. Different form sets are different registrations. An explicitly named linked solver that cannot discharge the checked item's form settles typed unsupported with the form in its detail before execution. | Test |

## Dependencies

- [ADR-012](../decisions/ADR-012-semantic-family-extension-contracts.md) §7.1
  and §7.2 fix the registry's shape (an ordinary value, built once, passed as
  an argument) and the candidate-computation algorithm this requirement
  implements; §5.2 lists the explicit registry failure cases FR-075-AC-3 and
  FR-075-AC-4 verify.
- [FR-057](FR-057-admit-shared-capability-kinds.md) admits the twelve FR-290
  capability-kind labels into FSL and states the same candidate-set rule from
  the composed-linker admission side; this requirement implements it at the
  registry.
- [FR-290](ix://agent-ix/filament-specification/FR-290) (filament-specification)
  is the normative source for the twelve capability-kind labels, the
  `(kind, mode)` advertisement shape, and the candidate-set ordering rule
  this requirement's Outputs section restates. Its "Candidate set and
  negotiation" section (FR-290-AC-10) is also the normative
  source for the duplicate-identity rule
  FR-075-AC-7 and FR-075-AC-4 implement.
- [filament-spec-language#185](https://github.com/agent-ix/filament-spec-language/issues/185)'s
  issue body describes "the canonical six-kind `Capability` value type,"
  taking the `protocol` family's six members (FR-290's `Families` table, the
  set FR-060 dispatches independently) as the whole vocabulary. That phrase
  is stale: FR-290's "Vocabulary authority" section states verbatim that its
  twelve labels, not six, "are the single capability-kind vocabulary of the
  Filament ecosystem," from which "`filament-spec-language`'s `Capability` type,
  the backend descriptors registered in its registry... take their
  members." FR-290 governs; this requirement and FR-057 specify against the
  twelve-label vocabulary throughout, and #213's `Capability` type is expected
  to carry all twelve.
- The canonical `Capability` value type and its outcome constructors are
  owned by [filament-spec-language#213](https://github.com/agent-ix/filament-spec-language/issues/213);
  this requirement consumes that type and specifies no shape for it.
- [FR-080](FR-080-registry-evidence-and-gates.md) records the permutation
  property test (FR-075-AC-2, evidenced by TC-194) as part of the ADR-012
  §5.3 registry evidence obligations, and the `cargo-deny`/lint gates that
  enforce FR-075-CON-1.

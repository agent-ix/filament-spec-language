---
id: FR-057
title: "Admit exactly the shared FR-290 capability kinds"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-002
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-036
    type: traces_to
  - target: ix://agent-ix/filament-specification/FR-290
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-271
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-272
    type: depends_on
  - target: ix://agent-ix/filament-specification/AD-010
    type: depends_on
  - target: ix://agent-ix/filament-specification/AD-016
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-331
    type: references
  - target: ix://agent-ix/filament-specification/FR-838
    type: references
  - target: ix://agent-ix/filament-specification/FR-833
    type: references
  - target: ix://agent-ix/filament-specification/FR-776
    type: references
---
# FR-057: Admit exactly the shared FR-290 capability kinds

## Description

When a requested clause/capability pair reaches the FSL composed linker, the
linker SHALL admit its capability label only if the label is exactly one of the
twelve capability kinds of vocabulary `filament.capability-kind/v1`, which
`ix://agent-ix/filament-specification/FR-290` fixes.

The FSL `Capability` type is language admission only (filament-specification
AD-016, arrow 1). It names which claim a declaration requests. It grants no
checking, lowering, proof or execution, and it negotiates nothing.

## Admitted vocabulary

Capability vocabulary `filament.capability-kind/v1` is the FR-290 Values table in
filament-specification
([filament-specification#135](https://github.com/agent-ix/filament-specification/pull/135)).
It admits these twelve labels and no others. The labels, their meanings, their
families and their spelling are FR-290's. FSL defines no local alias,
abbreviation or extra member.

| Label | FR-290 family |
| --- | --- |
| `value-validity` | value |
| `operation-contract` | state-model |
| `finite-replay` | finite-replay |
| `temporal-satisfaction` | temporal-trace |
| `global-conformance` | protocol |
| `monitorability` | protocol |
| `local-projection` | protocol |
| `refinement` | protocol |
| `realizability` | protocol |
| `composition` | protocol |
| `probabilistic-satisfaction` | probabilistic |
| `schedulability` | real-time |

## Inputs

- A requested clause/capability pair: a namespace-local declaration, one
  capability label and a `required` flag
  ([FR-036](FR-036-link-composed-native-packages.md)).
- For a serialized carrier of capability labels that FSL reads: its declared
  capability vocabulary identity.
- For a backend registration: the (kind, mode) pairs the backend advertises
  and, when it advertises `probabilistic-satisfaction`, its evidence-kind
  labels.

## Outputs

- For an admitted label: the one `Capability` value whose label is that label,
  retained in the requested pair unchanged.
- For a refused pair: a refusal with code `invalid_capability`, cause
  `absent-kind` or `unknown-kind`, the exact received label bytes when present,
  and the pair's request index. The refused pair stays at its request index in
  the request report.
- For a refused carrier: a refusal with code `invalid_capability`, cause
  `unsupported-version`, and the received identity or its absence. No request
  report is produced from a refused carrier.

## Behavior

### Diagnostic code

The FSL composed linker SHALL report every label refusal and carrier refusal
with code `invalid_capability` and exactly one cause from the closed set
`absent-kind`, `unknown-kind` and `unsupported-version`. Registration refusals
carry the registry causes below, including `invalid-fairness-kinds`
(FR-134), and family-checker refusals carry their own catalog codes.

`invalid_capability` and its causes are catalogued in
`filament.native.diagnostics/v1` (filament-specification FR-271
and FR-272), `invalid-fairness-kinds` included. It is a refusal of the request, not an unsupported backend
result, so `unsupported_projection` and `unimplemented_capability` are never
produced at admission.

### Spelling, identity and order

The FSL composed linker SHALL match a capability label by exact equality of its
decoded UTF-8 bytes with one admitted label.

The FSL composed linker SHALL NOT normalize a received label before matching.

The FSL composed linker SHALL treat two `Capability` values as equal exactly
when their labels are byte-equal.

The twelve kinds carry no order. Declaration order in the vocabulary table, in the
Rust type and in any serialization confers no strength, precedence or dispatch
priority. The FSL composed linker SHALL compare a set of kinds as a set.

The FSL composed linker SHALL keep the caller's request order. That order is
the request index identity FR-036 retains, not an order over kinds. Two pairs
with the same declaration and kind stay as two pairs at their own indices, each
with its own `required` flag; they are never merged.

Received label bytes count against the supplied-bytes limit of the FR-036
package accounting.

### Serialization and version

The FSL composed linker SHALL serialize a `Capability` value as its exact
FR-290 label as a JSON string.

When FSL emits a serialized carrier of capability labels, FSL SHALL declare
vocabulary identity `filament.capability-kind/v1` in it.

If a serialized carrier that FSL reads declares a vocabulary identity other
than `filament.capability-kind/v1`, or declares none, then FSL SHALL refuse the
carrier with `invalid_capability`/`unsupported-version`.

FSL SHALL NOT read any label of a carrier refused for its version.

The member that holds the identity on a cross-repository format belongs to
that format's owner (FR-290). On the backend-provider envelope it is
filament-specification FR-331's `capability_vocabulary`. The member on FSL's own
carriers is assigned under
[#211](https://github.com/agent-ix/filament-spec-language/issues/211).

### Refusal of labels outside the vocabulary

If a requested pair carries no capability label, or its label is JSON `null`,
then the FSL composed linker SHALL refuse the pair with
`invalid_capability`/`absent-kind`.

The FSL composed linker SHALL NOT default a missing label to any kind.

If a requested pair carries a label that is not byte-equal to an admitted
label, including the empty string or a non-string JSON value, then the FSL
composed linker SHALL refuse the pair with `invalid_capability`/`unknown-kind`,
naming the exact received bytes.

The FSL composed linker SHALL NOT map, alias or replace a refused label with an
admitted kind, and SHALL NOT attach a suggested replacement to the refusal.

If a refused pair is required, then the FSL composed linker SHALL report
complete admission unavailable. A refused pair that is not required does not
affect admission of the other pairs.

### Claim forms and their kinds

FSL's claim-form table below holds FR-290's claim-form assignment rows
and FSL's own `Value` function rows. Its kinds are FR-290's vocabulary. FSL
SHALL record for each requested item exactly one kind: the kind this table
gives the item's claim form. FSL SHALL record no kind for an expression
nested in a clause, such as a function application or a `case` expression.
A `Value` function declaration carries no clause; each scalar operation
application in its body is one claim of its own, its value validity
(FR-062 "Requirement records of a value function"):

| Claim form | Kind |
| --- | --- |
| Boolean clause over pure expressions, including function application (#217) | `value-validity` |
| Scalar operation application in a `Value` function body (FR-062): the application is defined and its result lies in its result bound (the target range of the narrow that wraps it, or its own result type), for every assignment of its extent roots under which its path condition holds | `value-validity`, one claim per occurrence |
| Narrowing conversion (`filament.op.numeric.narrow`) in a `Value` function body | none. When it wraps a scalar operation application, its target range is that application's result bound. When it wraps anything else, `check`'s `Coerce` range obligation discharges it (FR-093) |
| State clause containing a `case` expression over a sum type | `operation-contract`, one record, the clause's own; the `case` adds none |
| `case` exhaustiveness obligation | none; language admission discharges it (filament-specification FR-146), and an unproved obligation refuses as `undefined_expression`/`unproved-exhaustiveness` |
| Operation precondition, postcondition or invariant | `operation-contract` |
| Executable protocol-role check at the original bound operation-contract occurrence, with the checked FSpec FR-174 role projection as a premise | `operation-contract` |
| Frame obligation (`modifies`, `creates`, `deletes`) | `operation-contract` |
| Replay of one finite execution against protocol semantics | `finite-replay` |
| Initial or per-step obligation of a model refinement (ADR-020 RE-2), or a refinement implication between two operation contracts | `operation-contract`, one claim per implication |
| Abstraction relation (filament-specification FR-353) | none; it is a premise of the `operation-contract` claim it binds |
| Temporal requirement under a finite-trace or infinite-trace profile | `temporal-satisfaction` |
| State-graph claim, model-behaviour `hyper` clause, model claim of a step relation, or whole model refinement | `temporal-satisfaction` |
| Code claim of a step relation with every operation bound (FR-180) | `operation-contract`, separate from the model claim |
| Initialization, transition simulation, frame or no-divergence obligation of an implementation guarantee (FSpec FR-490) | `operation-contract`, carrying `correspondence` |
| Refinement between two protocols | `refinement` |
| Other protocol analysis claim | its `protocol`-family kind |
| Task-set schedulability or response-time claim (FR-246) | `schedulability` |

FR-507 supplies the complete FSL declaration-family mapping. A generated
obligation keeps its own claim identity; assigning its kind does not create
a source requirement record. Planner-local implementation guarantees and
fairness-correspondence items (FSpec FR-488/490) consume the required evidence
without creating backend request items. The ADR-017 RF-1 refinement corpus
gates remain tests of sampled cases.

The checked role projection supplies a premise and creates no executable
claim node. Model projection and finite protocol replay are separate model
items with their own `local-projection` and `finite-replay` kinds.

Under FSpec FR-838, a model-behaviour hyperproperty keeps its declared
execution quantifiers. A bound step relation compares independently invoked
operations under each lane's own invariants and effective precondition. Step
identities and declared clock and epoch references are checked operands with
their original identities. Neither adds a capability or reads a wall clock.
FR-252 owns logical timing obligations; physical elapsed time and WCET
require measured evidence. Task-set schedulability and response time go to
EN-7 by default under FR-246/962. Synthesis uses FR-754/1037; a candidate
retains that status after its own native check under FR-1082, and any proof
about it requires separate evidence.

### Kind applicability

A requested pair's kind applies to the declaration family that holds its
claim, not to a family fixed by the kind. The declaration families are
FSpec FR-290's seven labels (`value`, `state-model`, `temporal-trace`,
`relation-claim`, `protocol`, `probabilistic`, `real-time`), separate from
the FR-290 kind groups in this requirement's vocabulary table. FR-507 owns
the table of each family's applicable kinds and FSL's mapping from claim
forms to families. A family may admit more than one kind and a kind may apply
to more than one family: a `relation` clause with an implementation binding
holds a `temporal-satisfaction` claim and an `operation-contract` claim, both
on `relation-claim`. `finite-replay` applies to `protocol` only, because only
a choreography is replayed.

If a requested pair's kind does not apply to its claim's declaration family,
then the FSL composed linker SHALL record the pair as an inapplicable
capability, `invalid_capability`/`inapplicable-kind`, naming the family
(FR-507). A
required inapplicable pair makes complete admission unavailable. An
inapplicable pair withholds no declaration body from its family checker.

### Family-body admission

Checking a declaration's body under its semantic family is language admission,
not a capability kind. No capability request selects or withholds a body.

The FSL composed linker SHALL hand every declaration whose names resolved to
its family checker.

If the selected profile does not admit a declaration's family form, then the
family checker SHALL refuse it with `unsupported_construct`/`declaration-form`,
and the body is never represented as checked.

### Stage ownership

The FSL composed linker is the stage that declares a capability requirement. The
FSL composed linker SHALL retain every admitted requested pair, with its
declaration, kind and `required` flag, in the handoff FR-036 defines.

The FSL composed linker SHALL NOT read backend support, solver presence or
registration state when admitting a requested pair. Its admission entry point
takes no registry or backend parameter.

Each backend advertises (kind, mode) pairs by registering under one
registration contract (filament-specification AD-010 and FR-290). The registry,
the candidate sets it computes and the routing are implemented by
[#185](https://github.com/agent-ix/filament-spec-language/issues/185), which
consumes this type and defines no second capability vocabulary.

FSL reads no provider-manifest bytes. The driver reads a backend's FR-331
provider manifest, writes the FR-331 `manifest`, and registers the backend
with the backend identity, the advertised (kind, mode) labels, the manifest's
`domains`, present or absent, its evidence-kind labels when it advertises
`probabilistic-satisfaction`, and its `fairness_kinds` member exactly as
supplied, present or absent, labels and non-string values included, when it
advertises `temporal-satisfaction` (ADR-013 C-28; FR-134).

When a backend registers, the registry SHALL admit each advertised kind under
the same rules as a requested pair.

If a backend advertises an absent or unknown kind, or a mode other than
`bounded` or `unbounded`, then the registry SHALL refuse that backend's
registration with `invalid_capability` (`absent-kind`, `unknown-kind` or
`unknown-mode`), keyed by backend identity; the refused registration
contributes nothing, and any registration already held under that identity
stands.

The registry SHALL judge `fairness_kinds` after every advertised pair and
`domains`; FR-134 owns its refusals.

If a backend's `domains` is present and malformed, then the registry SHALL
refuse that backend's registration with `invalid_capability`/`invalid-domains`,
whatever (kind, mode) pairs it advertises. `domains` is malformed when it is
empty, holds a label that is not one of the four boundable FR-331 domain kinds
`collection`, `population`, `integer` and `recursive` (a non-boundable kind such
as `quantity` and a label not byte-equal to any FR-331 kind both count, and the
refusal names the received bytes), or repeats a kind. If a backend's `domains` is
absent, then the registry SHALL refuse its registration with
`invalid_capability`/`invalid-domains` only when it advertises a `bounded` pair;
a registration advertising only `unbounded` pairs is admitted without
`domains`. The registry SHALL judge `domains` after every advertised pair, so a
registration with both a pair defect and a `domains` defect refuses with the
pair's cause. An `invalid-domains` refusal is keyed by backend identity and
leaves a held registration standing, as the kind/mode causes do. An admitted
registration's descriptor SHALL keep its admitted `domains`, which
filament-contract-codegen reads through `BackendDescriptor::domains()` for FR-290's
domain-kind routing step. That routing step is filament-contract-codegen's, not
FSL's.

A second registration under an identity the registry already holds
is judged against the held descriptor (FR-075-AC-4, FR-075-AC-7,
filament-specification FR-290 "Candidate set and negotiation"): an equal
complete descriptor, including its evidence-kind set, repeats harmlessly, and an unequal one conflicts, refusing the
identity once with `invalid_capability`/`duplicate-backend` and withdrawing
the registration already held -- unlike the kind/mode and `domains` causes above,
this refusal does not leave the earlier registration standing.

For each admitted item, the registry SHALL compute the candidate set under the
FR-290 candidate-set rule from one immutable registry snapshot, and SHALL
return it as one typed value: the ordered candidate list, or the unknown-backend
mark carrying the named identity. That value is the item's `candidates` in the
filament-specification FR-331 request. The FR-331 envelope writer serializes it
under FR-331's member layout, which agent-ix/filament-specification#134 owns (ADR-013
QC-12, C-29); FSL defines no candidate-set wire of its own. A
candidate is a registered backend's identity; candidates are ordered bytewise
by identity. The FR-331 `manifest` the driver writes holds one
descriptor per backend in that snapshot. The snapshot is retained as assessment
provenance; a registration made during the request affects only later
requests. Each item also carries its extent and the extent classification
(`bounded` or `unbounded`) that
[#222](https://github.com/agent-ix/filament-spec-language/issues/222) defines.

Codegen's `negotiate_*` applies the generic candidate table (FSpec AD-016).
The checked linked implementation rule below runs before that table. For
generic items, Codegen settles from the candidate set and extent under
FR-290, evaluating an absent or unknown kind first, then an absent extent
classification, then this table top row first:

| Candidate set | Disposition |
| --- | --- |
| unknown-backend mark, or a registered backend with no negotiation arm | `invalid-request`, `invalid_capability`/`unknown-backend` |
| inconsistent with the manifest or the named backend, or containing a candidate that does not advertise the item's capability kind and, for a probabilistic item, its exact evidence kind | `invalid-request`, `invalid_capability`/`inconsistent-candidates` |
| empty | `unsupported`, warned, naming the item's kind and any named backend; `unsupported_projection`/`unsupported-requested-capability` |
| more than one, and the request names none | `invalid-request`, `invalid_capability`/`ambiguous-backend`, naming every candidate in candidate order |
| exactly one | that candidate's arm: `supported`, `requires-bound`, `unsupported` (warned) or `invalid-request` |

An item with no extent classification settles `invalid-request` with
`invalid_capability`/`absent-extent`.

The routing SHALL take settled dispositions as input data, and SHALL route an
item to its one candidate only when the item is settled `supported`.

The routing SHALL NOT make any selection depend on registration order, display
text or ambient global state. Generic items retain the candidate table above
and FSpec FR-776's selection rules.

For a checked linked implementation item, FSL SHALL apply the FSpec FR-290
operation-to-tool rule before the generic table, on the original admitted
subject, occurrence, operation laws, domain and extent. Before selection,
FSL checks in order for an absent or unknown kind, an inapplicable
declaration family, and an absent extent classification. The first
applicable refusal settles the item without dispatch. For an unnamed
obligation, prefer eligible Kani when it can exhaust the same finite claim
within its measured envelope, including an inductive obligation for which
both methods qualify over that domain. Otherwise prefer Verus when both
qualify. Select eligible Verus for a Verus-only universal or inductive
obligation, or when Kani cannot check the same laws and extent. An admitted
unmeasured finite encoding may run under containment without borrowing
qualification credit from another encoding. Bounded trace searches
keep their bounded extent under FSpec FR-839. Item options alone select no
provider. An explicitly selected provider stays binding. Explicit Kani on a
Verus-only obligation settles before dispatch as `unsupported` with
`unsupported_projection`/`unsupported-requested-capability`, retaining
`backend: kani` and `required_backend: verus` under FSpec FR-272-AC-9.
FSL settles a linked selection refusal before the candidate table and
preserves its cause. For a selected item, FSL passes the computed candidates
and original occurrence, backend and extent through the existing boundary.
Codegen consumes that selection and checks the candidate entry and selected
arm's domain and mode. No other provider retries that item. FSpec TC-271 NG-28
and FR-833-AC-25 own the dispatch controls. Full NG-28 dispatch qualification
is Planned; forwarding unchanged options and request identity is a separate
control.

### Absence, unsupported, refusal, timeout and hold

These cases are distinct. None of them is reported as another.

| Case | Where it is settled | Result |
| --- | --- | --- |
| Capability absence | FSL admission | Refusal `invalid_capability`/`absent-kind`. |
| Unknown kind | FSL admission | Refusal `invalid_capability`/`unknown-kind`. |
| Unsupported vocabulary version | FSL carrier read | Refusal `invalid_capability`/`unsupported-version`. |
| Backend absence: the candidate set is empty | Negotiation | `unsupported`, with one warning naming the item's kind and any named backend; `unsupported_projection`/`unsupported-requested-capability`. |
| Unsupported claim: the one candidate's arm does not discharge this IR form | Negotiation | `unsupported`, warned; `unsupported_projection`/`unsupported-requested-capability` (filament-specification FR-272). |
| Unbounded extent on a bounded-only candidate, finite bound available | Negotiation | `requires-bound`; the extent and the available finite bound predicate are [ADR-014](../decisions/ADR-014-temporal-trace-and-boundedness-architecture.md) §4's (#222). |
| Unbounded extent on a bounded-only candidate, no finite bound | Negotiation | `unsupported`, warned; `unsupported_projection`/`unbounded-extent`. |
| Several candidates and no named backend, an unregistered or arm-less named backend, inconsistent candidates, or no extent classification | Negotiation | `invalid-request`, with its `invalid_capability` cause. |
| Solver or tool absence: the routed backend's adapter probe finds its tool missing, errors or exceeds its limit | Run of a `supported` item | FR-331 result `unsupported`, warned, naming the kind, backend and tool; `unsupported_projection`/`tool-unavailable`. |
| Timeout | Run of a `supported` item | A run result mapped by the IR outcome map, never a disposition. |
| Hold | Nowhere | No stage produces a hold. |

A hold is a stage suspending an item's settlement until an external event, such
as a backend registration. No stage in this requirement produces one.

The routing SHALL NOT convert an `unsupported` item into a refusal or a hold,
and SHALL NOT delay any other item's routing because of it.

The FSL composed linker SHALL NOT produce a refusal from backend state.

Routing takes settled dispositions and nothing else. A run result, including a
timeout or a tool-absence result, is not a routing input, so no run result
changes an item's disposition or route, and routing has nothing to re-route or
re-run under another mode. Recording a tool-absence `unsupported` result, or a
`failed` result for a tool that changes after a passing probe, with
`unsupported_projection`/`tool-unavailable`, belongs to the FR-331 result
producer (filament-specification FR-290-AC-8, FR-331-AC-6). Artifacts the item
emitted before the probe are retained and carry no verdict. The probe's
placement belongs to filament-contract-codegen.

An `unsupported`, `requires-bound` or `invalid-request` item emits no substitute
artifact. Complete aggregate success over settled dispositions is the FR-331
accounting record's result, joined on the request index (filament-specification
AD-016).

### One negotiation cause type

FSL SHALL have exactly one source for the codes of three negotiation outcomes of
the table above, which FSL's own refusal and settlement sites also report. It is
two types:

- `NegotiationOutcome`, a fieldless enum with the members `UnknownBackend`,
  `AmbiguousBackend` and `UnsupportedRequestedCapability`, whose `code()`
  returns the outcome's `CatalogCode`: `invalid_capability`/`unknown-backend`,
  `invalid_capability`/`ambiguous-backend` and
  `unsupported_projection`/`unsupported-requested-capability`. It is the only
  definition of those three spellings in FSL.
- `NegotiationCause`, the same three outcomes with their payloads:
  `UnknownBackend` carrying the named `BackendId`; `AmbiguousBackend` carrying
  every candidate's `BackendId` in candidate order; and
  `UnsupportedRequestedCapability` carrying the item's `Capability` and any
  named `BackendId`. Its `outcome()` returns its `NegotiationOutcome`, and its
  `code()` is that outcome's `code()`.

The codes, their spelling and their meaning are filament-specification FR-290's and
FR-272's.

Both types are defined in `fsl_semantics::check::capability`, beside
`Capability`, which `UnsupportedRequestedCapability` carries. They are not in
`fsl-foundation`, because layer F cannot name the layer-3 `Capability` and a
string kind would be a second carrier of FR-290 labels (FR-057-AC-7). They are not
in `fsl-route`, because `fsl-replay` does not depend on `fsl-route` (ADR-011
X-10). `fsl-route`, `fsl-replay`, `fsl-analyze` and `fsl-conformance` each
depend on `fsl-semantics`.

`fsl-route` SHALL re-export both types at its crate root. For generic items,
`Registry::candidates` returns the candidate outcome as data and Codegen's
`negotiate_*` owns the conversion to the table's disposition (FR-281, AD-016).
The checked linked refusal above uses the existing typed outcome and cause;
it does not add a generic candidate-to-cause conversion.

A consumer imports the types and does not copy the spellings.

Each refusal, settlement or unavailability cause in FSL's shipped source that
carries one of the three codes SHALL build it from `NegotiationCause::code()`
when it holds the payload, and from `NegotiationOutcome::code()` when it does
not, such as the `fsl-replay` unavailability causes that hold no item kind or
named backend.

### One capability type

FSL SHALL have exactly one type that carries capability-kind labels: the
canonical `Capability` value type that
[#213](https://github.com/agent-ix/filament-spec-language/issues/213) implements
from this requirement.

Other FSL types named for capabilities carry no capability kind and admit no
FR-290 label. These include the complete-V1 feature identifier and the
checker's definition permissions. Their ownership is decided in #211.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-057-AC-1 | Each of the twelve labels in this requirement's v1 table is admitted and round-trips to a byte-identical JSON string. The admitted set equals that table's twelve values exactly, with no extra and no missing member. | Test (TC-153, TC-970) |
| FR-057-AC-2 | A missing or `null` label refuses with `invalid_capability`/`absent-kind` and is never defaulted. Every other label that is not byte-equal to an admitted label refuses with `invalid_capability`/`unknown-kind` and names the received bytes. This includes `""`, a non-string value, a case variant (`Global-Conformance`), a separator variant (`value_validity`), a display form (`Operation contract`), a padded label (` composition`), a Rust variant name (`ValueValidity`) and each of `FamilyCheck`, `StateOperation`, `FiniteReplay` and `TemporalProjection`. No refusal carries a replacement kind. A refused pair stays at its index; a refused required pair makes complete admission unavailable. | Test (TC-153) |
| FR-057-AC-3 | A carrier FSL reads that declares `filament.capability-kind/v1` is read. A carrier that declares no identity, or any other identity string, refuses with `invalid_capability`/`unsupported-version`, naming the received identity or its absence, and none of its labels is read. | Test (TC-154) |
| FR-057-AC-4 | Kind equality is label equality for all twelve kinds. Permuting a set of kinds leaves set comparison unchanged. Permuting the requested pairs changes only request indices, and each pair keeps its own kind. Two pairs with the same declaration and kind both stay at their own indices. | Test (TC-153, TC-972) |
| FR-057-AC-5 | The admission entry point takes no registry or backend parameter. Admitting the same requested pairs yields identical admitted pairs and static meaning whatever backends are registered. A declaration whose names resolved reaches its family checker without any capability request. | Test (TC-155) |
| FR-057-AC-6 | Given settled dispositions in which one item is `unsupported` for an empty candidate set and one is `supported`, routing routes only the `supported` item. The `unsupported` item gets no target and no artifact, and is not turned into a refusal or a hold. The other item routes without delay. | Test (TC-155) |
| FR-057-AC-7 | The FSL source tree defines one type carrying capability-kind labels, and no other type parses or emits an FR-290 label. | Test (TC-153) |
| FR-057-AC-8 | A backend registration advertising an absent or unknown kind or an unknown mode is refused with `invalid_capability` and its cause, keyed by backend identity; the refused registration contributes nothing, and any registration already held under that identity stands. A registration repeating an already-held identity with an equal complete descriptor is not refused; with an unequal descriptor, every registration of that identity -- the one already held and the new one -- is refused `invalid_capability`/`duplicate-backend` and the held registration is withdrawn (FR-075-AC-4, FR-075-AC-7). Candidate sets, their order, and the routing of `supported` items are identical under every registration order; under the generic candidate rule, two capable backends with no named backend yield two candidates unless FSpec FR-776 narrows the set. | Test (TC-155) |
| FR-057-AC-10 | Each requested item has its listed kind. The model and code claims of a bound step relation keep separate identities and kinds. A model refinement's generated initial and per-step obligations keep `operation-contract` and their own identities. A scalar operation application in a `Value` function body requests `value-validity` once per occurrence (FR-062-AC-13). Nested operands, `case` exhaustiveness and an abstraction relation add no request item. | Test (TC-153, TC-160) |
| FR-057-AC-11 | Each kind is applicable to exactly the declaration families whose FR-507 row lists it. A required `operation-contract` request on a state declaration is admitted; a `finite-replay` request on a state declaration and a `probabilistic-satisfaction` request on a state declaration are inapplicable, name the declaration family `state-model`, and leave its body reaching its family checker; a `probabilistic-satisfaction` request on a probabilistic claim, a `schedulability` request on a task-set claim, and both the `temporal-satisfaction` model claim and the `operation-contract` code claim of one `relation` clause with an implementation binding are applicable (FR-507). | Test (TC-115, TC-971, TC-1302) |
| FR-057-AC-12 | A registration whose `domains` is present but empty, holds `quantity`, `loop`, `infinite-trace` or a label not byte-equal to an FR-331 domain kind (such as `Collection`), or repeats a kind, is refused `invalid_capability`/`invalid-domains`, keyed by backend identity, both when it advertises a `bounded` pair and when it advertises only `unbounded` pairs; a refusal for an unknown or non-boundable label names the received bytes. A registration with no `domains` is refused `invalid-domains` when it advertises a `bounded` pair and is admitted when it advertises only `unbounded` pairs. A registration with both a pair defect and a `domains` defect refuses with the pair's cause. A registration whose `domains` holds each of `collection`, `population`, `integer` and `recursive` once is admitted, and its descriptor's `domains()` returns those four kinds. | Test (TC-155) |
| FR-057-AC-13 | The family projection for each capability label equals the FR-290 family column in this requirement's table, including `probabilistic-satisfaction` → `probabilistic` and `schedulability` → `real-time`; it introduces no FSL alias. | Test (TC-971) |
| FR-057-AC-14 | **RETIRED in #2518 (the composed linker is deleted); historical only. Spine stage ownership is FR-057-AC-5 and FR-057-AC-11.** The composed admission stage projection preserves this requirement's stage ownership for every kind: requested labels are admitted by the composed linker without registry input; advertised labels are admitted by `descriptor_from_manifest`; and candidate sets are computed by the registry only after descriptor admission. | Test (TC-973) |
| FR-057-AC-15 | `NegotiationOutcome::code()` returns `invalid_capability`/`unknown-backend` for `UnknownBackend`, `invalid_capability`/`ambiguous-backend` for `AmbiguousBackend` and `unsupported_projection`/`unsupported-requested-capability` for `UnsupportedRequestedCapability`, and each `NegotiationCause` returns its outcome and that outcome's code with the payload it carries. For generic items, Codegen's `negotiate_*` owns the candidate-to-disposition table (FR-281, AD-016). Checked linked admission and selection use the FSL rule above. | Test (TC-155) |

## Dependencies

- filament-specification FR-290 (`ix://agent-ix/filament-specification/FR-290`) owns the kind vocabulary (the twelve labels, their
  meanings and families), (kind, mode) advertisement, the candidate-set rule
  and the tool-absence result. Its FR-290-AC-4 owns the backend-absence
  settlement at negotiation. This requirement's claim-form table is FSL's
  own; filament-specification STD-108 carries its `Value` function rows
  upstream.
- filament-specification AD-010 and AD-016 fix the single registration contract,
  the single negotiation point, the four dispositions and the FR-331 accounting
  join. FR-331 carries the per-item `candidates`.
- filament-specification FR-271 and FR-272 own
  `invalid_capability` and the `unsupported_projection` causes, including the
  three spellings the negotiation cause type carries (FR-057-AC-15).
- ADR-011 places `Capability` in layer-3 `check` (§6.1) and fixes
  `fsl-replay`'s dependency set without `fsl-route` (X-10), which together
  place the negotiation cause types in `fsl_semantics::check::capability`.
- [FR-036](FR-036-link-composed-native-packages.md) consumes the admitted pairs.
- #213 implements the canonical `Capability` value type, the admission rules
  and the removal of backend reading from `requests::report`. #185 implements
  registration, candidate sets and routing over that type. FR-057-AC-10 also
  needs function application (#217) and the abstraction relation
  (filament-specification FR-353) in FSL. ADR-020 RE-2 owns proof-eligible
  model-refinement premises independently of the refinement corpus gates.
  FR-057-AC-1 to AC-5, AC-7 and AC-10 have no #222 prerequisite; only `requires-bound` and the
  `unbounded-extent` case are #222's.
- Where this requirement abbreviates FR-290 (diagnostic payloads, report
  order, `inconsistent-candidates` coverage), FR-290 governs.
- #210 decides which family records which requirements, within
  FR-507's applicability table. #211 decides the FSL
  carrier member for the vocabulary identity and the ownership of the other FSL
  types named for capabilities.

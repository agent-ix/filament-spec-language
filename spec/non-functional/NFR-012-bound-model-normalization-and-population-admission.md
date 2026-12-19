---
id: NFR-012
title: "Bound model normalization and population admission"
type: NFR
quality_attribute: performance_efficiency
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-081
    type: constrains
  - target: ix://agent-ix/filament-spec-language/FR-084
    type: constrains
  - target: ix://agent-ix/filament-spec-language/NFR-011
    type: depends_on
---
# NFR-012: Bound model normalization and population admission

## Statement

Model normalization and population admission SHALL use independent finite
limits for the records and graph items they retain or examine. Before retaining
an item, each stage SHALL count it against its own configured bound. A count at
the bound is admitted; a count that would exceed it stops that stage before
retaining the over-limit item. The common typed stop SHALL name the setting,
configured bound and attempted count, and SHALL expose no partial effective
view, population binding, or query collection.

Normalization SHALL bound declaration records, derivation facts, effective
declarations and dispatch candidates independently. Conformance and dispatch
family walks SHALL bound supertype edges and distinct redefinition edges,
respectively. Population admission SHALL bound member records and its own
supertype-edge walks. Every normalization and admission phase SHALL also have
its own finite discrete visit bound, defaulting to 16777216 visits per phase;
no phase shares a cumulative visit allowance with another phase. Each walk
uses an explicit stack; its edge count is the
number of distinct edges followed for that walk or stage as defined by FR-082
and FR-083, never a recursion depth. Limits are caller supplied, independently
adjustable and used as given.

Each component that retains normalized declarations, derivation facts,
flattened checker slots, dispatch entries, or admitted population records
SHALL reserve storage through its own storage owner before growth. That owner
SHALL enforce a finite byte bound and report its setting, bound and needed
amount when reservation is denied. Storage limits are independent of record,
fact, candidate, edge and member counts. Normalization and admission SHALL also
observe a finite operation deadline; a deadline stop returns no completed
result and is not a refusal or semantic verdict.

The unit model binder SHALL keep lookup and selection over declaration and
field records proportional to the records it examines. It SHALL NOT require a
shared scalar budget to make that work bounded.

## Scope

One normalization of a domain package under
`ModelNormalizationLimitsV1` ([FR-081](../functional/FR-081-preserve-model-correspondence-and-declaration-identity.md)),
the conformance and dispatch-family walks over that view ([FR-082](../functional/FR-082-resolve-conformance-subsetting-and-redefinition.md),
[FR-083](../functional/FR-083-resolve-unique-most-specific-dispatch.md)),
and one population binding admission under `PopulationAdmissionLimitsV1`
([FR-084](../functional/FR-084-admit-closed-populations-and-resolve-lookup.md)).
It also covers the selected-row projection performed during unit model intake
after normalization completes ([FR-081](../functional/FR-081-preserve-model-correspondence-and-declaration-identity.md)).
This requirement imposes no fixed input-depth or package-size ceiling beyond
the explicit caller limits. A caller may set each count and deadline
independently, above or below its default; every supplied value is used as
given.

## Measurement and Evaluation

| Metric | Target | Threshold | Method |
| --- | --- | --- | --- |
| `declaration_records` | Bound retained declarations | 100000 records | Per normalization |
| `derivation_facts` | Bound derived facts | 1600000 facts | Per normalization |
| `effective_declarations` | Bound effective declarations | 1600000 declarations | Per normalization |
| `dispatch_candidates` | Bound candidate materialization | 1600000 candidates | Per dispatch link |
| Normalization phase visits | Bound discrete normalization visits | 16777216 visits | Per normalization phase |
| `ancestor_steps` | Bound traversed ancestor edges | 16777216 edges | Per conformance walk |
| `family_steps` | Bound traversed family edges | 16777216 edges | Per dispatch-family link |
| `population_members` | Bound admitted population members | 100000 members | Per admission |
| Admission phase visits | Bound discrete admission visits | 16777216 visits | Per admission phase |
| Retained normalization/admission storage | Bound retained storage | Finite byte bound owned by the retaining component | Per storage owner |
| Normalization/admission duration | Bound operation duration | Finite caller-supplied deadline | Per operation |

The declaration and member defaults allow documents with 100000 respective
entries. The fact and effective-declaration defaults are sixteen times that
record count; an effective declaration contributes at least one retained fact.
The candidate default keeps dispatch pairing bounded independently from
normalization facts. The ancestor and family edge defaults are finite and
caller-adjustable, and do not imply a maximum type depth: each walk uses the
number of edges it actually follows. Storage and deadline defaults are owned
by their respective limit definitions and SHALL be finite.

## Verification

- The limits types publish finite defaults equal to the values above; a
  completed view or admitted binding records the limits used.
- Every normalization and admission fixture completes at the defaults with
  the same semantic result as when its limits are raised to fit.
- A package exceeding `declaration_records`, `derivation_facts`,
  `effective_declarations`, or `dispatch_candidates` stops before the
  over-limit item is retained and names that bound and attempted count.
- A conformance or family walk exceeding its edge bound stops without a
  conformance verdict, dispatch table or ambiguity result. A 10000-edge
  single-inheritance chain completes at the default `ancestor_steps` with
  20001 retained facts (TC-1025).
- Population admission exceeding `population_members` returns no binding.
  Queries enumerate only the admitted member set, whose size is already
  bounded; result construction is separately bounded by value and storage
  owners.
- Every storage owner admits a request at its byte bound, stops before a
  reservation beyond the bound, and releases retained bytes when the owned
  data is dropped.
- Expiry of the operation deadline returns an incomplete stop with no
  completed view or binding. It never becomes a refusal, false conformance
  result or empty query result.
- TC-434 verifies finite defaults, independent count stops and selected-row
  projection over declaration and field records. Increasing the input records
  increases inspected records proportionally; no aggregate usage counter is
  required.

## Dependencies

- [FR-081](../functional/FR-081-preserve-model-correspondence-and-declaration-identity.md)
  defines normalization records, facts, retained declarations and its
  stage-local visits.
- [FR-082](../functional/FR-082-resolve-conformance-subsetting-and-redefinition.md)
  and [FR-083](../functional/FR-083-resolve-unique-most-specific-dispatch.md)
  define ancestor-edge and family-edge bounds.
- [FR-084](../functional/FR-084-admit-closed-populations-and-resolve-lookup.md)
  defines population-member and admission bounds.
- [NFR-011](NFR-011-bound-value-checking-work.md) defines operation-deadline
  and value-limit stop behavior. Storage bounds are owned by each component
  that retains data.

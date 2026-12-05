---
id: FR-1060
title: "Qualify admitted Runtime authority and query results"
type: FR
relationships:
  - target: "ix://agent-ix/filament-spec-language/FR-350"
    type: "depends_on"
  - target: "ix://agent-ix/filament-spec-language/FR-251"
    type: "depends_on"
---
# FR-1060: Qualify admitted Runtime authority and query results

## Description

When a Runtime fixture selects plan authority or closed-population query
qualification, the shared consumer SHALL invoke the actual owning admissions
with independent caller selections and retain the owner's complete typed result.
The mapping extends [FR-350](FR-350-run-the-conformance-corpus-against-fsl.md)
with two bounded fixture compositions; it defines no new native-run operation,
trusted-context wire format or observation algorithm.

## Inputs

Plan-authority input consists of an actual
[FR-251](FR-251-derive-a-tick-based-monitor-plan-for-an-embedded-target.md) `PlanRoot`, an
independent checked `SourceIdentity` and `MonitorSubject`, the observation
owner's `filament.observation.progress-admission-request/v1` bytes, optional
separately listed event bytes, the observation admission limits, plan-authority
validation caps, and the caller's original native join budget and locus.
The existing observation admission request owns producer, records, authority,
subject, clock, progress-document and association admission. Embedded records
and separate event bytes retain that reader's exclusive modes.

Query input consists of original lineage bytes, independently admitted head and
direct-child bundle views, explicit authority read limits, an independent
`authority::query::Selection`, and explicit query limits. The selection retains
all owner-defined component, lineage, population, scope, relationship, root,
grouping, effect, signal, duplicate-policy and query-plan axes. A rendered label
or a partially populated selection cannot stand in for that constructor.

The corpus owns every primitive constructor asset and byte provision. Before
owner admission, the consumer SHALL confine every selected path to the listed
input closure using the existing shared staging operation. An absent file,
duplicate JSON member, mixed input mode, unlisted dependency or escaping path
remains an ingress failure, rather than an observation or plan-authority
semantic refusal.

## Behavior

The authority composition SHALL read raw progress input through the existing
observation `authority::admission::admit_progress` operation. It SHALL pass the
result's original `progress::View` and admitted observation selections to
`PlanRoot::admit_authority`, together with the independently supplied checked
source and claim, unchanged validation caps, native budget and locus. It SHALL
retain the resulting `AdmittedPlanAuthority`, including its original root,
strictly admitted package, checked time source, checked tick period, model-step
order and original progress association. It SHALL preserve each original
observation-admission or plan-authority refusal as its owning typed refusal.
It SHALL NOT obtain the independent checked selection by reading it back from
the root under test, or admit a serialized label as a trusted progress view.

The query composition SHALL read lineage bytes through the existing
`authority::bundle::read_lineage` with the independently admitted head and child
views. It SHALL call `authority::query::evaluate` with that admitted lineage,
the caller's original complete selection and query limits. It SHALL retain the
returned native `Evaluation` and its canonical bytes, identity, typed outcome
and all usage counters without substituting a scalar count or lifecycle
document. Its wire contract remains
`filament.observation.closed-population-query/v1`.

The shared comparison SHALL compare the entire independently authored expected
owner result. Source, checked occurrence, observation association, component and
selection identities, participation order, conditional fields, nulls and usage
remain material. A mismatch below an unchanged outer status is a failed
comparison. A protocol-membership witness or ordinary native-monitor batch is
not either of these owner operations.

## Outputs

Authority success is the original `AdmittedPlanAuthority`; authority failure
retains either the observation owner's `AdmissionError` or the original
`PlanAuthorityRefusal`. Query success is the original `query::Evaluation`;
query failure retains the observation owner's `authority::Error`. These native
types are the integration boundary, not new universal diagnostic objects.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1060-AC-1 | The genuine 2 ms tick fixture is emitted and strictly admitted with the original source, complete model, target and independent checked claim. Raw progress input reaches the observation admission reader and its original view reaches plan-authority admission. The result retains the checked 2/1 tick, original package, plan, model-step order, association and caller budget/locus. | Test |
| FR-1060-AC-2 | Independently changing the checked claim node, role or ordinal, checked source, observation source, clock or association yields the owning typed refusal. Missing original progress does not acquire authority from a label, a copied association or a protocol recording. | Test |
| FR-1060-AC-3 | The genuine query fixture strictly reads its complete component/bundle/lineage closure and evaluates the independent full selection. Adjacent half-open windows return counts 2 and 1; event 30 participates only in the second window. The explicit snapshot returns count 2 in declared participation order, independent of its nominal time range. Full native bytes, identity, outcome and every usage counter are retained. | Test |
| FR-1060-AC-4 | Unlisted snapshot membership and independently altered component, lineage, relationship or selection identities reach the actual owner's refusal or incomplete outcome. Changed expected participation, identity or usage fails complete comparison while unchanged counts alone cannot pass. | Test |
| FR-1060-AC-5 | Malformed or duplicate nested input, mixed record/event modes, removed provisions, unlisted paths and path escape are rejected at their actual ingress boundaries. None counts as an owner semantic negative, and no input obtains an admitted context merely from JSON labels. | Test |

## Dependencies

- [FR-350](FR-350-run-the-conformance-corpus-against-fsl.md): shared corpus
  execution, listed inputs, independent expected values and full comparison.
- [FR-251](FR-251-derive-a-tick-based-monitor-plan-for-an-embedded-target.md): actual plan-root
  and same-emission authority admission.
- [FSpec RUN006/RUN007 guide](ix://agent-ix/filament-specification/IT-078):
  independently constructed fixture contexts and owner boundaries.

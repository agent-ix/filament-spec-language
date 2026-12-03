---
id: FR-1063
title: "Admit raw closed-population query fixtures"
type: FR
relationships:
  - target: "ix://agent-ix/filament-spec-language/FR-1060"
    type: "depends_on"
---
# FR-1063: Admit raw closed-population query fixtures

## Description

When an FR-1060 query fixture selects the finite count profile, the consumer SHALL construct the actual observation context from raw authored facts, strictly
read the complete original artifact closure and evaluate an independent native
query selection. No JSON label or context object is an admitted capability.

## Inputs

The closed context recipe names a listed complete static producer JSON file.
It supplies package format/identity/revision/digest; complete observation binding;
root kind and subject bytes; effect-kind bytes; relationship declaration;
value-type identity; explicit timestamped external present-value record facts;
relationship identities and effect identities; explicit complete/incomplete
relationship extents; explicit window or snapshot identity and time range;
member identities, record indices and anchors; observation-source, completeness
and progress dependency identities; clock identity/revision; membership and
closure premises; all four observation resource ceilings; and independent
owner authority, subject selection and revision. A predecessor is explicit null
for this initial-head profile. Records share the expressly supplied binding,
clock and root subject; no arbitrary-record or correction support is inferred.

The raw context object has these exact required members. Every tuple slot is
required, including nullable slots, and every digest is its original 32 bytes.

| Member | Constructor coordinates |
| --- | --- |
| `producer` | Listed complete static-producer file path. |
| `package` | Format, identity, revision, digest. |
| `binding` | Identity, source, schema, signal, trigger, unit, subject-kind bytes, required flag. |
| `root` | Subject-kind bytes, subject-identity bytes. |
| `effect_kind` | Exact effect-subject-kind bytes. |
| `relationship_declaration` | Original producer relationship declaration identity. |
| `value_type` | Exact present-value type identity. |
| `record_profile` | Literal `timestamped-external-present`. |
| `assignment` | Literal `owner-record-and-membership`. |
| `records` | Ordered tuples of relationship-identity bytes, effect-identity bytes, canonical value text, anchor timestamp, event timestamp, nullable ingestion timestamp, uncertainty. Timestamp coordinates are canonical signed decimal strings. |
| `relationship_extents` | Ordered declaration identity and native complete/incomplete state tuples. |
| `required_relationships` | Explicit empty list in this bounded profile. |
| `scope` | Native window/snapshot kind, original scope identity, start timestamp, end timestamp. |
| `members` | Original member identity, record index, original anchor timestamp. |
| `observation_sources` | Original ordered source identity list. |
| `completeness_dependencies` | Original completeness dependency identities. |
| `progress_dependencies` | Original progress dependency identities. |
| `clock` | Original clock identity and revision. |
| `membership_complete` | Original Boolean premise, not inferred from record count. |
| `closure` | Nullable original closure identity and digest. |
| `resource_limits` | Maximum records, members, relationships and required relationships. |
| `authority` | Independent definition identity, revision and digest. |
| `subject_selection` | Independent scope identity and population identity. |
| `revision` | Original owner-context revision. |
| `predecessor` | Explicit null in this initial-head profile. |

Record identity derivation and population/membership identity assignment are
explicit recipe operations using their actual public observation owner
functions. These operations do not supply the independent authority, subject,
component, bundle, lineage or query selections. Unknown fields, missing required
values, noncanonical decimal timestamps and invalid record indices fail at
constructor ingress before observation admission.

The component recipe supplies every native capture, progress, closure,
completeness, activation, position, clock, partial, availability and observation
constructor argument. Temporal boundaries, cutoffs, intervals, position order,
complete membership and dependency facts are explicit. Original canonical
component, bundle and lineage bytes are listed assets. The bundle profile is
initial head with no predecessor and no direct children; unsupported revision
modes fail at ingress rather than acquiring invented history.

The independent query input is the exact 21-element native constructor array:
lineage identity; bundle identity; revision; population, position, progress,
closure and completeness component identities; nullable capture and activation
component identities; population, scope, membership-rule and relationship
identities; root endpoint; root kind bytes; grouping bytes; effect kind bytes;
signal identity; duplicate policy; and the query-plan tuple. This profile's
plan tuple is `count`, original plan identity, `all`. Endpoint and duplicate
policy map only to their existing native variants. Each nullable slot is
required. No constructor axis is reflected from the head being evaluated.

Every observation-authority ceiling and query ceiling is explicitly supplied.
The consumer SHALL stage all selected paths with the existing shared listed
input operation before opening assets. Duplicate members, unlisted provisions,
escaping paths and mixed native/call/fixture modes remain ingress failures.

## Behavior

The consumer SHALL admit the original producer bytes and construct actual
qualified subjects, relationships and complete relationship extents through
that same producer capability. It SHALL retain the exact native producer or
reference refusal. It SHALL construct the original native AdmissionRequest and
call the real observation admission operation. Only its Available result
provides a context; Incomplete and Refused retain their original native payloads
and do not establish query execution.

The consumer SHALL derive component Documents through the actual owner
operations and strictly read every supplied original component byte provision
against independent selections and the genuine context. It SHALL retain those
Documents to construct genuine bundle components, strictly read the original
bundle, strictly read the original lineage and call the native query evaluator
with the complete independent selection. Owner errors retain their native
code, detail and every usage counter; they do not acquire a fabricated native
result or lifecycle envelope.

## Outputs

Successful evaluation retains the original native Evaluation, its complete
canonical bytes, identity, typed outcome and all usage counters. Existing
complete-value comparison compares those native bytes without replacing them
with a count or outer status. A component reference comparison is explicitly
scoped evidence; it does not authorize capturing product output as a corpus
golden or replacing an independently authored corpus expected artifact.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1063-AC-1 | Original raw producer, record, relationship-extent, membership and component facts reach actual owning admissions. Unlisted, escaping, malformed, mixed or incomplete constructor provisions cannot become trusted context. | Test |
| FR-1063-AC-2 | Every one of the 21 independent query axes is preserved. Original adjacent half-open windows and explicit snapshot use the actual owner query, preserving complete bytes, identity, outcome, participation order and all usage. | Test |
| FR-1063-AC-3 | Changing a component, lineage, membership, relationship or query selection reaches the corresponding original owner refusal or incomplete result. Changed complete expected participation, identity or usage fails comparison without changing the outer count. | Test |

## Dependencies

- [FR-1060](FR-1060-qualify-admitted-runtime-authority-and-query-results.md):
  actual owner compositions and complete native result preservation.

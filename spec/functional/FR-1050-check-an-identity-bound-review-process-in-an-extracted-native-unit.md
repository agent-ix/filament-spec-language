---
id: FR-1050
title: "Check an identity-bound review process in an extracted native unit"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-031
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-501
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-662
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-267
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-218
    type: references
---
# FR-1050: Check an identity-bound review process in an extracted native unit

## Description

FSL SHALL run a selected temporal clause from an `ix:native` fence embedded in
a Markdown process document and retain the original document identity, the
extracted body identity, the authored clause binding, and the temporal result
in the command result (FR-031, FR-662, FR-267). The selected Quire clause SHALL
bind the embedded body containing both the checked FSL protocol `Review` and
the temporal clause `ReviewAccepted`; the extraction body identity therefore
names the same unit that declares both. The temporal clause is a synthetic
example of a review process. Its event records carry explicit process, case,
repository, repository-revision, attempt, source authority, source event,
source-reported actor, event kind, source timestamp, and optional source-order
identities. The repository revision identity and attempt identity are distinct
from the active and reviewed source-content digests: equal bytes do not make
two revisions or attempts the same process. Source event identities are
synthetic. Each normalized observation carries the ID from its own source;
this example does not attach IDs from other sources to that observation. The
example defines no production review policy or identity namespace.

The shared observation envelope consumed by this example has four independent
parts: process correlation (`case_identity`, `repository_identity`,
`repository_revision_identity`, `attempt_identity`); source identity
(`source_authority_identity`, `event_identity`, and
`source_reported_actor_identity`); event identity (`event_kind`,
`source_timestamp`, and optional `order_authority_identity`,
`ordering_domain_identity`, and `source_position`); and the source's claim.
Each normalized observation has exactly one source authority and one source
event identity. A source-specific provider event ID maps to that observation's
`event_identity`; provider IDs from other sources are not attached to it.
Source-content digests bind bytes and do not replace process correlation. A
source-reported actor is attribution only; it is not a resolved Quire Principal
or proof of authority. The adapter preserves the source event kind and its
claim without promoting it to another source's claim. In the timestamped FSL
trace, `source_timestamp` maps to the observation stamp. The source order
authority and position map to FR-501's order key only when the source's domain
declares those positions comparable; the adapter preserves absence or an
incompatible domain rather than synthesizing a key.

| Source authority | Observation kinds and claims | Does not establish |
| --- | --- | --- |
| GitHub | One review or check event identifier maps to `event_identity`; the source-reported account maps to `source_reported_actor_identity`; a reviewed commit maps to `repository_revision_identity`; source time maps to `source_timestamp`; review state or check state stays in its own claim kind. | Linear ticket state or assignment, relay delivery or acknowledgement, or a CI gate outcome. |
| Linear | One ticket or assignment event identifier maps to `event_identity`; the reported account maps to `source_reported_actor_identity`; ticket or assignment state stays in its own claim kind. | GitHub review acceptance, relay delivery or acknowledgement, or a CI gate outcome. |
| Relay | One delivery, receipt, or acknowledgement identifier maps to `event_identity`; the reported relay actor maps to `source_reported_actor_identity`; delivery, receipt, and acknowledgement stay distinct claim kinds. | Reviewer acceptance, a final review disposition, or a CI gate outcome. |
| CI | One gate event identifier maps to `event_identity`; source time maps to `source_timestamp`; the named gate and its reported outcome stay in the gate claim. | Reviewer identity or acceptance, ticket assignment, or relay acknowledgement. |

Only the temporal clause consumes normalized observations and the timestamped
trace. The checked `Review` protocol is analyzed separately from the exact
extracted body bytes under the same body identity and model binding; protocol
analysis does not receive the temporal trace or source observations. FSL keeps
the protocol and temporal results separate for the caller to combine. A delivery
or receipt is not an acknowledgement, a check observation is not a gate
outcome, an interim review is not a final disposition, and none of those facts
alone is protocol acceptance. FSL makes no live-source or source-authentication
claim. Review acceptance is a source claim about a review event; protocol
acceptance is the checked result. Final disposition remains distinct from
interim review and source events.

When a caller supplies Quire review authority, it supplies the already-resolved
Principal identity, the referenced external RoleSpec identity, the
RoleAssignment declaration identity and its assigned-principal,
assigned-role and applies-to-scope references, together with the classification
returned by PLAT-1864. Each protocol-role binding also supplies its expected
RoleSpec identity and selected scope independently of the RoleAssignment. FSL
requires the assignment's resolved RoleSpec reference to equal the expected
RoleSpec and its applies-to-scope references to include the selected scope. FSL
consumes these as typed references and a typed classification result. It does
not resolve Quire declarations, classify an assignment, or derive authority
from a relay or runtime session. The Quire references are carried into the
checked protocol binding as provenance; they do not change FSL's protocol
semantics or assert live authority.

For this example, receipt and acknowledgement are separate event facts. A
receipt alone does not satisfy the acknowledgement predicate. An acknowledgement
qualifies only when it is accepted, its reviewer differs from its author, its
reviewed source-content digest equals the active source-content digest,
and a reassigned review has an accepted assignment. The active value is the
SHA-256 digest of the extracted body bytes; the reviewed value binds the review
claim to those exact bytes. These digests do not record revision history. A qualifying acknowledgement must occur within the
fixture's finite time window. These example rules define the test oracle; they
do not establish any external acceptance or live workflow state.

## Inputs

- A Markdown document with one owned `ix:native` fence declaring the checked
  review protocol, example record and temporal clause.
- A `native-run/1` request selecting that clause through `program.extraction`
  and `program.clauses`, and a timestamped trace containing the event records
  and progress assertions described by an acceptance criterion.

## Outputs

- The FR-267 `native-run-result/2` document, including the unchanged extraction
  record and one temporal item with the result defined by the matching
  criterion.

## Behavior

- FSL SHALL preserve the original source identity, extracted body identity,
  clause binding and each explicit identity value through extraction and
  temporal evaluation.
- FSL SHALL preserve repository revision, attempt, and source-content digest
  as distinct identity values; a matching content digest SHALL NOT substitute
  for a matching repository revision or attempt.
- FSL SHALL consume source authority, source event identity, source-reported
  actor, event kind, source timestamp, optional order authority, ordering
  domain, source-reported position, and source claim as separate observation
  fields. It SHALL apply only the claim limits in the source table above;
  identity values and actor attribution alone confer no authority. For a
  settlement whose result depends on order, FSL SHALL use only order keys
  allowed by FR-501: distinct positions in the same ordering authority and
  domain may order tied timestamps; missing positions or keys from different
  domains do not establish an order. FSL SHALL preserve FR-501's refusal or
  indeterminate result and SHALL NOT synthesize an order.
- FSL SHALL evaluate the example predicate as written: receipt is not
  acknowledgement; self-review, an acknowledgement whose reviewed
  source-content digest differs from the active source-content digest, and
  reassignment without accepted assignment do not qualify.
- FSL SHALL distinguish a qualifying event within the closed window, an event
  after the window, and an unresolved trace whose progress or completeness
  does not settle the window, according to FR-501.
- Repeating a request with identical source and trace bytes SHALL produce an
  equal command result.

## Acceptance Criteria

The example uses only synthetic identity values. Let its owned clause be
`review_acceptance`, its original identity be `ix://synthetic/review-process`, its
body identity be `ix://synthetic/review-process#review_acceptance`, its clause
binding name the same clause, and its temporal window be ticks 0 through 5.
Each event carries process, case, repository, repository revision, attempt,
source authority, source event, source-reported actor, event kind, source time,
active and reviewed source-content digest, author, reviewer, assignment, and
source event identity values. A qualifying event has `acknowledged` and
`accepted` set true, matches the selected repository revision and attempt, has
equal active and reviewed source-content digests, and an accepted assignment
when it is reassigned.

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1050-AC-1 | A complete closed trace has a relay receipt at tick 0 and one qualifying GitHub review observation at tick 3. The command evaluates `ReviewAccepted`; it exits 0 with category `success` and a true temporal result. The checked `Review` protocol is analyzed separately from the exact extracted body bytes under the same body identity and model binding; that protocol result is `proved` with an accepted certificate. The extraction record names the specified original identity, body identity and clause binding; the verified body bytes retain the protocol declaration and the process, repository, repository-revision, case, source authority, source-reported actor, event kind, active/reviewed source-content digest, attempt, source event, and assignment identities. The two FSL results remain separate; combining them is caller responsibility. Repeating the identical request produces an equal temporal result document. | Test |
| FR-1050-AC-2 | The complete closed trace contains a receipt event at tick 2 with `acknowledged` false and no qualifying acknowledgement by tick 5. The temporal item is a violation; receipt does not satisfy the acknowledgement predicate. | Test |
| FR-1050-AC-3 | The complete closed trace contains a qualifying acknowledgement only at tick 6. The temporal item is a violation for the 0-through-5 window. | Test |
| FR-1050-AC-4 | With a receipt at tick 3, no qualifying acknowledgement, an open scope, watermark 3 and completeness through 3, the temporal result is `Pending` with deadline 5. With a receipt at tick 3, no qualifying acknowledgement, a closed scope, watermark 5 and `Incomplete` completeness, the temporal result is `Indeterminate` with reason `IncompleteInput`. Neither result has a completed truth. | Test |
| FR-1050-AC-5 | Each complete closed trace below settles violation: (a) the reviewer equals the author; (b) the reviewed source-content digest differs from the active source-content digest; (c) the event is reassigned but its assignment is not accepted; or (d) the event is acknowledged but not accepted. A complete closed trace with `reassigned` true and `assignment_accepted` true qualifies and settles success. | Test |
| FR-1050-AC-6 | Source identity is evaluated, not merely copied: changing the source-authority identity, source event identity, or source-reported actor from its bound synthetic value while leaving all other event data unchanged makes the complete closed temporal result a violation. | Test |
| FR-1050-AC-7 | Given synthetic typed Principal, expected RoleSpec and selected-scope identities supplied independently for one protocol role, plus a scoped RoleAssignment whose references identify those same Principal, RoleSpec and scope and PLAT-1864 classification `effective`, FSL accepts the role binding and preserves the expected RoleSpec and selected scope along with the RoleAssignment declaration, Principal, RoleSpec, scope and assignment identities and classification in its checked protocol binding. | Test |
| FR-1050-AC-8 | Given an otherwise matching typed assignment, FSL preserves each PLAT-1864 classification (`not_yet_effective`, `effective`, `expired`, or `out_of_scope`) as supplied. It does not recompute time-interval or scope rules; only `effective` is eligible to supply the checked role binding. | Test |
| FR-1050-AC-9 | A typed role binding with a missing or ambiguous Principal, expected RoleSpec, selected scope or assignment reference, or an assignment whose assigned Principal, resolved RoleSpec or applies-to-scope identities do not match the independently supplied expected Principal, RoleSpec and selected scope, is rejected before protocol analysis and cannot bind another role or count as effective. An internally consistent effective assignment for a different RoleSpec or scope is rejected. A relay identity or runtime session identity alone is not a Principal or RoleAssignment reference and is rejected. | Test |
| FR-1050-AC-10 | Typed Quire inputs and results in this example are synthetic. The command result makes no claim that any person currently has authority or that a live review is accepted. | Test |
| FR-1050-AC-11 | A complete closed trace qualifies only when its repository-revision and attempt identities match the selected process, independently of equal active/reviewed content digests. Changing either identity alone while keeping content bytes and all other event values unchanged prevents that event from qualifying. The extraction body identity, repository revision, attempt, and content digest remain separately observable. | Test |
| FR-1050-AC-12 | An event's optional ordering identity consists of order authority, ordering domain, and source-reported position. Distinct positions in the same order authority and domain may resolve tied timestamps when the settlement depends on order. Positions from different domains, or a missing order key where order is required, do not establish a total order; FSL preserves FR-501's refusal or indeterminate result without inventing positions or time. TC-1295 exercises the evaluator behavior under FR-501-AC-7, FR-501-AC-20, and FR-501-AC-21; Driver integration verifies that adapter authority, domain, and position map to that order key. | Test (TC-1295; Driver integration in PLAT-1894) |
| FR-1050-AC-13 | Each normalized source observation carries exactly one source authority and one source event identity. A relay receipt and a GitHub review in the example are separate observations with separate authority/event identities; neither carries a provider event ID from another source. | Test |

## Dependencies

- [FR-031](FR-031-run-extracted-native-source.md) and
  [FR-662](FR-662-check-every-native-fence-of-a-markdown-specification.md):
  embedded-source extraction and identity.
- [FR-501](FR-501-evaluate-a-temporal-clause-under-the-timestamped-event-finite-window-profile.md):
  temporal settlement under timestamped progress and completeness.
- [FR-267](FR-267-write-run-results-as-native-run-result-2.md): the
  `native-run-result/2` output contract.
- [FR-218](FR-218-check-every-protocol-control-construct-at-s3.md): checked
  protocol constructs exercised alongside the temporal example.

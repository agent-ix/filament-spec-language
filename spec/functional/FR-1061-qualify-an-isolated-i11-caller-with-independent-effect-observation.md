---
id: FR-1061
title: "Qualify an isolated I11 caller with independent effect observation"
type: FR
relationships:
  - target: "ix://agent-ix/filament-spec-language/FR-350"
    type: "depends_on"
  - target: "ix://agent-ix/filament-spec-language/FR-1046"
    type: "depends_on"
---
# FR-1061: Qualify an isolated I11 caller with independent effect observation

## Description

When the shared Runtime consumer selects the named `refund-fixture/1` I11
fixture, it SHALL call the approved isolated caller owned by
`filament-integration` and compare the caller's original native observables.
This is the fixture composition of
[FSpec IT-078](ix://agent-ix/filament-specification/IT-078), within the existing
FR-329 JsonObject fields. It defines no universal adapter, grant, diagnostic or
native-run wire format. FSL evaluates no external effect.

## Inputs

The closed fixture uses the complete existing RUN020 guide inputs: the selected
`refund-fixture/1` manifest, original D1 decision, authority grant, Q1 request,
simulated transport receipt T1, the exact JCS three-string idempotency key and
explicit monotonic decision/dispatch/retry/expiry instants 0/1/2/1000. The
selected manifest fixes adapter `fixture/refund-adapter/1`, operation `refund`,
actor `fixture/operator`, action `refund:RF1`, subject `order:O1`, amount exactly
integer 1200 cents, scope `order:O1/refunds` and rights exactly `["refund"]`.
The decision retains supplied immutable result `result:R1`; supplying that
identity makes no upstream execution or proof claim.

The independent observation input retains its complete admitted producer,
records, package, source, binding, schema, subject, clock, window, progress,
closure and completeness context and the independent owner selections. Its
source is payments, its amount is USD 12.00, and event/ingestion instants are
10/11. The selected observation dependency's actual admission and
`authority::observation::derive`/`read` operations own these inputs. An older
guide helper spelling or producer asset cannot substitute for the selected
owner graph. The existing Order-shipment relationship asserts no compensated
payment relationship.

Every selected input asset SHALL enter through the existing listed-input
closure. A supplied receipt or expected history is an input, never evidence
that authorization, persistence, transport or observation admission occurred.

## Behavior

The shared consumer SHALL delegate authorization, reconciliation, persistence,
transport and restart to the approved isolated caller. Its port SHALL use the
caller's actual shared request/result/refusal types once published, preserving
caller limits and cancellation. FSL SHALL NOT implement a replacement grant
predicate, request journal, transport, caller or execution engine.

The explicit native-caller entry SHALL require a registered real caller. Its
named manifest selects only routing, including the native owner's permitted
terminal newline spelling. Exactly one original Input descriptor and no Call
enter that route; the consumer does not require a receipt discriminator or
decode the descriptor. Native preparation alone reads the original descriptor
bytes without filesystem I/O or effects and enumerates every referenced input
before the existing listed-input staging operation admits invocation. The caller receives the admitted input
root and a separate fresh per-vector owned output root for durable history.
Only the native owner implements persistence, reopening and transport in that
output root; the consumer defines no replacement journal or permission policy.

The native invocation boundary SHALL distinguish an original semantic
success/refusal result from an operational fault, including cancellation and
resource failure. An operational fault, failed native observation projection,
failed serialization or panic remains a tool failure and SHALL NOT satisfy a
policy-refusal expectation. This complete-value lane requires Expected::Value;
it SHALL NOT compare a partial refusal projection. The consumer retains the
original typed native result or operational fault and both owned roots through
the existing whole-value comparison and construction of the full vector report.
The native owner's concrete observation serialization, store and limits remain
owner contracts; the generic port supplies no substitute output schema.

When the named fixture has no approved isolated caller bound, the shared
consumer SHALL refuse before corpus, lifecycle-matrix or parity execution with
the existing qualification preflight refusal and exit 2. It SHALL emit no
verdict or coverage report for that refused run.

The selected caller SHALL enforce the guide's exact equality, clock and key
policy: canonical request equality is JCS byte equality; the stable key is JCS
text of `["fixture/refund-adapter/1","decision:D1","refund:RF1"]`; grant actor,
action and subject equal D1, scope and rights equal the selected manifest, and
dispatch precedes expiry. These are this named fixture's policies, not a new
general authorization standard.

The consumer SHALL compare original decision, grant, key, request, receipt and
native refusal fields, actual persisted history in order, actual transport
invocations, identities, lineage, limits after the owner's clamps and usage. When a crash control resumes, the isolated caller SHALL reopen actual owned
persistent history in a new caller instance. A
precomputed JSON history, an in-memory reconstruction or a supplied T1 alone
does not establish persistence or reconciliation.

The observation composition SHALL admit the independently supplied business
observation with the real owner context and independent selections. It SHALL
retain the owner artifact's canonical bytes, identity, usage and native result
or refusal separately from the caller's transport receipt. T1 cannot confer
business-effect authority; observation failure does not erase an honestly
attributed transport receipt.

The comparison SHALL retain the entire independently expected nested result.
An unchanged outer status does not hide a changed identity, grant, persisted
request, receipt, journal order, authority, observation or usage member. Missing
caller implementation, provider absence, malformed fixture intake and generic
front-end refusal SHALL NOT satisfy the semantic authorization, key-conflict
or reconciliation controls.

## Outputs

The original isolated caller's authorized-request, refusal or attributed-outcome
result and actual persistent-history/transport observations remain native typed
observables. The independent QObs result remains the observation owner's typed
result, artifact bytes and identity. No generic product code/cause/locus or
fabricated `filament-outcome/1` document is assigned to these I11 outcomes.
[FR-1046](FR-1046-bind-effect-decision-receipts-to-protocol-recommendations.md)
receipt binding remains its distinct delivered operation and performs no
authorization or dispatch for this fixture.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1061-AC-1 | From empty real persistent history, D1/grant at dispatch 1 yields exactly Q1 durably before transport and one attributed T1 from one actual isolated transport invocation. Native identities, limits, usage and ordered history are retained; no business-effect truth is inferred. | Test |
| FR-1061-AC-2 | Identical key/request/T1 at retry 2 reuses Q1/T1, retains request count 1 and records retry lineage. Interruption after durable Q1 and before transport, followed by a new caller opening the same history, resumes Q1 and never creates Q2 or a second effect identity. | Test |
| FR-1061-AC-3 | Changing amount 1200 to 1201 while retaining the successful key yields the caller's actual key/input refusal before another dispatch, leaving Q1/T1 and request count 1. A fresh history with grant subject order:O2 and unchanged D1 yields the actual authority refusal before persistence/dispatch, request count 0. | Test |
| FR-1061-AC-4 | The separately admitted payments/refund observation retains USD 12.00, event/ingestion 10/11, subject order:O1 and the actual admitted authority/window/progress/closure/completeness. Wrong source, subject, cutoff or closure yields the owner result or refusal; a receipt alone cannot pass this observation check. | Test |
| FR-1061-AC-5 | Independently altered expected nested request, receipt, grant, history order, observation identity or usage fails complete comparison without changing the outer success status. Original null/absent distinctions, typed refusals and identities remain material. | Test |
| FR-1061-AC-6 | Malformed/duplicate input, mixed identities or adapters, missing or unlisted provisions and path escape fail their actual ingress boundary. With no approved isolated caller bound, the selected named fixture refuses before corpus/matrix/parity work with exit 2 and no verdict/coverage report. An unavailable caller cannot produce a semantic refusal PASS, and FSL receipt binding is never reported as authorization or dispatch. | Test |

## Dependencies

- [FR-350](FR-350-run-the-conformance-corpus-against-fsl.md): shared Runtime
  input closure and independently expected complete-value comparison.
- [FR-1046](FR-1046-bind-effect-decision-receipts-to-protocol-recommendations.md):
  existing pure recommendation/receipt binding, kept distinct.
- [FSpec IT-078](ix://agent-ix/filament-specification/IT-078) and
  [Interface 011](ix://agent-ix/filament-specification/interface_011): the real
  integration/caller boundary.

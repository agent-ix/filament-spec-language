---
id: FR-741
title: "Request and report probability items through analyze"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-022
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-620
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-621
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-189
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-193
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-195
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-201
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-202
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-203
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-204
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-1041
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-1042
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-1043
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-254
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-740
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-412
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-413
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-641
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-331
    type: depends_on
---
# FR-741: Request and report probability items through analyze

## Description

A `native-analyze/1` item (FR-620) that names a `probabilistic` claim SHALL run
on EN-4, statistical model checking (FR-189 to FR-193, FR-254), or on EN-5,
exact probabilistic checking (FR-195 to FR-204), as its evidence kind selects,
over the checked package S4 emits with the model's random parameters,
workloads, rewards and delays (FR-740). It SHALL report its semantic verdict
and only the evidence members selected by the request in FR-621. Every item class FSpec FR-641 requires
is reachable this way; the library request types are not the public
contract, this requirement is.

## Inputs

### Request item

- `claim`: the declared name of a `probabilistic` claim; `kind`:
  `probabilistic-satisfaction`, the only kind of that family and so the
  default.
- `probabilistic.evidence`: `statistical` or `exact`, in FSpec FR-331's
  spelling. Absent means the evidence kind S3 recorded on the claim's
  requirement record (FR-195): `exact` for an exact-only claim, `statistical`
  otherwise.
- For `statistical`: `probabilistic.method`, FSpec FR-331's
  `{"type": T}` with `T` one of `okamoto`, `sprt` and `clopper-pearson`, or
  `{"type": "regenerative", "min_cycles": n}`; absent, FSL writes
  `okamoto` for a bounded form and `regenerative` with `min_cycles` 100 for a
  long-run fraction (FR-189, FR-190); `probabilistic.seed`, a decimal string,
  absent meaning `"0"`; `max_witnesses`, absent meaning 8; `workers` (default 1); over a timed subject the grid exponent
  `q` and `max_sample_steps` (FR-254); and `probabilistic.limits`, the
  `StatisticalLimits` members (FR-191).
- For `exact`: `probabilistic.limits`, the `ExactProbLimits` members
  (FR-203).
- FSL writes every member FSpec FR-331 requires of the item that the caller
  leaves out, with the defaults above, so the item it hands to negotiation is
  a complete FR-331 item.
- Each absent limit takes its published default (FSpec FR-461). The method
  is a request setting: it enters neither the claim's normal form nor its
  obligation identity (FR-186).
- For the model subject, the adapter SHALL retain finite local `expansion.max_candidates` and its published default, plus actual search, storage and cancellation controls. No evaluator-call ceiling is part of this request contract.

### EN-5 exact_probability_route/v1 and exact_probability_evidence/v1

The native-analyze/1 per-item string `options.exact_probability_route`
selects execution. The independent string `options.exact_probability_evidence`
opts in to producing a certificate. The string `options.exact_probability_check`
supplies a canonical expanded or compact JSON certificate for an independent
check. Each
explicit selector requires
`backend: "en-5"` and `probabilistic.evidence: "exact"`. The latter
continues to select the evidence class. With neither selector present,
legacy admission is unchanged. Source and checked-package items SHALL
share the following rules.

FR-620's request closure applies first. FSpec FR-331 requires string
values in the `options` map. A non-string selector value, including null,
SHALL refuse the whole request at the request stage with `invalid-request`,
exit 20, naming the member. No item runs.

For an item still unsettled after FR-967's kind, backend and option-name
checks, validate each present string selector in route, evidence and check
order.
A missing prerequisite, unknown spelling or unknown version SHALL
settle only that item `invalid-request` with `invalid_runtime_input/invalid-value`
and `detail.member` naming the first offending full option path. Only the
literal strings in the table are valid. Omission denotes an absent member.

| Execution selector | Evidence omitted | `expanded` | `stationary-survival/v1` |
| --- | --- | --- | --- |
| Omitted | Product, computed | Product, expanded | Unsupported |
| `product/v1` | Product, computed | Product, expanded | Unsupported |
| `stationary-survival/v1` | Stationary, computed | Stationary, expanded | Stationary, compact |

An incompatible pair SHALL settle `unsupported` at the selected form before
construction. Only the last cell writes FSpec FR-412's
`filament.probability-objective/stationary-survival/v1` objective profile.
On the stationary route the evidence and check selectors each default to
omission. Evidence writing does not check, and a check of supplied evidence
does not write the certificate. The check selector requires stationary
execution. The checker re-admits the stationary source independently and
verifies the supplied recurrence and complete initial product key under the
certificate bounds; expanded evidence uses the expanded-product checker.
Omission produces a computed result without independent
checking or evidence. Neither selector authorizes changing the other. If the
required route cannot supply the selected form, settle `unsupported` without
an alternative proof, numeric entry or product retry. Earlier stops and
undefined evaluations retain their dispositions. The selectors leave the
aggregate `required` flag and claim identity unchanged.

The `stationary-survival/v1` execution route requires a single initial
binding, a fixed workload and a bounded event-position false-extension
`always[0,n]` state predicate. At n=0 the producer SHALL read only the
initial predicate. At n=1 it SHALL check the equally weighted action
distributions for identical draws and masses leading to the identical
healthy state or the same failed endpoint. At n≥2 it SHALL additionally
establish closure of the failed state. For the admitted two-action source,
the producer retains the first undefined evaluation. Resource-limit,
cancellation and deadline stops retain their typed dispositions. An
unsupported shape settles `unsupported` at the selected form. The default
computed result carries no certificate or independent check. Opted-in evidence
writing and checking follow FR-201; only accepted evidence is certified.

## Outputs

### Result members

- `record`: for statistical evidence, FR-192's settlement of the
  `StatisticalOutcome`: `measured` with its verdict, or `incomplete`,
  `unsupported` or `invalid-request` with its cause; for exact evidence,
  `computed` for a direct exact verdict, or FR-203's settlement of an
  explicit evidence request: `proved` with `ExactValue` or `ValueBounds` and
  certification `certified`, `refuted`, `incomplete`, `inconclusive` or
  `unsupported`.
- `computed` in a `computed` record carries the exact probability `value`,
  its `verdict` (`proved` or `refuted`) and the ordered `findings`.
  The category is `success` when the bound holds and `violation` otherwise. The truth
  is settled by `closed-scope`. No proof basis,
  certification, certificate or independently reproduced witness accompanies
  a computed result.
- `verdict`, for a `measured` record (FSpec FR-331's `measured | verdict`): the
  FR-410 `StatisticalVerdict`, holding the method, the seed, the sampler
  identity, and per test its index, initial state, binding, instance,
  trace-index range, counted samples, drawn samples, estimate and interval
  (no interval for `sprt`), as FR-189 and FR-191 define them, and its
  `witnesses`: up to `max_witnesses` sampled witnesses (FR-193), each with its
  trace index and the outcome it records, replayable from the item and the
  emitted package with no engine present.
- `certificate`, when exact evidence writing is requested for a `proved`
  record: FR-621's `{identity, checker, accepted}`, plus `kind` (`exact`, `lower`, `upper`, `long-run` or
  `conditional`) and
  `document`, the certificate in FSpec FR-331's `ProbabilityCertificate`
  spelling (FR-201's closed profile where one applies), so that
  `fsl-probability-check` accepts the same document in a later process from
  it, the emitted package's byte provision and the subject binding. For a
  `ValueBounds` proof, `kind` and `document` are the claim side's (`lower`
  for `AtLeast`, `upper` for `AtMost`), and `counterpart` is the other
  side's `{kind, document, accepted}`, both in FR-1042's `value-bounds/v1`
  profile; a `lower` proof found on a partial product has no `counterpart`
  and its record says `exploration: Partial`. A quantile under a workload has kind `conditional`, mode
  `ratio`, with FR-1043 parts.
- `counterexample`, for an exact `refuted` record: FR-202's probabilistic
  witness in FSpec FR-413's spelling, with the item's `replay` member
  (FR-621) present beside it only after FR-202 replay reproduced it; under
  every scheduler it carries the witness scheduler. An undefined evaluation
  refutes with FR-202's `Undefined` evidence in FSpec FR-413's
  `undefined-path` spelling, and the record's cause
  equals its `undefined`. An undefined read of an in-profile on-each claim's
  guard or target settles `refuted` with this same undefined-path evidence;
  its `counterexample.instance` names the failing instance (FR-875). A refuted `on each`
  claim's counterexample names the failing instance in its binding's
  `instance` member: the first failing instance in key order (FR-875).
- `entries`, for exact evidence: FR-203's `ExactEntry` per initial state and
  binding, with the extremum under every scheduler.

### Binding

Every binding a result member names, in `verdict`'s tests, in
`counterexample` and in `entries`, has two members: the `over` binding
and `instance`, the FR-181 reference of the `on each` object the
instance is read for, the key FR-196 places in the product key. `instance`
is null for an `on origin` claim. FSpec FR-331 spells them as the
`binding` and `instance` members of its statistical test row and of FSpec
FR-413's counterexample. Two instances of one `over` binding are two
bindings, each with its own test row or entry.

## Behavior

- **Item admission.** An item's non-null `probabilistic` member SHALL remain
  present for selection whatever its content. Missing admitted typed input or
  malformed content SHALL settle that item `invalid-request` with
  `invalid_runtime_input`/`invalid-value`, naming member `probabilistic`,
  without running an engine. Other items retain their independent settlements.
  `null` and omission are absent and take the claim defaults. Stated limit
  names SHALL survive malformed values for engine-bound conflict checks.
- **Classes.** The driver SHALL route each item to the engine its evidence
  kind selects, through FR-075 negotiation, for every class of FSpec FR-641:
  bounded events, quantiles and means of fractions; unbounded reachability,
  until and always (FR-198); expected rewards; long-run fractions (FR-199);
  every scheduler with and without fairness sets (FR-200); and timed claims,
  by sampling (FR-254) or through digital clocks (FR-204).
- **Unbounded exact claims.** An item naming one of FR-195's unbounded
  forms with `statistical` evidence settles `unsupported` `exact-only-form`
  with no sample drawn (FR-195), and with `exact` evidence runs on EN-5.
- **Budgets.** Search bounds, value-size refusals and actual storage limits
  preserve their typed cause, configured value and setting. No evaluator-call
  ceiling, per-call charge count or fixed poll position is part of the contract.
- **Cancellation.** A cancelled or expired run settles `incomplete` with the
  cancellation or deadline cause and reports what it reached.
- **Reproducibility.** Two runs of one request with one seed SHALL give equal
  item results, whatever `workers` is (FR-191).
- **Native model execution.** The native model probability route forwards
  the requested worker count to owned per-worker model and evaluator
  instances and merges samples by trace index. For a fixed request and seed,
  worker count does not change the statistical result; route-specific charge
  totals and first-denial positions are not result requirements.
- **Refusals.** A claim `under every scheduler`, an exact-only form, or a
  claim with no confidence parameters given `statistical` evidence settles
  `unsupported` with `every-scheduler`, `exact-only-form` or
  `missing-confidence` (FR-195); a method the form does not admit settles
  `invalid-request` `not-statistical` (FR-189); a rejected certificate
  settles `inconclusive` `certificate-rejected{rule, at}` and a witness
  replay that disagrees settles `inconclusive` `replay-parity` (FR-203).

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-741-AC-1 | Over FR-185-AC-1's `Service` compiled from source, the items `{"claim": "P95", "probabilistic": {"evidence": "statistical", "method": {"type": T}, "seed": "7"}}` for `T` each of `okamoto`, `sprt` and `clopper-pearson`, and `{"claim": "LongRun", "probabilistic": {"evidence": "statistical", "method": {"type": "regenerative", "min_cycles": 100}, "seed": "7"}}`, each settle `measured` with a `verdict` naming the method and seed, and the same request gives equal item results with `workers` 1 and 4; each witness it reports replays. | Test (TC-2066) |
| FR-741-AC-2 | Over the same `Service`, an exact item for `P95` settles `proved` `ExactValue{24233/25000}`. Its `conditional` ratio evidence, when requested, has FR-1043 `finite-horizon-measure/v1` parts (numerator `24233/25000`, denominator 1 at the initial key). | Test (TC-2066) |
| FR-741-AC-3 | An exact item for a claim whose exact value is below its threshold settles `refuted` with the semantic counterexample. FSpec FR-421-AC-1's timed claim settles through digital clocks. FR-203-AC-5's undefined claim settles `refuted` with an FSpec FR-413 `undefined-path` semantic counterexample. | Test (TC-2066) |
| FR-741-AC-4 | `probability >= 0.99 [eventually holds(p.done)]` under the infinite-trace profile with `statistical` evidence settles `unsupported` `exact-only-form` with no sample drawn; a `mean of` claim requested with the method `sprt` settles `invalid-request` `not-statistical`; a bounded claim requested with Okamoto and `statistical.max_samples` 10, below its required `N`, settles `incomplete` before sampling, naming `statistical.max_samples`, required N and configured value 10, with zero samples and draws. | Test (TC-2066) |
| FR-741-AC-5 | Through `fsl analyze` over the `Link` model under `Even`, with a start snapshot holding `m` undelivered and `n` delivered, the FR-875 claim `E` at `rational(9, 10)` settles `proved` with `ExactValue{391/400}` at `m` initial key, with `n` confirmed vacuous. At `rational(99, 100)` the claim settles `refuted` with a semantic `counterexample` whose `instance` is `m` reference and whose `binding` is null. | Test (TC-3062) |
| FR-741-AC-6 | `expansion.max_candidates`, model state and transition search bounds, and actual storage limits remain typed controls. Reaching one returns the corresponding incomplete outcome with its configured setting and bound. No evaluator-call ceiling, per-call charge count or fixed cancellation poll position is part of the contract. | Test |
| FR-741-AC-11 | An explicitly selected EN-5 `product/v1` item has the default exact answer. Unknown `exact_probability_route` versions refuse only that item. Requiring `stationary-survival/v1` for a bounded eventuality refuses the form without a product fallback or proof. | Test |
| FR-741-AC-12 | For a stationary two-action source with survival probability 9999999/10000000, the required route publishes the reduced power and computed verdict at horizons 0, 1, 10 and 1000 without enumerating a time product. The default publishes both true and false outcomes without a certificate. Writing compact evidence alone performs no independent check; a check verifies supplied evidence without writing it. | Test |
| FR-741-AC-13 | At a three-transition limit on the four-edge source, the required route settles a search-limit stop without a computed answer. | Test |
| FR-741-AC-8 | An item whose `probabilistic` member is present is present for item selection whatever its content. FSL never applies the absent-member defaults to it (Inputs, “Absent means ...”). An item selection that carries the member without its admitted typed value settles that item `invalid-request` with `invalid_runtime_input`/`invalid-value`, detail member `probabilistic`, and runs no engine. A `proved` result or accepted FR-1041/1043 certificate for such an item is not evidence of selection. | Test |
| FR-741-AC-9 | In one request with items 0..3, where item 3 names `P95` with a typed-invalid `probabilistic` value, item 3 settles at `request_index` 3 with claim `P95`, disposition `invalid-request`, `settled_by` `disposition`, `invalid_runtime_input`/`invalid-value` naming member `probabilistic`, and no result, artifact or accounting stream. Items 0..2 settle byte-equal to the same request without item 3, apart from request identity. | Test |
| FR-741-AC-10 | Request decoding admits a request whose items carry `probabilistic` as a non-object, or as an object with an unknown member or a member of the wrong JSON type (including `limits.max_states` `"bad"`). Each such item settles as AC-9, and the stated limit names survive for conflict checks. `probabilistic: null` and omission are both absent and take the claim defaults. Every other FR-620 closure and wrong-type rule still refuses the whole request. | Test |
| FR-741-AC-7 | Each object reference an analyze item or plan synthesis run writes, other than the graph-evidence key owned by FR-628-AC-4, is FSpec FR-181's typed reference `{"type": "reference", "universe", "object_type", "identity"}`. The universe is a node id, the object type is its effective declaration identity and the identity is lowercase hexadecimal of the key's UTF-8 bytes (FSpec FR-181-AC-21, FR-322), never the engine's text spelling. This applies to `over` bindings and `on each` instances, protocol subjects, scheduled identities, protocol temporal counterexample steps and plan synthesis steps. For `over (b: M::Base)` refuted at key `m` whose admitted record is a `Msg`, the binding validates against FSpec's `TypedValue` and its identity is `"6d"`; a protocol recommendation on `counter` writes receiver identity `"636f756e746572"`. Protocol-analysis counterexample steps use this form under FR-286-AC-41. | Test (TC-2066) |
| FR-741-AC-14 | Altering only the second action's loss weight to 2/10000000 refuses the required stationary form before any power calculation, without a second traversal or proof. | Test |
| FR-741-AC-15 | A stationary four-edge source respects the storage bound of the collection it actually builds. | Test |
| FR-741-AC-16 | The stationary solve returns a value-size refusal when its exact result exceeds the configured value bound. | Test |
| FR-741-AC-17 | At horizon zero unequal unused distributions do not affect the healthy root. At one, an enabled continuation beyond a failed endpoint is irrelevant. At two, that same continuation precludes closure. For the admitted longer source a reached failed state has one unit stutter and the monitor rejects. | Test |
| FR-741-AC-18 | An unknown guard at horizon two refuses before construction. Cancellation, value refusal and search-limit stops do not publish a computed verdict. | Test |
| FR-741-AC-19 | The isolated two-action arithmetic control computes the reduced components of (9999999/10000000)^n at 0, 1, 10 and 1000. Its result is experimental and gives no public route or certification credit. | Test |
| FR-741-AC-20 | Exercise all nine selector pairs on source and checked-package exact items. The explicit stationary selectors write the compact FR-412 objective, while the expanded selector writes the existing expanded certificate. Incompatible requests refuse before construction. On the stationary route, omission of both evidence and check yields a computed result without an independent check or evidence. | Test |
| FR-741-AC-21 | For each of the three selectors, null or a number refuses the whole request at the request stage with `invalid-request`, exit 20, naming the member. No sibling runs, even with an earlier item-level defect. With string values, an unknown version, omitted backend or statistical evidence yields item-local invalid-value and the full member path, route first on a double selector error. Preserve FR-967 precedence and an unaffected sibling for item-level defects. | Test |

## Dependencies

- [FR-620](FR-620-read-a-native-analyze-1-request-and-analyze-its-items.md) and
  [FR-621](FR-621-write-the-analyze-result-as-one-outcome-document-per-request.md)
  own the request and result documents; FSpec FR-331 owns the request item and
  result member schemas; FSpec FR-641 owns the required item classes.
- EN-4: [FR-189](FR-189-decide-a-probabilistic-claim-by-statistical-model-checking.md)
  to FR-193 and FR-254; EN-5: [FR-195](FR-195-check-exact-only-forms-and-route-exact-evidence.md)
  to FR-204; [FR-740](FR-740-emit-random-parameters-workloads-rewards-and-delays-as-v2-probabilistic-nodes.md)
  supplies the package.

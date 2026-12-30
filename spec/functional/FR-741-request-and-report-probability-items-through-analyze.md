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
- For an exact item, `options.exact_probability_route` selects
  `product/v1` or `stationary-survival/v1` (default `product/v1`);
  `options.exact_probability_evidence` independently selects evidence writing
  (`expanded` or `stationary-survival/v1`, default off); and
  `options.exact_probability_check` independently selects checking a supplied
  certificate (`expanded` or `stationary-survival/v1`, default off). When
  selected, `probabilistic.certificate` is required and supplies the document
  to check; without selection that request member is not admitted. A missing
  selected input is an item `invalid-request` with no engine call. Writing
  alone does not check, and checking alone emits no certificate. Each selected `stationary-survival/v1` profile requires the matching
  `stationary-survival/v1` route; `expanded` is compatible with either route.
  Write and check profiles are independent and may differ when each is route-compatible. Invalid option values retain typed
  request refusal.
- FSL writes every member FSpec FR-331 requires of the item that the caller
  leaves out, with the defaults above, so the item it hands to negotiation is
  a complete FR-331 item.
- Each absent limit takes its published default (FSpec FR-461). The method
  is a request setting: it enters neither the claim's normal form nor its
  obligation identity (FR-186).
- For the model subject, the adapter SHALL retain finite local `expansion.max_candidates` and its published default, plus actual search, storage and cancellation controls. No evaluator-call ceiling is part of this request contract.

## Outputs

### Result members

- `record`: for statistical evidence, FR-192's settlement of the
  `StatisticalOutcome`: `measured` with its verdict, or `incomplete`,
  `unsupported` or `invalid-request` with its cause; for exact evidence,
  FR-203's settlement: `proved` with `ExactValue` or `ValueBounds`; its
  certification is `certified` only after an explicitly selected supplied-
  certificate check accepts, and otherwise `uncertified`. Other exact records
  settle as `refuted`, `incomplete`, `inconclusive` or `unsupported`.
- `verdict`, for a `measured` record (FSpec FR-331's `measured | verdict`): the
  FR-410 `StatisticalVerdict`, holding the method, the seed, the sampler
  identity, and per test its index, initial state, binding, instance,
  trace-index range, counted samples, drawn samples, estimate and interval
  (no interval for `sprt`), as FR-189 and FR-191 define them, and its
  `witnesses`: up to `max_witnesses` sampled witnesses (FR-193), each with its
  trace index and the outcome it records, replayable from the item and the
  emitted package with no engine present.
- `certificate`, for an exact `proved` record: FR-621's `{identity, checker,
  accepted}`, plus `kind` (`exact`, `lower`, `upper`, `long-run` or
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
- **Exact evidence options.** EN-5 writes evidence only when the writing
  selector is present and runs the independent checker only when the check
  selector is present. The two actions are independent. An explicitly
  requested check of invalid supplied evidence preserves its typed rejection;
  source admission and source evaluation errors remain typed producer
  outcomes.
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
| FR-741-AC-2 | With exact evidence writing and checking explicitly selected, over the same `Service`, an exact item for `P95` supplies a valid `probabilistic.certificate` for checking and writes `expanded` evidence. It settles `proved` `ExactValue{24233/25000}` with an emitted `certificate` of kind `conditional`, mode `ratio`, whose parts are FR-1043 `finite-horizon-measure/v1` documents (numerator `24233/25000`, denominator 1 at the initial key), and a separate accepted `certificate_check` receipt for the supplied document; for each remaining fixture the request also supplies its described valid certificate, selects checking, and receives a separate accepted `certificate_check` receipt. | Test (TC-2066) |
| FR-741-AC-3 | An exact item for a claim whose exact value is below its threshold settles `refuted` with the semantic counterexample. When evidence writing is selected, its replay receipt is present only after the requested replay reproduces the witness. FSpec FR-421-AC-1's timed claim settles through digital clocks; when certificate checking is selected, the supplied certificate has an accepted `certificate_check` receipt. FR-203-AC-5's undefined claim settles `refuted` with an FSpec FR-413 `undefined-path` semantic counterexample; when evidence writing is selected, its replay is present and reproduced, at either threshold. | Test (TC-2066) |
| FR-741-AC-4 | `probability >= 0.99 [eventually holds(p.done)]` under the infinite-trace profile with `statistical` evidence settles `unsupported` `exact-only-form` with no sample drawn; a `mean of` claim requested with the method `sprt` settles `invalid-request` `not-statistical`; a bounded claim requested with Okamoto and `statistical.max_samples` 10, below its required `N`, settles `incomplete` before sampling, naming `statistical.max_samples`, required N and configured value 10, with zero samples and draws. | Test (TC-2066) |
| FR-741-AC-5 | Through `fsl analyze` over the `Link` model under `Even`, with a start snapshot holding `m` undelivered and `n` delivered, the FR-875 claim `E` at `rational(9, 10)` settles `proved` with a written `certificate` of kind `conditional`, mode `ratio`, whose numerator is `391/400` and denominator 1 at `m` initial key, with `n` confirmed vacuous. When checking is selected, the request supplies a valid probability certificate and the item carries an accepted `certificate_check` receipt. At `rational(99, 100)` the claim settles `refuted` with a semantic `counterexample` whose `instance` is `m` reference and whose `binding` is null. | Test (TC-3062) |
| FR-741-AC-6 | `expansion.max_candidates`, model state and transition search bounds, and actual storage limits remain typed controls. Reaching one returns the corresponding incomplete outcome with its configured setting and bound. No evaluator-call ceiling, per-call charge count or fixed cancellation poll position is part of the contract. | Test |
| FR-741-AC-7 | For an exact item, write-only emits the requested `certificate` document without checker status and settles any semantic proof `uncertified`. Check-only requires `probabilistic.certificate`, emits no certificate document, and returns `certificate_check` with the supplied certificate identity and its typed acceptance or rejection; acceptance settles a proved result `certified`, while rejection settles `inconclusive` with the typed certificate rejection. With both selectors, the emitted document and supplied checked document are independent and may use different compatible profiles; output contains the emitted `certificate` and the separate `certificate_check` receipt. With neither selector, neither document nor receipt is present and no checker runs. Route defaults to `product/v1`; each selected profile must be compatible with the route. | Test |
| FR-741-AC-11 | Each of these object references an analyze item or a plan synthesis run writes, other than the graph-evidence key that FR-628-AC-4 owns, is FSpec FR-181's typed reference `{"type": "reference", "universe", "object_type", "identity"}` with the universe a node id, the object type its effective declaration identity and the identity the lowercase hexadecimal of the key's UTF-8 bytes (FSpec FR-181-AC-21, FR-322), never the engine's text spelling: the `over` binding and the `on each` instance of a counterexample or an exact entry, the protocol subject's `over`, the receiver and reference arguments of a scheduled identity, the receiver, actor, reference arguments and send-record references of a step of a protocol subject's temporal counterexample (FSpec FR-433; FSpec FR-822's recommendation `receiver` and `actor` among them), and the receiver and reference arguments of a plan synthesis step. For `over (b: M::Base)` refuted at the key `m` whose admitted record is a `Msg`, the `over` binding validates against FSpec's `TypedValue` and its `identity` is `"6d"`; a protocol recommendation on the object `counter` writes the receiver identity `"636f756e746572"`. The steps of a protocol-analysis counterexample (FR-331 and FR-286 plays) are written in this form by FR-286-AC-41. | Test (TC-2066) |
| FR-741-AC-8 | An item whose `probabilistic` member is present is present for item selection whatever its content. FSL never applies the absent-member defaults to it (Inputs, “Absent means ...”). An item selection that carries the member without its admitted typed value settles that item `invalid-request` with `invalid_runtime_input`/`invalid-value`, detail member `probabilistic`, and runs no engine. A `proved` result or accepted FR-1041/1043 certificate for such an item is not evidence of selection. | Test |
| FR-741-AC-9 | In one request with items 0..3, where item 3 names `P95` with a typed-invalid `probabilistic` value, item 3 settles at `request_index` 3 with claim `P95`, disposition `invalid-request`, `settled_by` `disposition`, `invalid_runtime_input`/`invalid-value` naming member `probabilistic`, and no result, artifact or accounting stream. Items 0..2 settle byte-equal to the same request without item 3, apart from request identity. | Test |
| FR-741-AC-10 | Request decoding admits a request whose items carry `probabilistic` as a non-object, or as an object with an unknown member or a member of the wrong JSON type (including `limits.max_states` `"bad"`). Each such item settles as AC-9, and the stated limit names survive for conflict checks. `probabilistic: null` and omission are both absent and take the claim defaults. Every other FR-620 closure and wrong-type rule still refuses the whole request. | Test |

## Dependencies

- [FR-620](FR-620-read-a-native-analyze-1-request-and-analyze-its-items.md) and
  [FR-621](FR-621-write-the-analyze-result-as-one-outcome-document-per-request.md)
  own the request and result documents; FSpec FR-331 owns the request item and
  result member schemas, including supplied probability-certificate input and its separate check receipt; FSpec FR-641 owns the required item classes.
- EN-4: [FR-189](FR-189-decide-a-probabilistic-claim-by-statistical-model-checking.md)
  to FR-193 and FR-254; EN-5: [FR-195](FR-195-check-exact-only-forms-and-route-exact-evidence.md)
  to FR-204; [FR-740](FR-740-emit-random-parameters-workloads-rewards-and-delays-as-v2-probabilistic-nodes.md)
  supplies the package.

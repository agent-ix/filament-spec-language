---
id: FR-875
title: "Settle each instance of a probabilistic on-each claim through analyze"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-022
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-186
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-125
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-127
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-741
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-196
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-204
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-201
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-407
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-331
    type: depends_on
---
# FR-875: Settle each instance of a probabilistic on-each claim through analyze

## Description

When an analyze item (FR-741) names a `probabilistic` claim whose activation
is `on each (x: T)`, optionally with `when (g)`, FSL SHALL form one instance
per key of `T`'s population in the start snapshot, in product with any `over`
parameter, and settle each instance under the claim's scheduler and evidence
kind when its analysis profile admits it. FSL SHALL settle the item from the
instances: `inconclusive` with cause
`no-instance` when there is no instance, `refuted` naming the first failing
instance in key order when one fails, and `proved` or `measured` otherwise.
An `on each` claim settles from source exactly as an `on origin` claim does;
it is never `unsupported` for its activation.

## Use case

A modeller states that every message that is still undelivered is delivered
eventually with probability at least 9/10:
`probabilistic E using inf on M under Even on each (k: M::Msg) when (not k.delivered) { probability >= rational(9, 10) [ eventually holds(k.delivered) ] }`.
Over a start snapshot with one undelivered message the item is proved; over a
snapshot with no message the item is inconclusive rather than vacuously
proved; with a delivered message beside an undelivered one, the delivered
message never activates and does not count against the claim.

## Inputs

- A checked `probabilistic` claim with activation `Each{parameter type,
  guard}` (FR-186 "Activation"), its checked package (FR-740) and the
  analyze request's start snapshots (FR-620).

## Outputs

- One FR-741 item result. A `refuted` item's counterexample names the failing
  instance's key.

## Behavior

### Instances

- FSL SHALL form the instances of an `on each (x: T)` claim from the keys of
  every population of the start snapshot that admits `T` (FR-125
  "Instancing"), in key order, in product with the `over` parameter's
  instances when the claim has one.
- A start snapshot whose populations admitting `T` hold no object gives no
  instance. FSL SHALL settle the item `inconclusive` with cause
  `{"kind": "no-instance"}` (FR-127; the outcome document spells a cause under `kind`, FR-291-AC-1, while FSpec FR-331's bare `type` is the provider-entry spelling), before any state is
  explored, and SHALL NOT settle it `proved`: a claim about every member of
  an empty population carries no evidence about the model.
- For a nonempty instance set, FSL SHALL check the analysis profile before
  evaluating any instance's activation, value or evidence. If the form is
  outside the admitted profile, FSL SHALL settle the item by the unsupported
  profile boundary below and SHALL NOT require per-instance evidence. The
  empty-instance `no-instance` result above takes precedence when the set is
  empty.

### Activation and conditioning

- The following activation and conditioning rules apply only after the
  analysis profile admits the request.
- Each instance SHALL be read from its run's first activating position, the
  first position at which `g` holds for that instance's object, or position 0
  when the claim has no guard, and SHALL be conditioned on the run activating
  (FSpec FR-407 "Activation"). A run that never activates is not counted.
- Under an admitted profile, an instance SHALL hold vacuously when no first
  activating state is reachable (FR-196 "Conditioned readings"): under a workload its activation
  has probability 0, and under every scheduler no scheduler activates. No
  activated run exists to violate it. Such an instance never makes the item `refuted` and never makes it `inconclusive`.
- Under an admitted profile, an activated instance's value SHALL be the
  conditioned value of FR-196 "Conditioned readings": under a workload that leaves no choice the exact
  ratio of `Pr(E and act)` to `Pr(act)`, and under every scheduler or a
  workload with free delays the optimum over the schedulers that activate,
  by the reset construction. Its proof carries FR-201's
  `Conditional` certificate.

### Settling the item

- Under an admitted profile, each instance SHALL be settled with the claim's
  evidence kind (FR-741): an exact instance by its exact value against the
  bound, a statistical instance
  by its measurement.
- Under an admitted profile, the item SHALL be `refuted` when any instance
  fails, and its counterexample SHALL name the first failing instance in key
  order, so a rerun names the
  same instance.
- Otherwise, for an admitted analysis profile, the item SHALL be `proved`
  under exact evidence, or `measured`
  under statistical evidence, carrying the instances' evidence in FR-741's
  result members.
- The item SHALL NOT be settled `unsupported` for its activation.
- A failing every-scheduler reachability instance SHALL be refuted by its
  conditional `Optimum` document carried as subsystem evidence. Replay SHALL
  check the document against the original claim and named instance, retaining
  all independent post/reset checks, and require strict threshold violation;
  an equal optimum never refutes. Proof-role documents still require the
  original threshold to hold.
- **Profile boundary.** FR-201's `on-each-reachability/v1` profile admits
  an exact, untimed, unbounded `eventually` reachability claim under a
  resolved workload that leaves no choice or under every scheduler, with no
  fairness, clocks, rewards or cyclic continuation. A resolved workload uses
  its conditional ratio; every-scheduler claims use FR-196's reset construction
  and FR-201's `Conditional` optimum certificate, selecting the minimum for
  `>=` and the maximum for `<=` over schedulers that activate. The timed `on each` extensions are an exact
  bounded `steps` comparison of the form `steps from holds(A) until holds(B)
  within h <= n`, under every scheduler or a resolved workload whose delays
  are all discrete, and the time-window measures of FR-204-AC-57 (a weighted
  fraction, `steps` or `accumulate` over a time horizon, no `over`) under a
  resolved workload. It is admitted only when FR-204 selects the digital timed
  product route and that route emits replayable `Paths` evidence. These timed
  extensions do not admit timed eventuality or other timed formula/measure
  forms, free delays, authored fairness, statistical evidence, or the region
  route. Outside the untimed reachability profile and this specific timed
  `steps` extension, the analyzer settles an `on each` item `unsupported`
  with FR-272's `unsupported_construct`/`not-yet-implemented` diagnostic and
  no `cause`, numeric value or certificate. The untimed profile also excludes
  cyclic continuation graphs. This is an
  evidence/profile boundary, not a refusal of the `on each` activation: the
  source reader admits the activation, and the same form without `on each`
  may have a profile. Profile rejection occurs after instance formation but
  before per-instance evaluation; the empty-instance `no-instance` result
  takes precedence. For an unsupported profile form, at least one actual
  instance is present in the acceptance cases below, so `unsupported` is not
  `no-instance`.
- An in-profile on-each claim whose activation guard or eventuality target is
  undefined at a reachable state of an instance's phase graph settles
  `refuted`, category `violation`, with FR-202's undefined-path witness and
  cause `undefined-evaluation`. Its `binding.instance` names the instance
  whose read is undefined. When several instances have such a read, the first
  instance in key order is selected. The witness is emitted only after
  independent replay reproduces the read against the checked subject.
- An in-profile on-each refutation that needs more than `max_witness_paths`
  path sets (FR-202 would then emit subsystem evidence) settles `incomplete`
  instead, not `unsupported`, with `LimitReached` whose `limit` is
  `max_witness_paths`, whose `value` is the count reached and whose `setting`
  is `exact_prob.max_witness_paths` (request member
  `limits.max_witness_paths`; FR-203's "Another limit reached" row, FR-255),
  until QSL-3004 builds FSpec FR-413's subsystem-certificate fallback (lower
  certificates for V and N). This is an implementation gap, not a refusal.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-875-AC-1 | Through `fsl analyze` over the `Link` model, the claim `E` of the use case with a start snapshot whose `msgs` population holds no object settles `inconclusive` with cause `no-instance`, never `proved` and never `unsupported`. | Test (TC-2485) |
| FR-875-AC-2 | With a start snapshot holding `m` undelivered and `n` already delivered, `E` settles `proved`: `n` never activates and holds vacuously. The same claim at `rational(99, 100)` settles `refuted`, its counterexample naming `m` and not `n`. | Test (TC-2486) |
| FR-875-AC-3 | With a start snapshot holding `a` and `b`, both undelivered, `E` at `rational(99, 100)` settles `refuted` with a counterexample naming `a`, the first failing instance in key order; two runs give equal items. | Test (TC-2487) |
| FR-875-AC-4 | With a `Link` snapshot holding one undelivered message, an exact on-each eventuality under every scheduler is `proved` at `>= rational(24, 25)` with conditioned minimum `24/25` and at `<= rational(99, 100)` with conditioned maximum `99/100`, each carrying a `Conditional` optimum certificate. It is `refuted` at `>= rational(97, 100)` and at `<= rational(98, 100)`. The same form under a workload whose subject has a free delay settles `unsupported` with `unsupported_construct`/`not-yet-implemented`, no `cause`, numeric value or certificate; it is not reported as unsupported for activation or as `no-instance`. | Test (TC-3211) |
| FR-875-AC-5 | With a nonempty `Link` snapshot, an on-each eventuality requested with statistical evidence settles `unsupported` with `unsupported_construct`/`not-yet-implemented`, no `cause`, measurement or certificate; it is not reported as unsupported for activation or as `no-instance`. | Test (TC-3211) |
| FR-875-AC-6 | With a nonempty `Link` snapshot whose on-each instance has a cyclic continuation graph, the item settles `unsupported` with `unsupported_construct`/`not-yet-implemented`, no `cause`, numeric value or certificate; it is not reported as unsupported for activation or as `no-instance`. | Test (TC-3211) |
| FR-875-AC-7 | With a nonempty `Link` snapshot, on-each `always`, `until`, bounded eventuality, expected-reward, long-run-fraction, every measure other than FR-875-AC-11's bounded timed `steps` comparison and FR-204-AC-57's time-window measures, and quantile claims each settle `unsupported` with `unsupported_construct`/`not-yet-implemented`, no `cause`, numeric value or certificate; none is reported as unsupported for activation or as `no-instance`. | Test (TC-3211) |
| FR-875-AC-8 | With a nonempty `Link` snapshot, an on-each eventuality over a timed subject and one with an authored fairness set each settle `unsupported` with `unsupported_construct`/`not-yet-implemented`, no `cause`, numeric value or certificate; neither is reported as unsupported for activation or as `no-instance`. A timed `on each` bounded `steps` comparison is the sole exception, and only under the digital timed-product conditions of FR-875-AC-11. | Test (TC-3211) |
| FR-875-AC-9 | With `Link`'s start snapshot holding one undelivered message `m`, an in-profile exact eventuality whose `on each` activation guard `1 div k.attempts > 0` is undefined at the initial reachable state settles `refuted`, category `violation`, with cause `undefined-evaluation`/`division-by-zero`. The exact outcome document carries FR-202's `undefined-path` counterexample; `counterexample.instance` names `m`; no certificate or numeric value is written. The evidence reproduces against the checked subject. | Test |
| FR-875-AC-10 | With `Link`'s start snapshot holding one undelivered message `m`, an in-profile exact eventuality with guard `not k.delivered` and target `1 div k.attempts > 0` has an undefined target at its initial reachable active state and settles as AC-9. The wire identifies the containing claim occurrence; `counterexample.instance` names `m`; no certificate or numeric value is written. | Test |
| FR-875-AC-11 | With a nonempty timed `Link` snapshot and an exact bounded `steps from holds(A) until holds(B) within h <= n` claim activated `on each (q: T)`, the analyzer admits the item under every scheduler or a resolved workload with only discrete delays only when FR-204 selects its digital timed-product route and emits replayable `Paths` evidence. When the per-instance guard first holds after an initial prefix (an `arm` step makes `q.phase = 1`), the Steps window starts at that first guarded position: the steps of the prefix and the activating step do not count, so with `send` and `reply` the two counted steps the claim with `<= 1` settles `refuted` on replayable `Paths` evidence, and replay validates the prefix from the instance's initial key. The holding claim `<= 2` is settled `proved` only without `over` under a resolved workload, through FR-204-AC-57's per-instance window documents; the holding claim with both `over` and `on each` under every scheduler stays the typed `not-yet-implemented` stop. Region-route, free-delay, authored-fairness, statistical, and other timed formula or measure forms remain outside this profile and settle `unsupported` as in AC-8. | Test |

## Dependencies

- [FR-186](FR-186-check-probabilistic-claim-forms-at-s3.md) checks and records
  the `on each` activation this requirement settles.
- [FR-125](FR-125-read-a-model-subject-s-behaviours-as-temporal-traces.md)
  defines instancing and `NoInstance`.
- [FR-741](FR-741-request-and-report-probability-items-through-analyze.md)
  carries the item request and result members.
- FSpec FR-407 "Activation" gives the meaning; FSpec FR-331 the result causes.

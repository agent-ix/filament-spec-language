---
id: FR-201
title: "Check a probability certificate"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-498
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-740
    type: references
  - target: ix://agent-ix/filament-specification/FR-641
    type: references
  - target: ix://agent-ix/filament-spec-language/US-023
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-028
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-098
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-196
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-200
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-198
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-199
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-126
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-1041
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-1042
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-1043
    type: references
  - target: ix://agent-ix/filament-specification/FR-331
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-412
    type: depends_on
  - target: ix://agent-ix/filament-contract-ir/FR-070
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-125
    type: depends_on
---
# FR-201: Check a probability certificate

## Description

When `options.exact_probability_evidence` explicitly selects writing, EN-5
SHALL emit the requested `ProbabilityCertificate` (ADR-028 CE-1). Ordinary exact-route
requests do not write evidence or invoke this independent checker. Checks
needed to establish the exact result apply in every mode, as FR-203 requires.
FSpec FR-412 defines the certificate contract and the exact conditions its
checker verifies. The layer-6 facade entry
`fsl_replay::check_probability_certificate` SHALL apply that contract using
FSL's recompile, product enumeration and graph code, without an engine
present. It solves no equation and runs no iteration. The checker is part of
the qualified core (ADR-028 CE-7). When checking is explicitly requested, the checker validates the certificate
supplied in `probabilistic.certificate`; an emitted document is a separate
output and is not substituted for that input.

EN-5 consumes FSpec FR-412's exact-probability request options. An omitted
`options.exact_probability_route` selects `product/v1`; the accepted values
are `product/v1` and `stationary-survival/v1`. An omitted
`options.exact_probability_evidence` requests no certificate writing; its
accepted explicit values are `expanded` and `stationary-survival/v1`.
`options.exact_probability_check` requests no independent check when omitted;
its accepted explicit values are `expanded` and `stationary-survival/v1`,
selecting the profile of the supplied certificate to check. The input
member is required when this selector is selected. These selectors are independent: writing alone does not check, and checking alone
emits no certificate.
`expanded` is compatible with either route. Compact
`stationary-survival/v1` writing or checking requires the matching route. The
write and check profiles may differ, provided each is compatible with the
selected route.
An incompatible selected form is refused as unsupported before construction,
without a fallback route. A non-string value, including `null`, refuses the
request; an unknown string spelling refuses the affected item in route,
writing, then check order, as FR-741 defines.

## Use case

A reviewer receives a `proved` result for §15.4's claim at threshold 0.95
with `options.exact_probability_check` explicitly selected and a `probabilistic.certificate` supplied in the request.
The checker recompiles the model, rebuilds the product, checks that the
certificate's values `24/25` and `4/5` are the minimum over both actions at
each live state, and accepts. A certificate with one value altered is
rejected, and the item stays `inconclusive`.

## Inputs

EN-5 probability requests carry these item options (FR-412). When
`exact_probability_check` is selected, the request also carries the supplied
`probabilistic.certificate` document to check; the option names its profile,
and the checker validates its identity and complete certificate contents.

```json
{
  "options": {
    "exact_probability_route": "product/v1 | stationary-survival/v1",
    "exact_probability_evidence": "expanded | stationary-survival/v1",
    "exact_probability_check": "expanded | stationary-survival/v1"
  }
}
```

All three members are optional. Omitted route selects `product/v1`; omitted
evidence means no certificate is written; omitted check means no independent
check runs. Writing and checking selectors are independent. An explicit check selector requires and checks the supplied
`probabilistic.certificate`, even when this run does not write a certificate. The
`expanded` profile is compatible with either route; compact
`stationary-survival/v1` writing and checking require the matching route.
An incompatible selected form is refused as unsupported before construction.
Non-string values refuse the request; unknown string spellings refuse the
affected item in selector order.

```rust
pub struct ProbabilityCertificate {
    pub identity: ObligationIdentity,           // ADR-013 O-09
    pub objective: Objective,                   // targets or decided states, reward, min/max/workload, fairness set
    pub kind: CertificateKind,                  // Lower, Upper, Exact, LongRun, Conditional
    pub values: Vec<(ProductKey, Rational)>,
    pub ranking: Option<Vec<(ProductKey, u64)>>,  // Lower and Exact probability profiles; expected-reward Lower omits it
    pub policy: Option<Vec<(ProductKey, WitnessEntry)>>, // closed FR-202 choices/distributions
    pub components: Option<Vec<ComponentCertificate>>, // LongRun: value and gain–bias per component
    pub conditional: Option<ConditionalCertificate>,   // Conditional: see "Conditional certificates"
}

pub enum ConditionalCertificate {
    Ratio { numerator: Box<ProbabilityCertificate>, denominator: Box<ProbabilityCertificate> },  // a workload that leaves no choice
    Optimum { post: Box<ProbabilityCertificate>, reset: Box<ProbabilityCertificate> },       // every scheduler, workload-minimum, workload-maximum
    Vacuous,
}

pub fn check_probability_certificate(
    wire: ReplayRequestWire,                    // FR-098
    subject: &ModelTraceSubject,                // FR-128
    replay_limits: ReplayLimits,                 // FR-098 replay.input_bytes bound
    item: &ObligationIdentity,
    certificate: &ProbabilityCertificate,
    limits: &ExactProbLimits,
) -> Result<CertificateCheck, ReplayRefusal>;

pub enum CertificateCheck {
    Accepted { bound_side: Bound },
    Rejected(CertificateRejection),
    Stopped(ExactProbLimit),
    NoInitialState,                             // FR-125; see "Instancing outcomes"
    NoInstance,
}
```

The checker uses FR-338's `CertificateRejection{rule, at}`. FR-338's
`CertificateRule` gains `InequalityFails` and `ThresholdMissed`; the checker
also uses FR-169's `RankMissing` and `RankBroken` and FR-163's `Malformed`.
FR-338's `CertificateLocus` gains `ProbabilisticProductState { key: ProductKey, part:
Option<ConditionalPart> }`, the complete FR-196 product key and, inside a
`Conditional` certificate, the part (`Numerator`, `Denominator`, `Post` or
`Reset`) whose check failed; the checker also uses FR-163's
`CertificateMember`. FSpec FR-331 writes the first as its probabilistic
product state form `{product_key}`, with `part` when present, and the second as `{member}`.

| Failure | `rule` | `at` |
| --- | --- | --- |
| An `Upper`, `Lower`, `Exact`, expected-reward or `LongRun` condition fails at a state, a policy entry required by its profile is missing, has the wrong mode or names a choice that is not enabled there, or a recurrent component under the policy lacks observation progress or fairness | `InequalityFails` | `ProbabilisticProductState` of the first failing state in canonical order; for a component, its first state |
| For a quantile claim with `y(s0) = 0`, the tight-action search reaches an activated state | `InequalityFails` | `ProbabilisticProductState` of the first reachable activated state |
| For unbounded positive-value progress, a non-target state with `x > 0` has no rank | `RankMissing` | `ProbabilisticProductState` of that state |
| The closed acyclic expected-reward document profile's ranking omits a reachable stopped-graph state | `Malformed` | `CertificateMember("ranking")` |
| A ranked non-target state with `x > 0` has no successor of positive probability, `x > 0` and a smaller rank | `RankBroken` | `ProbabilisticProductState` of that state |
| The conditions hold, but the initial state's value is not on the claim's side of the threshold | `ThresholdMissed` | `ProbabilisticProductState` of the initial state |
| A `Lower` or `Exact` probability-profile certificate without `ranking`, an expected-reward `Lower` certificate with `ranking`, a lower bound on a maximum without `policy` where its profile requires that member (excluding FR-1042 optional-hint documents), or a `LongRun` certificate without `components`, a `Conditional` certificate without `conditional`, with an unknown `mode`, without a part its mode requires or with a part that is not `Exact`, an `Optimum` `reset` without `policy` or `ranking`, a `reset` whose `values`, `policy` or `ranking` miss, repeat or add a rebuilt reachable waiting state, a `Randomized` `reset` policy entry without a fairness set, a part of the closed on-each reachability conditional profile whose `values` or `ranking` miss, repeat or add a rebuilt reachable state, or a `Ratio` certificate under an objective other than `workload` | `Malformed` | `CertificateMember` naming `ranking`, `policy`, `components`, `conditional`, `mode`, `numerator`, `denominator`, `post` or `reset` |
| A `Ratio` denominator of 0 at an initial key from which a first activating state is reachable, or a `Vacuous` certificate where one is reachable | `InequalityFails` | `ProbabilisticProductState` of the initial state |
| A part of a `Conditional` certificate fails its own conditions (for `reset`, FR-196's proper-optimum conditions); parts are checked in the order `numerator`, `denominator` or `post`, `reset`, and the first failing part is reported | that part's rule | that part's `ProbabilisticProductState` with `part` naming it |

For [FR-1042](FR-1042-certify-value-bounds-with-lower-and-upper-certificates.md)
`value-bounds/v1` documents, the checker SHALL apply that profile's optional
policy-hint rules instead of the missing-policy failures above. An omitted
hint SHALL trigger independent selection of the first action satisfying all
per-state conditions in canonical full-product-action order. A present hint
SHALL be checked without fallback. No satisfying inequality action SHALL
reject `InequalityFails`; inequality candidates that all fail required
progress or rank SHALL reject `RankBroken`, at the state's product key.
Other profiles SHALL retain their own policy coverage and presence rules.

## Behavior

### Producer source admission

The producer SHALL admit and evaluate the original checked source subject
before constructing a stationary-survival document. Source admission,
undefined predicates and typed stops retain their own refusal or incomplete
outcomes; they are not converted to zero, false, or an unsupported evidence
shape. For the admitted origin-event-position `always[0,n]` profile, `n = 0`
checks only the initial predicate: false has exact value zero and true has
exact value one. It does not inspect operations, draws, transitions or guards.

### Emission

- When `options.exact_probability_evidence` explicitly opts in, EN-5 SHALL
  build the requested certificate for a `proved` outcome and write it. This
  selector alone does not invoke the checker. When
  `options.exact_probability_check` explicitly opts in, EN-5 SHALL check the
  supplied `probabilistic.certificate` under that profile and preserve typed
  acceptance or rejection. This selector alone writes no certificate. With both omitted,
  EN-5 writes no certificate and invokes no independent checker.
- For an opted-in writing request, an exact value yields an `Exact`
  certificate; a dyadic interval yields a `Lower` and an `Upper` certificate;
  a long-run result yields a
  `LongRun` certificate with the gain–bias pairs of FR-199; for a conditioned
  reading other than a quantile over every scheduler, a `Conditional`
  certificate (see "Conditional certificates").
- For an opted-in writing request, EN-5 SHALL emit a valid certificate
  document for every exact proof of every
  class FSpec FR-641 requires: finite-horizon forms, unbounded reachability,
  until and always, expected rewards and long-run fractions, each under a
  workload and under every scheduler with or without a fairness set, and the
  timed forms through digital clocks (FR-204). A class with a closed document
  profile below is written in that profile; every other class is written in
  the general `ProbabilityCertificate` form above and checked by the general
  conditions below. Ordinary proofs do not require independent checking.
  Further closed profiles certify an unbounded eventual claim under a
  fairness set ([FR-1041](FR-1041-certify-unbounded-fair-eventual-verdicts.md)),
  a `ValueBounds` proof by a `lower` and an `upper` document
  ([FR-1042](FR-1042-certify-value-bounds-with-lower-and-upper-certificates.md))
  and every claim over a bounded measure
  ([FR-1043](FR-1043-certify-finite-horizon-measure-verdicts.md)); an
  undefined evaluation refutes with FR-202's `Undefined` evidence, which its
  checked-subject undefined entry replays.
- The independent checker binary `fsl-probability-check` SHALL accept, in a
  process that links no `fsl-analyze` code, every certificate EN-5 emits
  when evidence is explicitly requested,
  of each of the kinds `Exact`, `Lower`, `Upper`, `LongRun` and
  `Conditional`, from the
  certificate bytes, the byte provision and the subject binding.
### Closed reachability document profile

For untimed unbounded `eventually` reachability and the bounded subset below, the
document codec SHALL implement the following FSL-owned profile of FSpec
FR-412's open, nonempty `objective` object. This profile does not narrow the
other objective obligations above and below; unsupported forms SHALL remain
explicitly unsupported rather than be encoded as this profile.

- The objective SHALL have exactly `profile`, `targets`, `optimization` and
  `fairness`. `profile` SHALL be
  `"filament.probability-objective/reachability/v1"`; `targets` SHALL be the
  complete set of reachable target product keys in the certificate's checking
  scope, transported using FSpec
  FR-331's `ProbabilityProductKey`; `optimization` SHALL be `"minimum"`,
  `"maximum"` or `"workload"`; `fairness` SHALL be the empty array. An empty
  target set is valid. Targets are extensional evidence, not an expression
  encoding or a trusted qualitative set: the checker SHALL independently
  evaluate the checked claim's target over its own reachable product and
  compare the exact set before acceptance. It SHALL rederive optimization
  from the checked claim, not from certificate values.
- For a claim-side FR-1042 `lower` over an unbounded eventual base, the
  checking scope SHALL be the initial key, the states named in `values` and
  their immediate successors, expanding only named states. Its `targets`
  SHALL contain exactly the targets independently derived in that scope.
  The checker SHALL use this scope even when its limits admit the whole
  product; increasing `max_states` SHALL NOT change the objective or cause
  an otherwise valid partial document to be refused. Every named state
  SHALL be reachable from the initial key through named states. For this
  check, `max_states` SHALL bound the number of named value rows; unnamed
  successors SHALL instead consume the existing edge and storage budgets.
  Exact, upper and counterpart documents retain their whole-product scope.
- Admission SHALL require one subject initial state, at most one admitted
  claim binding, no clocks, reward or authored fairness. The unbounded
  subset SHALL retain its acyclic continuation graph restriction apart
  from implicit terminal stutter. The bounded subset SHALL admit
  origin-activated event-position `eventually[0,h] holds(P)` and
  `always[0,h] holds(P)` with a finite nonnegative position horizon and a
  checked state predicate P; its undecided monitor product SHALL terminate,
  even when the underlying model graph is cyclic. An origin-activated
  event-position claim whose event is a bare `holds(P)` with no temporal
  operator (an unwindowed atom claim) SHALL be read as `eventually[0,0] holds(P)` and admitted to
  this subset under that reading. The reading rests on FSpec FR-407's bounded
  event, whose truth depends on positions from its activating position up to
  its horizon, and on FSpec FR-091's position semantics, under which an atom
  reads only the position it is evaluated at, so its horizon is 0. It agrees
  with FSpec FR-411's bound that every product path is decided within
  `h + 1` positions, here one. Its admission, objective, targets,
  optimization, values, ranks, rejection rules and verdict SHALL be those of
  the explicit `eventually[0,0] holds(P)` spelling of the same claim; only
  the claim identity and the checked formula context carried in its keys
  differ. No profile, objective member or document field is added. For `always`, `targets`
  are the accepting decided states the qualified monitor reaches once P
  has held through position h, and a terminal state closes by FR-126's
  profile false-extension, as for `eventually`. Other temporal forms remain
  unsupported by this profile.
  Both subsets retain FR-196's Markov successor restrictions.
  Workload admission SHALL require a single resolved
  distribution at each live state. Unsupported shape, profile version,
  optimization or certificate kind SHALL give an explicit unsupported
  result with no accepted certificate.
- The document SHALL have exactly `identity`, `objective`, `kind`, `values`
  and `ranking`, with `kind` equal to `"exact"`. Identity SHALL use the
  existing structural `{node_id, model, ordinal}` contract. Values SHALL
  use FSpec's existing `{state, value}` rows and `Rational` representation
  `{numerator, denominator}`, both canonical decimal integer strings with
  a positive denominator (zero is `"0"/"1"`);
  ranking SHALL be required and use its existing `{state, rank}` rows and
  `Count` (JSON integer 0 through 9007199254740991). No new top-level
  discriminator, package identity or field is introduced. Lower, upper,
  long-run, policy and component documents are outside this codec profile.
- The writer SHALL use RFC 8785 UTF-8 canonical JSON. The reader SHALL
  reject malformed UTF-8/JSON, duplicate or unknown members, missing
  members, noncanonical bytes, nonreduced rationals, nonpositive
  denominators and noncanonical integer strings rather than normalize
  them into accepted evidence. It SHALL use FSpec's existing unpadded
  canonical base64url transport for state keys. `targets`, `values` and
  `ranking` SHALL each be strictly ascending by decoded complete canonical
  key octets, with no duplicate keys. Values and ranking SHALL cover
  exactly the checker-rebuilt reachable states, including terminal states;
  probabilities SHALL lie in [0,1].
- Keys SHALL use FR-196's authoritative complete basis, including the actual
  `binding`, `instance` and `activation`, through the shared
  `model_state_product_key` helper for the unbounded subset.
  This checker profile has no reset process, so its keys use the original
  eight-member representation; FR-196 appends `root` only for a reset
  process over multiple canonical initial roots. The bounded subset SHALL
  use the existing complete formula-monitor representation, with null
  accumulator and pending components. FSpec FR-412, FR-331 and the provider
  schema state the same conditional representation. Actual absent monitor,
  accumulator and pending components remain null. The reader SHALL admit
  keys against the checked subject and compare complete canonical octets;
  a model-only key, foreign binding or altered component is not an alias.
- The checker SHALL check Bellman equality for the independently selected
  operator at every live state, target value 1 and non-target terminal
  value 0, and CE-3's positive-value rank progress as well as threshold
  satisfaction. For the unbounded subset it MAY emit checker-verified acyclic height ranks, with
  terminal height 0 and live height one plus the maximum successor height;
  target ranks can be 0. Rank overflow SHALL stop under a named limit.
  Equality alone SHALL NOT discharge the required ranking condition.
  Every-scheduler `AtLeast` selects minimum and `AtMost` selects maximum;
  workload uses its resolved average. Exact evidence in these proof cases
  needs no crossing-bound policy. A case needing an upper-on-minimum or
  lower-on-maximum policy SHALL NOT fabricate or silently omit that policy.
- Identity mismatch SHALL refuse as conflicting identity before product
  enumeration. Objective mismatch SHALL refuse as invalid runtime input
  before acceptance; an internally consistent certificate for another
  target or optimization SHALL never establish this claim. Graph,
  arithmetic, parsing and source admission SHALL obey caller limits and
  `&Cancel`, preserving stopped/cancelled outcomes without truth values.

#### Bounded event-position checking

The bounded subset is a capability extension of the same
`filament.probability-objective/reachability/v1` document contract: its members,
extensional target meaning, optimization, fairness and complete-key transport
do not change. Existing unbounded documents retain their meaning and admission.
No second formula AST, opaque monitor id or public horizon field is introduced.

- The checker SHALL independently construct the model/monitor product using
  `fsl-eval`'s qualified property-automaton translation, initialization and
  transition semantics. It SHALL read position 0 during initialization and
  one subsequent position per observation step, including the inclusive
  position h. At a terminal model state it SHALL apply the existing FR-126
  profile false-extension closure, rather than invent model progress or
  infer acceptance from current predicate truth.
- `fsl-eval` SHALL own a canonical monitor-state key operation alongside its
  existing automaton key ownership and a terminal false-extension operation
  usable by the qualified checker. Those operations SHALL preserve FR-196's
  checked formula/profile/origin/binding context and complete parsed FR-338
  automaton key, including real remaining horizon/debts for running states
  and counter-free absorbing decided verdicts. Analyzer-local `StateId`
  values SHALL NOT become certificate identity; the checker SHALL NOT copy
  analyzer monitor semantics or trust its enumerated product.
- Targets SHALL be exactly the independently rederived accepting decided
  product states. Accepting states have value 1; rejecting decided states
  have value 0; neither is expanded. Bellman equality applies at every
  undecided state over actual model/monitor successors.
- Bounded ranks SHALL agree with the independently rederived remaining
  event-position horizon/debts under FSpec FR-412's finite-horizon rule:
  each undecided state's rank is its actual remaining future positions,
  and each decided state's rank is 0. Every undecided observation successor
  that remains undecided consumes one position. The checker SHALL reject
  a substituted acyclic-model height or altered remaining-horizon rank
  even if Bellman equalities and general positive-value progress hold.
  A wrong bounded rank is `RankBroken` at the first differing full product
  key in canonical order; missing rank coverage remains malformed coverage.
- Only FR-197 `Exact` results can emit this profile's exact document. A
  `Bounds` result SHALL be certified by FR-1042's `lower` and `upper`
  documents, whose `base` is this profile's objective, and
  `PrecisionBudget` SHALL preserve its explicit outcome. An interval SHALL
  NOT be serialized as an exact rational certificate. This admission does
  not establish bounded refutation/witness replay; FR-202 specifies that
  native typed path-set extension.
- `fsl-eval`'s qualified property-automaton translation SHALL translate
  `always[0,h] holds(P)` as it translates `eventually[0,h] holds(P)`, with
  the same canonical monitor-state key and terminal false-extension
  operations, so that the checker and FR-202's replay rebuild it rather
  than copy EN-5's monitor. It SHALL translate a root `holds(P)` with no
  temporal operator under the event-position false-extension profile as
  `eventually[0,0] holds(P)`. Both qualified admission points SHALL admit it
  as the eventually kind at horizon 0: `QualifiedBoundedMonitor::supports`
  and `QualifiedBoundedMonitor::supports_observations`, which EN-5's exact
  admission checks first and FR-202's checked-subject undefined entry also
  uses. Initialization, step, canonical monitor-state key and terminal
  false-extension SHALL behave as for that explicit spelling. The checked
  formula SHALL NOT be rewritten, and no surrogate formula AST is
  introduced. Under any other profile the translation SHALL continue not to
  admit the atom. The reading SHALL be confined to this qualified
  probability path. The other consumers of the shared bounded-shape
  classification SHALL admit and key exactly what they admit and key
  without it: `bounded_shape` (SMT bounded item admission), `closure_shape`
  and FR-338 closure keying (under `on each` and infinite-trace origin), and
  `BoundedTranslation::clause`'s infinite-trace origin admission.

### Closed acyclic state-predicate document profile

For infinite-trace untimed `holds(A) until holds(B)` and `always holds(P)`
over checked state predicates, the document codec SHALL admit a separate
`"filament.probability-objective/state-predicate/v1"` profile. This does not
reinterpret `reachability/v1`. The new objective SHALL contain exactly
`profile`, `event`, `targets`, `failures`, `optimization` and `fairness`.
`event` SHALL be `"until"` or `"always"`; optimization and empty fairness
SHALL retain the closed reachability profile's meanings. All other document
members, canonical byte rules, exact rational representation, complete-key
transport, required ranking, strict decoding, identity checks and caller
controls SHALL retain that profile's contracts. Both key sets SHALL be
strictly ascending complete-key sets, disjoint and independently rederived;
neither SHALL be trusted as a qualitative result supplied by EN-5.

- Admission SHALL require the existing unbounded acyclic model graph apart
  from implicit terminal stutter, every admitted initial state, at most one actual S3
  claim binding, no clocks, rewards or authored fairness, and FR-196's
  existing Markov successor restrictions. Only exact minimum AtLeast,
  maximum AtMost and single-resolved-distribution workload proofs SHALL be
  admitted. A cyclic subject SHALL NOT be encoded as this profile; its
  proof uses the closed cyclic until and always document profiles below.
  Nested temporal, bounded, event-predicate and other
  profile/optimization/kind cases SHALL remain explicitly unsupported.
- The checker SHALL bind the actual checked occurrence, infinite-trace
  profile, formula and S3 binding before evaluating A/B/P through qualified
  state-predicate evaluation. It SHALL independently build the original
  reachable model graph and establish its admission, then build the stopped
  graph reachable from every admitted initial state by expanding only continuation
  states. Values and ranks SHALL cover exactly this stopped graph. Nodes
  occurring only after a success or failure are not certificate states.
- For until, B SHALL take precedence: targets are exactly reached B states;
  failures are exactly reached states satisfying neither A nor B. A state
  satisfying A and not B continues unless terminal. A terminal A-and-not-B
  state SHALL have value 0: its infinite stutter never reaches B. For
  always, failures are exactly reached not-P states; targets are exactly
  reached terminal P states. Every nonterminal P state continues; its
  current truth SHALL NOT establish always. The stopped graph SHALL absorb
  targets and failures, including a failure whose original successor could
  later satisfy B or P. Terminal means no model continuation apart from
  implicit terminal stutter, not a provider's unverified flag.
- Target values SHALL be 1, failure and other terminal values 0. At each
  continuation state the checker SHALL verify exact Bellman equality with
  the independently selected minimum, maximum or resolved workload average.
  This checks the event probability directly; always's minimum is not the
  minimum probability of eventual not-P. If EN-5 uses complement solving,
  it SHALL exchange minimum/maximum and complement each value before
  issuing this direct-event certificate; workload complements its own
  resolved expectation. The checker SHALL solve no equations and reuse no
  EN-5 graph, labels or complement result as trusted evidence.
- Ranks SHALL satisfy CE-3's positive-value progress on the stopped graph;
  acyclic height ranks (absorbing and terminal rank 0) MAY be used. The
  checker SHALL use FR-196's full binding-bearing model-state keys with
  absent monitor, accumulator and pending components null, as ADR-028 PR-6
  specifies. No local monitor handle, surrogate formula AST or synthetic
  terminal model key SHALL be introduced. The fsl-eval qualified bounded
  monitor and false-extension closure are not the semantics of this
  infinite-trace subset; terminal stutter here has the same state predicates
  forever. Actual checked formula/profile/binding context SHALL determine
  every label, including at position 0. This terminal distinction follows
  [FR-126](FR-126-check-a-temporal-clause-over-every-behaviour-of-a-model.md)'s infinite-trace
  terminal rule and ADR-018 DL-6; the until/complement reductions are owned
  by [FR-198](FR-198-decide-unbounded-reachability-and-expected-rewards.md).
- Identity mismatch SHALL refuse before enumeration. A changed event,
  targets, failures or optimization SHALL refuse objective mismatch before
  acceptance. Value, rank and threshold failures SHALL use the existing
  rejection rules and canonical first-failure loci. A different formula
  with extensionally identical derived objective and valid values is not
  required to fail solely because its spelling differs; no invented formula
  identity field is added. Certificate proofs alone are extended here;
  this profile SHALL NOT authorize new FR-202 refutation semantics or
  complete the blocked FSpec FR-413 witness wire. Refutations of until and
  always over a cyclic subject use FR-202's checked-subject subsystem
  entry; they do not widen this proof profile's acyclic admission.

### Closed cyclic DTMC eventual document profile

The codec SHALL admit `"filament.probability-objective/cyclic-dtmc-eventual/v1"`
only for untimed infinite-trace unbounded `eventually holds(P)` over a checked
state predicate. This is a separate closed profile: it SHALL NOT change the
admission, canonical bytes or meaning of any existing profile. Its objective
has exactly `profile`, `targets`, `optimization`, `fairness`; the existing
reachability profile's exact document body, strict canonical decoding,
rational representation, full-key ordering/coverage and identity rules apply.
No policy, component partition, formula AST or additional body field is added.

- Admission SHALL independently enumerate the finite original reachable model
  graph, permitting real cycles, from every admitted initial state, at most one actual
  S3 binding, no clocks, rewards or authored fairness, and FR-196's current
  single-post Markov restrictions. Over every scheduler, every original live
  state SHALL have exactly one semantic enabled distribution; merely finding
  a good policy, equal certified action values or equal action distributions
  SHALL NOT admit residual choices. A workload SHALL be fully resolved by its
  authored semantics to one distribution per live state, with no residual
  scheduler choice. Admission applies even beyond an early target. General
  MDPs, other formulas, multiple bindings and non-exact kinds remain
  explicitly unsupported. Minimum AtLeast, maximum AtMost and either workload
  bound are admitted; optimization is independently derived from the claim.
- The checker SHALL independently read P at position 0 and each reached
  original state using the actual checked occurrence, infinite-trace profile
  and binding, then construct the stopped reachable graph by not expanding
  targets. Targets are exactly its reached P states and have value 1.
  Non-target model terminals have value 0: infinite terminal stutter cannot
  make P true later. For graph analysis only, these terminal boundaries and
  targets are absorbing; no synthetic model/product key is introduced.
- The checker SHALL compute positive-support SCCs and closed bottom SCCs on
  that stopped graph using its own bounded graph algorithms. All states in
  non-target closed bottom SCCs SHALL have value 0, including non-target
  terminals. It SHALL independently derive Prob0 as states with no
  positive-support path to a target and require value 0 there too. It SHALL
  check exact harmonic equality `x(s) = sum(p(s,t) * x(t))` at every other
  non-target live state, with normalized positive semantic edge masses and
  all values in [0,1]. These boundaries remove every recurrent non-target
  degree of freedom; the remaining finite transient system has a unique
  solution. The checker SHALL check equations, not solve them or run value
  iteration, and SHALL trust no producer graph, SCC labels or qualitative set.
- Ranking SHALL cover the same stopped graph as values. Targets and Prob0
  states SHALL have rank 0; every other state SHALL have the independently
  derived shortest positive-support edge distance to any target. This
  satisfies CE-3: each positive non-target state has a positive-valued
  lower-rank successor. It does not require every edge to decrease: a
  self-loop may retain its rank. Acyclic edge-decreasing heights and SCC
  condensation heights SHALL NOT substitute for these distances. Wrong
  distances reject `RankBroken` at the first differing complete key;
  missing/extra coverage uses the existing malformed-coverage check.
- Full keys SHALL use FR-196's authoritative model-key and real binding
  owners through `model_state_product_key`, with actually
  absent monitor, accumulator and pending components null. Model-only keys,
  local ids, invented transport or substituted bindings are not aliases.
  Identity mismatch refuses before enumeration; independently changed target
  or optimization refuses objective mismatch. Wrong values reject
  `InequalityFails`; an unmet exact threshold rejects `ThresholdMissed`.
  Equivalent source changes may still accept if all independently derived
  contracts and equations hold; source spelling is not a new identity field.
- Original/stopped exploration, SCC/reverse reachability, distance queues,
  canonical-key materialization, parsing and exact sums SHALL obey caller
  byte, state, edge, storage, work, scalar/rational and cancellation controls.
  Graph passes SHALL use O(V+E) graph work/storage, with representation bytes
  and exact arithmetic charged separately before allocation/operation;
  rank overflow stops under the actual named limit. Pre-cancellation and
  cancellation during any pass preserve typed nonacceptance without truth
  values. The raw-model-key owner budget prerequisite remains open; this
  profile does not invent an upstream API or establish that prerequisite.
  This proof profile does not define FR-202 refutation handling. FR-202's
  checked-subject entry separately admits the specified untimed eventual,
  always, until, long-run and expected-reward subsystem refutations,
  including over cyclic subjects; this does not widen
  proof-side admission or threshold checks. FSpec FR-413 wire, fairness and
  timed refutation coverage remain outside this profile.

### Closed cyclic MDP eventual document profile

For checked untimed infinite-trace `probability op c [eventually holds(P)]`
claims over every scheduler, the codec SHALL additionally admit
`"filament.probability-objective/cyclic-mdp-eventual/v1"`. This separate proof
profile SHALL retain exactly the reachability objective's `profile`,
`targets`, `optimization` and `fairness` members and the existing exact
`identity`, `objective`, `kind`, `values` and `ranking` document body.
`kind` SHALL be `"exact"`; `fairness` SHALL be empty, and a nonempty checked
fairness set is certified by FR-1041's profile instead. No policy, action
ordinal, action-key transport, qualitative-set field or formula AST is added.

- Admission SHALL require a finite untimed Markov subject, every admitted initial
  state, at most one actual S3 binding and the existing single-post-per-draw
  restrictions. The checker SHALL reconstruct EVERY enabled semantic action
  distribution from the checked subject rather than select a producer
  policy or merge different actions into one workload distribution. Multiple
  choices and real cycles are admitted. Source `Every` AtLeast SHALL select
  `"minimum"`; `Every` AtMost SHALL select `"maximum"`. This profile adds
  no minimum AtMost or maximum AtLeast source mode. Workload, rewards,
  clocks, other temporal forms, pending multi-post choice and refutation
  documents remain outside this profile; fairness is FR-1041's profile and
  interval kinds are FR-1042's, with this profile's objective as base.
- Preserve full original-subject identity, action/draw and Markov admission,
  including beyond an early P, under the actual caller controls. The checker
  SHALL independently evaluate the checked P occurrence and binding while
  traversing the initial graph BEFORE first P, stopping outgoing expansion
  at reached P. Objective targets, values and ranks SHALL cover precisely
  this stopped graph. A state reachable only after P contributes no row;
  query-P evaluation solely after P is not required. Earlier subject
  admission refusals remain authoritative. Full binding-bearing model keys
  SHALL use the existing FR-196 owner, with absent monitor, accumulator,
  fairness context and pending components actually null, not invented ids.
- Every value SHALL be an exact rational in [0,1]. A target SHALL have
  value 1 and a non-target terminal value 0. At each other state s and
  independently rederived action a, compute
  `Q_a(v,s) = sum_t p(s,a,t) * v(t)` with exact nonnegative probabilities
  whose complete action mass is 1. For minimum, check
  `v(s) = min_a Q_a(v,s)`; for maximum, check
  `v(s) = max_a Q_a(v,s)`. A tight action means exact equality
  `Q_a(v,s) = v(s)`, not closeness under a tolerance. All source actions
  SHALL enter these comparisons, including nonselected and tied actions.
- Let Z be the offered zero-valued non-target states. Every target and
  every state in Z SHALL have rank 0; every positive-valued non-target
  state SHALL have positive natural-number rank. Lower-rank successors
  MAY have value 0: the progress boundary is targets UNION Z, not targets
  alone and not positive-valued successors only. A probability-zero edge
  SHALL NOT establish progress or positive-support closure.
- For minimum, EVERY enabled action at EVERY positive-valued non-target
  state SHALL have SOME positive-probability successor of strictly smaller
  rank. Every live state in Z SHALL admit SOME enabled action whose entire
  positive-probability support lies in Z. This zero-support action also
  follows from exact min Bellman equality and nonnegative values, but the
  checker SHALL establish that condition rather than trust an asserted
  `Prob0` label. A false terminal needs no enabled action; its implicit
  stutter remains in Z. No universal progress obligation applies to Z.
- For maximum, EVERY positive-valued non-target state SHALL admit SOME
  TIGHT maximizing action with SOME positive-probability lower-rank
  successor. Progress under a nontight action SHALL NOT satisfy this rule.
  Exact max Bellman equality at a live state in Z forces ALL enabled
  actions to remain in Z; the checker SHALL retain that consequence.
  These ranks certify progress and need not equal producer BFS distances
  or SCC heights. Other edges may retain or increase rank.
- The checker SHALL verify these conditions without solving equations,
  importing producer values/classifications, policy iteration or a policy
  witness. In a finite MDP, minimum progress makes target-or-Z absorption
  almost sure under every policy; choose tight minimizing actions outside
  Z and zero-support actions in Z to realize v. Maximum progress supplies
  a proper tight policy outside Z, realizing v, while Bellman inequalities
  bound every other policy from above, including improper policies. Thus
  both values are exact extrema, not arbitrary Bellman fixed points.
  The required finite progress rankings exist for the genuine optimal
  values; a tie to a waiting self-loop is not an attaining-policy proof.
- Independently check the admitted initial threshold inclusively. Existing
  S3 probability endpoint admission remains unchanged: source thresholds
  0 and 1 are refused, although transported values 0 and 1 are valid.
  Wrong Bellman values or zero-support conditions SHALL reject
  `InequalityFails` at the first failing complete key; wrong boundary or
  progress ranks SHALL reject `RankBroken` there. A valid exact vector
  missing its initial threshold SHALL reject `ThresholdMissed`. Identity
  conflict refuses before enumeration; changed targets, optimization,
  fairness or profile refuses objective mismatch. Malformed/duplicate/
  missing/out-of-order data and foreign-binding or model-only keys retain
  existing typed rule/locus behavior, including `Malformed` at `values` or
  `ranking` for structural coverage errors. No failure or stop yields an
  accepted token or a refutation.
- Original/stopped expansion, all action/draw reconstruction, internal
  raw/current/candidate/post/full keys, exact action sums, zero support,
  progress passes and retained rows SHALL preserve the real caller's byte,
  state/edge, representation/arithmetic and cumulative work/storage limits
  and actual cancellation cause. Undefined P or source evaluation SHALL
  retain typed nonacceptance rather than false, zero or a missing action.
  Existing profiles retain their bytes, admission and verdicts; an
  eligible existing acyclic or cyclic DTMC producer SHALL retain its
  existing profile preference. No completed runtime, full
  repository/all-expansion FR-201-AC-30 assurance or shared
  FR-413 witness transport is claimed by this specification.

### Closed cyclic until and always document profiles

For checked untimed infinite-trace unbounded `holds(A) until holds(B)` and
`always holds(P)` claims over checked state predicates whose original
reachable graph has a cycle apart from implicit terminal stutter, the codec
SHALL admit two separate closed proof profiles,
`"filament.probability-objective/cyclic-dtmc-state-predicate/v1"` and
`"filament.probability-objective/cyclic-mdp-state-predicate/v1"`. They SHALL
NOT change the admission, canonical bytes or meaning of any existing
profile, and an acyclic subject SHALL keep the acyclic state-predicate
profile. The objective SHALL contain exactly `profile`, `event`, `targets`,
`optimization` and `fairness`; `event` SHALL be `"until"` or `"always"` and
`fairness` SHALL be the empty array. The document body SHALL be the existing
exact `identity`, `objective`, `kind`, `values` and `ranking` body with
`kind` `"exact"`, under the reachability profile's canonical bytes, strict
decoding, rational representation, full-key ordering and coverage, and
identity rules. No policy, component partition, bound-side member, formula
AST or additional body field is added.

- Admission. Both profiles SHALL require a finite untimed original
  reachable model graph, permitting real cycles, from every admitted initial state, at
  most one actual S3 binding, no clocks, rewards or authored fairness, and
  FR-196's single-post Markov restrictions, as the cyclic DTMC and MDP
  eventual profiles require. The DTMC profile SHALL additionally require, as
  the cyclic DTMC eventual profile does, exactly one semantic enabled
  distribution per original live state under every scheduler, or a workload
  fully resolved by its authored semantics to one distribution per live
  state. The MDP profile SHALL admit every-scheduler subjects, including
  multiple enabled choices, reconstructing every enabled semantic action as
  the cyclic MDP eventual profile does; it admits no workload. Those profiles'
  optimization rules SHALL NOT apply: the Violated quantity bullet below
  selects optimization. Admission SHALL cover the
  whole original reachable graph, including states beyond a decided state.
  An eligible DTMC producer SHALL retain the DTMC profile. Fairness, clocks,
  rewards, nested temporal, bounded and event-predicate forms, multiple
  bindings, an unresolved workload and non-exact kinds SHALL
  remain explicitly unsupported by these profiles rather than be encoded as
  them.
- Decided states. The checker SHALL read A, B or P at position 0 and at
  each reached state with the actual checked occurrence, infinite-trace
  profile and binding, and SHALL decide states exactly as
  [FR-202](FR-202-replay-a-probabilistic-witness.md)'s checked-subject
  event-avoidance check decides them for always and until (Checked-subject
  long-run, reward and event-avoidance subsystem entry), including its
  treatment of a genuine model terminal. It SHALL build, with its own
  bounded graph algorithms, the classification graph reachable from the
  initial state that absorbs every decided state and expands every other
  state over its rebuilt actions.
- Component classification. The checker SHALL derive the maximal end
  components of the classification graph; under one distribution per live
  state these are its bottom strongly connected components, and a decided
  state is its own absorbing component. It SHALL classify each component as
  FR-202's event-avoidance check classifies a bottom component, so a
  component with no decided state rejects for until and accepts for always.
  A producer-supplied component set, classification or target set SHALL NOT
  be evidence.
- Violated quantity. Values SHALL be FR-202's violated quantity for the
  claim's bound side (Checked-subject long-run, reward and event-avoidance
  subsystem entry), not the claim's probability; the union whose reaching
  probability it is, is here called the violating union. Under every
  scheduler, `optimization` SHALL be `"maximum"` for either bound side,
  including in the DTMC profile, because a `>= θ` claim's minimum is one
  minus the maximum violated quantity and a `<= θ` claim's maximum is the
  maximum violated quantity: almost every path of a finite process
  eventually remains in one end component, and a scheduler that reaches a
  component can remain in it. Under a workload, `optimization` SHALL be
  `"workload"`. The checker SHALL derive optimization from the checked
  claim.
- Certificate graph and targets. The certificate graph is the
  classification graph with its violating-union states not expanded.
  `targets` SHALL be exactly the violating-union states that graph reaches,
  and values and ranks SHALL cover exactly that graph; a state reachable
  only through the violating union contributes no row. The checker SHALL
  compare `targets` with its own derived set before it checks any value or
  rank row; a difference SHALL refuse objective mismatch without
  acceptance.
- Value and rank conditions. Over the certificate graph, with `targets` in
  place of reached P states, the DTMC profile SHALL apply the cyclic DTMC
  eventual profile's target, terminal, Prob0, non-target bottom-component,
  harmonic-equality and shortest-distance rank conditions, and the MDP
  profile SHALL apply the cyclic MDP eventual profile's maximum conditions:
  maximum Bellman equality over every reconstructed action, its zero-valued
  boundary Z, rank 0 on targets and Z, tight-action lower-rank progress and
  all-action closure of Z. In both profiles a decided state outside the
  violating union reaches no union state, so these conditions force its
  value and rank to 0; in the DTMC profile they force the same for every
  bottom component outside the union. In the MDP profile a state of an end
  component outside the union can have a positive value and rank when some
  action leaves the component toward the union.
- Threshold. With `v` the checked initial value, the checker SHALL accept a
  `>= θ` claim exactly when `v <= 1 − θ` and a `<= θ` claim exactly when
  `v <= θ`, inclusive as in the other proof profiles, and SHALL otherwise
  reject `ThresholdMissed` at the initial state. These are the inclusive
  complements of FR-202's strict refutation comparisons, so an exact value
  is proved or refuted on exactly one side. Existing S3 endpoint admission
  is unchanged: source thresholds 0 and 1 are refused.
- Rejections. Wrong values SHALL reject `InequalityFails` and wrong ranks
  `RankBroken`, each at the first failing complete key in canonical order;
  structural coverage errors SHALL reject `Malformed` at `values` or
  `ranking`. Identity conflict SHALL refuse before enumeration, and a
  changed event, targets, optimization, fairness or profile SHALL refuse
  objective mismatch. Source spelling is not an identity field.
- Emission. When `options.exact_probability_evidence` explicitly opts in,
  EN-5 SHALL certify each `proved` claim in these admitted shapes with the
  profile's exact document, converting its own solution to
  the violated quantity (for example, one minus the claim value under
  `>= θ`). It SHALL NOT settle such a claim `unsupported` because of the
  cycle. A `Bounds` result for these forms SHALL NOT be serialized as an
  exact document; this profile does not establish FR-1042 `base` admission
  for these objectives, and EN-5 SHALL move to its exact method before it
  emits a proof. When the exact solve for one of these claims passes
  `max_rational_bits`
  ([FR-198](FR-198-decide-unbounded-reachability-and-expected-rewards.md),
  "Rational budget"), as it does when the exact violated quantity is past it,
  EN-5 SHALL settle the item as
  [FR-1042](FR-1042-certify-value-bounds-with-lower-and-upper-certificates.md)
  (Bases) settles a long-run value that exceeds that setting, with no
  certificate and no truth value.
- Original, classification and certificate graph construction, end-component
  and bottom-component decomposition, reverse reachability, distance and
  progress passes, predicate evaluation, full-key materialization, parsing
  and exact sums SHALL obey the caller controls, typed stops and
  cancellation of the cyclic DTMC and MDP eventual profiles, preserving
  nonacceptance without truth values. These proof profiles do not define
  FR-202 refutation handling, fair until or always certificates or the
  FSpec FR-413 wire.

### General checking conditions

- Digital timed certificate objectives SHALL select ADR-028 §13a from the
  checked subject/claim, independently of the authored fairness vector.
  The checker SHALL rederive the original digital continuation graph,
  observation edges, observation-admissible components and R, target-avoiding
  admissible components, and pretarget positive-reward waiting components
  with admissible exits. A finite upper maximum bound SHALL fail if a
  checked positive waiting component makes the supremum +infinity.
  Existing qualitative +infinity states need no fabricated finite Rational
  row; their proof is graph-recomputed, never an asserted delay-forever
  attaining scheduler. These graph checks use checker-owned algorithms and
  actual budgets; they are not equation-solving/iteration.
- Policy entries SHALL be FR-202's closed WitnessEntry. Randomized entries
  use distinct enabled choices and positive reduced exact probabilities
  summing to1. The checker SHALL apply their actual weighted one-step
  operator and check every reachable recurrent induced-chain component for
  observation progress and the actual fairness set. Goal absorption cannot
  bypass checking an admissible continuation on the original subject.
  Missing choice, wrong mode, or a scheduled-identity alias for IdleObserve
  is rejected rather than projected from action None.
- For exact-only timed Reach/elapsed, goals are observation edges and the
  operator uses terminal continuation1/0 respectively, V(post-key)
  otherwise; pure delay does not read the predicate. The initial observed
  goal terminates before reward. A public post-key shared by delay and
  observation does not become a synthetic goal-state key. For finite
  expected elapsed, the Lower/Exact properness condition is a positive
  probability lower-rank successor **or goal observation edge of terminal
  rank0**, even when the target value is0. Every reachable pretarget
  recurrent component under the evidence policy must have such an exit.
  Upper/Exact value and rank coverage for this edge-goal objective is every
  reachable as-yet-unhit state, with no value row required for a post-goal
  visit or internal sink; every non-goal successor still requires its actual
  row. The original post-goal continuation remains fully covered by the
  checked admissibility policy, not a missing-value/default action.
  This replaces the positive-value successor proviso below only for this
  expected-reward use; Reach retains its original proviso.

- The checker has one set of conditions and two ways to obtain its subject.
  The wire form above recompiles the package a `ReplayRequestWire` names. The
  checked-subject form,
  `check_claim_exact_reachability(system, claims, item, certificate,
  max_states, max_edges)` for the reachability objective and its counterparts
  for the other objectives, takes the `ModelSystem` admitted over a
  `CheckedPackage` and its `claims`, binds the claim by the item's node, and
  re-enumerates the product through that system with the checker's own graph
  code and no `fsl-analyze` code; it decodes no wire and recompiles nothing,
  as FR-193's replay over a checked package does. S4 emits a package with
  random parameters, workloads, rewards and delays (FR-185, FR-740), so the
  wire form applies to every EN-5 item, and `analyze` (FR-281) may run either
  form over the package it holds. Both forms apply every condition of this requirement
  (fairness end components, `LongRun` components, `Lower` ranking, `Upper`,
  `Exact`, quantile tight actions and expected-reward properness), the
  rejection table and the budgets; they differ only in how the subject is
  obtained.
- The checker SHALL refuse a certificate whose identity differs from the
  item's.
- It SHALL decode `wire` through FR-098's canonical `ByteProvision` and
  recompile path, passing `replay_limits` to `decode_replay_request` so the
  encoded request is bounded by `replay.input_bytes` before provision access;
  it SHALL re-admit `subject` and re-enumerate the product through
  `ModelSystem` and the monitor, using
  `fsl-eval`'s property-automaton translation and enabledness (ADR-018
  LA-5) and its own product enumeration and graph algorithms, and no
  `fsl-analyze` code. It SHALL NOT accept or reuse an EN-5 solver product as
  trusted replay data: every
  reachable product state for an `Upper`, `Exact` or `LongRun` certificate,
  and the states the certificate names and their successors for a `Lower`
  one, an unexplored successor counting as value 0, or as the objective's
  least payoff where that is negative (`−q` for ADR-028 XF-2's shifted
  reward), so that an unnamed state never raises a lower bound.
- It SHALL recompute the decided states, `Prob0` and `Prob1`, and components
  with its own graph code. When the objective has a fairness set, it SHALL
  derive the maximal fair end components using FR-200's refinement before
  applying FSpec FR-412's certificate conditions.
- It SHALL apply FSpec FR-412's exact-rational conditions and threshold-side
  rule, and FSpec FR-331's rejection vocabulary. It SHALL accept when the
  conditions hold and the initial state's value is on the claim's side of the
  threshold, and report the side; otherwise it SHALL reject with the rule and
  locus the table above gives the first failing condition and state in
  canonical order. FSL's internal rule and locus variants map to the published
  forms as the table above specifies. It SHALL check the `Malformed` members
  before any re-enumeration.
- For a `quantile q of M >= c` claim over every scheduler, proved by an
  `Upper` certificate `y` for `max E[Y]`, `Y = [activated] · ([M < c] − q)`
  (ADR-028 XF-2, CE-4): when `y(s0) < 0` the checker SHALL accept with side
  `AtLeast`. When `y(s0) = 0`, it SHALL compute the tight actions, those
  with `Q_y(s, a) = y(s)` in exact rationals, and search the product graph
  from the initial state using tight actions only; it SHALL accept when no
  activated state is reachable, and otherwise reject, naming the first
  activated state reached breadth-first from the initial state, each layer in
  canonical order.
- A checker run stopped by a budget SHALL return `Stopped` naming it.

### Instancing outcomes

- Every checker entry SHALL derive FR-125's instancing outcomes, in
  FR-125's order, from the checked subject and claim by its own code, never
  from an engine result. For `NoInitialState` and `NoInstance` it SHALL
  return that member: `CertificateCheck` from the wire form and
  `ExactProbabilityCertificateCheck`, which has the same two members, from
  the checked-subject and document forms. Neither is an acceptance, a
  rejection or a refusal. `RequiresBound` and `conflicting-identity` are
  refusals of the entry.
- The checker SHALL first read the certificate and compare its identity, and
  those refusals take precedence: malformed, noncanonical or incomplete
  bytes, an identity mismatch, a byte limit and cancellation are reported as
  they are for any subject. It SHALL decide the instancing outcomes next,
  before it admits the claim's form, compares the certificate's
  objective or kind with the claim, or enumerates a product.
- These outcomes apply to every document profile. When no universe is
  missing, a subject with an empty `initial` list gives `NoInitialState`,
  and one with an initial state and no admitted `over` or `on each` instance
  gives `NoInstance`: direct claim binding and the checker return it and the
  direct EN-5 item settles `inconclusive`, `no-instance`, never
  `UnsupportedBinding` or unsupported, with no certificate, counterexample
  or invented binding or evidence. A profile's admission of one initial
  state and at most one binding applies only to a subject with neither
  outcome.
- `fsl-probability-check` SHALL write `status` `no-initial-state` or
  `no-instance` for them, never `accepted` or `rejected`.

### Conditional certificates

A proof of a conditioned reading (FR-196 "Conditioned readings": an `on each`
instance, or a quantile under a workload) SHALL carry a `Conditional`
certificate in the general form, written in FSpec FR-412's `conditional`
spelling. A workload quantile whose values exceed `max_rational_bits`
is the exception: its FR-1043 `shifted` payoff is certified by FR-1042's
`lower` and `upper` documents instead, because under a workload that leaves
no choice `E[[act] · ([M <= c] − q)] = Pr(act) · (ratio − q)` has the sign of
`ratio − q`; for the `>= c` form an upper value of 0 proves the claim only
when the checker finds no activating state reachable. A quantile over every scheduler keeps its ADR-028 XF-2
shifted-reward certificate of "General checking conditions": an `Upper`
certificate for `max E[Y]` for the `>=` form, and a `Lower` or `Exact`
certificate for `min E[X] >= 0` for the `<=` form. The checker SHALL
rebuild the product with its `instance` and `activation` members, the first
activating states, the states from which they are reachable and the reset
process, by its own graph code, and read none of them from the certificate.

- `Ratio`, only under a workload that leaves no choice (objective
  `workload`): `numerator` and `denominator` are `Exact` certificates over
  that one Markov chain, for the form's value with every never-activating
  path valued 0 and for the reachability of the first activating states.
  The checker SHALL check each by this requirement's conditions and compare,
  at each initial key, the numerator's value over the denominator's with
  the threshold. At an initial key where the denominator is 0, the checker
  SHALL confirm by its own reachability search that no first activating
  state is reachable and treat that instance as vacuous only when at least
  one other initial key has reachable activation; when no initial key has
  reachable activation, it SHALL reject the numeric `Ratio` certificate
  `InequalityFails` at the first initial complete product key in canonical
  order, settling `inconclusive`, `CertificateRejected{rule, at}`, and the
  claim SHALL be certified only through an accepted `Vacuous` conditional
  certificate with value-free `Exhaustive` basis under
  [FR-203](FR-203-bound-an-exact-run-and-settle-its-verdict.md). A `Ratio` certificate
  offered under every scheduler or under `workload-minimum` or
  `workload-maximum` is rejected `Malformed` at `mode`, since the optimum of
  a ratio is not the ratio of two optima.
- `Optimum`, under every scheduler and under `workload-minimum` or
  `workload-maximum`: `post` is an `Exact` certificate of the form's
  optimal value from every first activating state, over the product read
  from activation on, with the claim's optimization. `reset` is checked over
  the reset process the checker rebuilt (FR-196), whose terminal copies take
  `post`'s values at their keys and carry no rows of their own; `reset`
  names only waiting states. The checker SHALL check `reset` by FR-196's
  proper-optimum conditions and not by the qualitative-collapse conditions
  of `Exact`: it computes no `Prob0` or `Prob1` set in the reset process.
  - Its `values` SHALL satisfy, at every waiting state and under every
    action including `Reset`, `x <= F(x)` for a minimum or `F(y) <= y` for a
    maximum.
  - Its `policy` SHALL give one FR-202 `WitnessEntry` per waiting state, a
    `Choice` of a `ProductAction` or `Reset`, with `x = F_policy(x)` there.
    Without a fairness set a deterministic memoryless proper policy
    attains the optimum, so a `Randomized` entry SHALL be rejected
    `Malformed` at `policy`. With a fairness set the attaining fair policy
    may have to mix its choices inside a fair end component, so a
    `Randomized` entry is admitted, and the checker applies its weighted
    operator.
  - Its `ranking` SHALL give every waiting state a successor of positive
    probability under the policy with a smaller rank, terminal copies having
    rank 0, so the policy is proper.
  - `values`, `policy` and `ranking` SHALL each cover exactly the waiting
    states the checker rebuilt as reachable from the initial keys, one row
    each. The rule that an unexplored or unnamed successor counts as value 0
    does not apply to `reset`: a missing row would let a maximum ignore a
    successor of high value. A missing, extra or duplicate row SHALL be
    rejected `Malformed` at `values`, `policy` or `ranking`, before any
    arithmetic, because coverage is a shape fault and not one state's
    value.
  The checker SHALL compare `reset`'s value at each initial key from which
  a first activating state is reachable with the threshold, and confirm
  every other initial key vacuous by its own reachability search. With a
  fairness set, only fair policies are proper, checked by FR-200's
  fair-end-component condition on the policy's chain.
- `Vacuous`, for a reading whose every instance is vacuous: the checker
  SHALL accept it exactly when its own reachability search finds no first
  activating state reachable from any initial key (with a fairness set,
  none from which a fair continuation exists), with no value read.
- A `Conditional` certificate settles the bound on either side, as `Exact`
  does; a `Vacuous` one settles it on the side of a proof.
- A rejection in a part names that part. The `ProbabilisticProductState`
  locus carries `part`, one of `numerator`, `denominator`, `post` and
  `reset`, which FSpec FR-331 writes as `{product_key, part}`. Parts are
  checked in the order `numerator`, `denominator`, or `post`, `reset`, and
  the first failing part is reported.

### Closed on-each reachability conditional profile

For a checked `probabilistic` claim whose activation is `on each (x: T)`
(FR-875), whose form is untimed unbounded `eventually` reachability in the
infinite-trace profile, with no authored fairness, no clocks and no reward,
whose continuation graphs are acyclic apart from implicit terminal stutter
(the restriction of the `reachability/v1` unbounded subset), the codec SHALL
admit the `Conditional` `Ratio` certificate under a workload that leaves no
choice and the `Conditional` `Optimum` certificate under every scheduler,
using the reset construction of FR-196. Both are documents of the separate
`"filament.probability-objective/on-each-reachability/v1"` objective. Every
other on-each form is not admitted by this profile: no
`on-each-reachability/v1` document SHALL be written or accepted for it, and
it SHALL NOT be encoded as this profile.

- The objective SHALL have exactly `profile` and `optimization`; `profile`
  SHALL be the identifier above and `optimization` SHALL be `"workload"` for
  `Ratio`, `"minimum"` for the every-scheduler `>=` `Optimum`, and `"maximum"`
  for the every-scheduler `<=` `Optimum`. It
  carries no `targets` and no `fairness`: the checker SHALL rederive the
  targets and the activation guard from the checked claim.
- An `Optimum` document SHALL have the `post` and `reset` parts and checking
  conditions of "Conditional certificates", rederived for each instance.
  The checker SHALL independently prove which initial instance roots cannot
  activate and exclude those pure-vacuous roots from numerical and reset
  rows. Every node reachable from any activating root remains mandatory,
  including waiting nodes on branches that do not activate.
  The numerator/denominator conditions below apply to `Ratio` documents.
- A `Ratio` document SHALL have exactly `identity`, `objective`, `kind` and
  `conditional`, with `kind` equal to `"conditional"` and `conditional` an
  object of exactly `mode` `"ratio"`, `numerator` and `denominator`. A
  `Vacuous` document of this profile SHALL have exactly `identity`, the same
  `objective`, `kind` equal to `"conditional"`, `values` equal to the empty
  array and `conditional` equal to `{mode: "vacuous"}`; it carries no parts.
  Identity, canonical RFC 8785 bytes, reader rejections and key transport
  are those of the closed reachability document profile above.
- `numerator` and `denominator` SHALL each be a full `Exact` document, with
  exactly `identity`, `objective`, `kind` equal to `"exact"`, `values` and
  `ranking`, as FSpec FR-412 requires of a part; a part of another kind or an
  `Exact` part without `ranking` SHALL be rejected `Malformed`. A part's
  `identity` and `objective` SHALL equal the enclosing document's. The
  `numerator` part's targets are the activated states at the claim's target
  and its value is the form's value with every never-activating path valued
  0; the `denominator` part's targets are the first activating states. The
  checker SHALL rederive both target sets and SHALL NOT read them from the
  certificate.
- The checker SHALL rebuild, for every instance of `T` in the checked start
  snapshots (in product with any `over` instance, FR-875 "Instances"), the
  model graph from each initial state, each product key carrying FR-196's
  `instance` and `activation` members, so a state before the guard first
  holds and the same model state after it have distinct keys. `values` and
  `ranking` of each part SHALL cover exactly the rebuilt reachable keys of all
  instances, one row each, strictly ascending by decoded complete key octets;
  a missing, extra, duplicate or out-of-order row SHALL be rejected
  `Malformed` at `CertificateMember` naming that part (`numerator` or
  `denominator`), before any arithmetic. This decode-time rule is the reader
  rejection the profile imports from the closed reachability document profile,
  with its locus the part, and no other rule applies to such a row.
- The checker SHALL check each part by the `Exact` conditions of "General
  checking conditions": Bellman equality at every live state, target value
  1 and non-target terminal value 0, and CE-3's positive-value rank progress.
  Equality alone SHALL NOT discharge the rank condition: on a cycle a waiting
  self-loop valued 1 satisfies equality without reaching its target, so a part
  whose ranks fail the progress condition SHALL be rejected `RankBroken` or
  `RankMissing` when a rank is absent. The ranks SHALL satisfy CE-3 progress; the
  checker-verified acyclic height ranks (terminal 0, live one plus the maximum
  successor height) are one valid ranking and are not required. A part that fails a condition SHALL be rejected
  with the rule of that condition at the first failing key in canonical
  order, with `part` naming `numerator` or `denominator`; `numerator` is
  checked first.
- At each initial key from which a first activating state is reachable, the
  numerator's value over the denominator's SHALL be compared with the
  threshold; the checker SHALL reject `ThresholdMissed` at the first such
  initial complete product key, in canonical order of the complete key's
  octets, whose ratio misses the threshold, with no `part`, because the
  comparison is a condition on the ratio and not on a part. That order need
  not equal FR-875's key order of instances, which orders the counterexample
  FR-875 names. An initial key whose denominator is 0 SHALL be confirmed
  vacuous by the checker's own reachability search, and that instance SHALL
  hold vacuously.
- When every instance is vacuous, the claim SHALL be certified only by an
  accepted `Vacuous` document of this profile, and a `Ratio` document of this
  profile SHALL be rejected `InequalityFails` at the first initial complete
  product key in canonical order, as "Conditional certificates" states. A
  `Vacuous` document of this profile offered where a first activating state is
  reachable SHALL be rejected `InequalityFails` at the first initial complete
  product key, in canonical order, from which a first activating state is
  reachable, with no `part`. The
  checks run in the order shape and coverage (`Malformed`), then the parts,
  then vacuity, then the threshold.
- A `Ratio` document of this profile offered under every scheduler or under
  `workload-minimum` or `workload-maximum` SHALL be rejected `Malformed` at
  `mode`, as "Conditional certificates" states.

### Verdict path

- FSL's settlement map in `fsl-replay` SHALL run the checker on the supplied request certificate when checking is selected. `Accepted` settles a mathematical proof `Certified`; with checking omitted, that proof is `Uncertified`. `Rejected` SHALL settle `inconclusive`, `CertificateRejected`; `Stopped` SHALL settle V-7;
  `NoInitialState` and `NoInstance` SHALL settle `inconclusive` with the
  cause `no-initial-state` or `no-instance`.
- Ordinary evaluation SHALL establish the exact value or bounds, verdict and
  finding before settlement. The establishing checks include the original
  initial bindings, objective and direction, inequalities, progress and
  strategy where applicable. When those checks currently use the certificate
  validator, they SHALL still complete before settlement. Ordinary evaluation
  SHALL settle `uncertified` and omit independent evidence.
- The checker's arithmetic and graph algorithms SHALL be code separate from
  EN-5's iterative and linear-algebra methods.

### Closed acyclic expected-reward document profile

For checked `ProbForm::ExpectedReward` source claims `expected accumulate R
until holds(B) op c` in the untimed infinite-trace profile, the codec SHALL
admit the separate `"filament.probability-objective/expected-reward/v1"`
objective. It SHALL have exactly `profile`, `targets`, `reward`,
`unit`, `optimization` and `fairness`. `reward` SHALL use FR-196's existing
`[model_node,identifier]` identity: the actual declaring model NodeId and
checked reward Identifier R. `unit` SHALL use FR-196's actual descriptor:
null for plain numeric, `["declared",unit_key]` or
`["compound",unit_form]` for the admitted UnitId. The checker SHALL compare
both against the checked claim and its normalized comparison unit. Targets are the independently
rederived complete-key set where B holds in the stopped graph. Optimization
and empty fairness retain their existing meanings. This profile SHALL NOT
change the bytes or interpretation of either existing probability profile.

- Admission SHALL cover every admitted initial state, at most one actual S3 binding,
  no clocks or authored fairness, the existing Markov successor restrictions
  with one post-state per draw, and an acyclic original reachable graph
  apart from implicit terminal stutter. Establish original-graph acyclicity
  before stopping at targets, so a cycle hidden beyond B is unsupported.
  For a claim-side FR-1042 `lower`, these acyclicity and terminal conditions
  SHALL instead apply only to the independently reconstructed named-state
  scope above: only a named state is expanded and tested for being a
  non-target terminal. Targets SHALL be exactly those derived in this scope,
  and `max_states` SHALL count named value rows, independently of whether
  the caller could enumerate the whole product. Unnamed successors consume
  edge and storage budgets and contribute value 0. A continuation past that
  boundary cannot invalidate this lower bound: nonreachability has value
  positive infinity. Exact, upper and counterpart documents retain the
  original whole-graph admission conditions.
  Every reachable original terminal SHALL satisfy B. A non-target terminal,
  even with zero reward, SHALL make this finite-only profile unsupported:
  FR-198 assigns positive infinity to nonreachability, rather than the
  finite cost of a failed prefix. No infinity is encoded as a rational.
- The source contract is the actual named checked Reward expression over
  operation parameters, returning integer or quantity, not a Steps/Time enum
  or an invented expected-elapsed form. The checker SHALL resolve R under
  the checked model and rederive every step reward through qualified
  transition/draw evaluation. An operation without that reward contributes
  zero. Every reachable step reward SHALL be defined, finite and
  nonnegative; violations preserve the source refusal or explicit unsupported
  outcome without accepted evidence. The bound and costs SHALL use the
  checked claim's normalized comparison unit and existing exact conversion
  graph. FR-196 owns the actual UnitId descriptor (null for plain numeric;
  declared or compound identity for quantities); no display-name alias or second unit algebra is introduced.
- Values and ranking SHALL cover exactly the independently rebuilt stopped
  graph: expand only states where B is false. A target, including the
  initial state, has value zero before any outgoing cost is charged. At
  each continuation state s check `V(s) = opt_a sum_e p(e) *
  (r_R(e) + V(to(e)))` over the actual semantic choices and their draws;
  workload uses its single resolved distribution. This includes the cost
  of entering B, and excludes every cost after B. Costs, probabilities and
  action grouping SHALL be independently rederived, not read from solver
  values, labels or a trusted objective table. Full FR-187 ScheduledIdentity
  operation/receiver/non-random arguments and actual typed draws determine
  actions and edges; local offsets, action ordinals and model-only key
  aliases SHALL NOT substitute for them. No action/edge transport or formula
  AST is added to the certificate.
- The acyclic profile's minimum and maximum objectives SHALL retain every
  actual scheduler choice. One successor per draw SHALL NOT be interpreted
  as one choice per state. The cyclic-DTMC exact-value check's single-choice
  guard SHALL NOT reject an independently admitted acyclic minimum or maximum
  document. Its exact all-row Bellman equalities, independently rederived
  complete height ranking, initial threshold and retained document remain
  required; this is not a bound-only or initial-value-only check.
- Admit exact minimum AtLeast and maximum AtMost proofs, and either bound
  under a resolved workload; evaluate equality inclusively. Values SHALL
  be nonnegative exact rationals with no upper bound of 1. Retain the exact
  document's existing strict canonical JSON, rational, complete binding-bearing
  key, coverage, identity, ranking and threshold rules. Use full model keys
  with absent monitor/accumulator/pending null. Check acyclic height ranks
  exactly: target/terminal zero, each continuation one plus the maximum
  stopped-successor height. Thus zero-cost continuation is also checked;
  probability-target value 1 and probability range checks do not apply.
- Identity conflict SHALL refuse before enumeration. Wrong target, reward
  or optimization SHALL refuse as objective mismatch. A wrong value or rank
  SHALL reject at the first full key in canonical order under the existing
  inequality/rank rules; an otherwise valid document missing the requested
  threshold SHALL reject ThresholdMissed. Parsing, original/stopped graph
  expansion, expression evaluation, unit conversion and rational arithmetic
  SHALL obey caller byte/state/edge/arithmetic limits and cancellation;
  full key, rank and value representations are admitted under their named
  owner bounds before allocation. No solver,
  equation solving, iteration or provider dependency is allowed in checking.
  Cyclic, fair, long-run, timed, multi-post and interval proof documents
  remain outside this profile. Expected-reward refutations use the separate
  FR-202 subsystem counterexample role; they do not admit a proof document
  here or change the inclusive proof threshold.

### Closed cyclic DTMC expected-reward document profile

For checked `expected accumulate R until holds(B) op c` claims under a
fully resolved workload, the codec SHALL additionally admit
`"filament.probability-objective/dtmc-expected-reward/v1"`. This
proof profile SHALL retain exactly the acyclic reward objective's
`profile`, `targets`, `reward`, `unit`, `optimization` and `fairness`
members; `fairness` SHALL be empty. A single workload uses `"workload"`;
the independently rederived minimum or maximum over multiple admitted roots
SHALL retain its existing objective, including the mixed finite and
positive-infinite form required by FSpec FR-412-AC-45. The
document SHALL retain the existing exact `identity`, `objective`, `kind`,
`values` and `ranking` members, with kind `"exact"`. No policy, component,
action transport, second reward expression or new unit algebra is added.

- Admission SHALL require an untimed finite DTMC subject, the complete
  admitted initial-state and S3-binding coverage, a fully resolved workload
  or independently verified single-distribution original graph, and the
  existing one-post-state-per-draw Markov restrictions. General MDP or
  nondeterministic every-scheduler, authored fairness, timed, multi-post, interval and
  refutation documents remain outside this proof profile. Expected-reward
  refutations, including an infinite true expectation against a finite upper
  claim bound, use FR-202's separate subsystem counterexample role and do not
  serialize an infinite numeric result. An exact minimum or maximum over
  several admitted roots MAY carry the existing positive-infinity value
  markers required by FSpec FR-412-AC-45; these are not finite rationals or
  an acceptance of a finite upper bound on an infinite maximum. Preserve full
  original-subject validity, identity and Markov/workload admission; this
  profile SHALL NOT inherit the acyclic reward profile's original-DAG or
  all-original-terminals-are-B restrictions. Original graph admission and
  its caller budgets are not waived by an early B. Existing model-admission
  refusals, including FR-187's negative-reward refusal, SHALL retain their
  actual cause before profile evaluation; post-admission unsupported or
  undefined evaluation SHALL retain typed nonacceptance, not reward zero.
  For FSpec FR-412-AC-45's minimum or maximum, an authored every-scheduler
  claim with no workload SHALL be admitted as a DTMC only after the actual
  checked original graph has at most one probability distribution at every
  state. The original probabilities SHALL be retained; no workload, action
  weights or default distribution may be synthesized. A state with multiple
  choices SHALL retain `Unsupported` for this profile, including a state
  reachable only after B. Producer and checker SHALL each perform their own
  original-graph admission under their original caller controls before using
  this profile; a selected discriminator or a constructor grants no admission.
- The checker SHALL independently rebuild the graph reachable from the
  admitted initial state BEFORE the first B, evaluating B on that stopped
  traversal. A reached B SHALL absorb, with V zero and rank zero, without
  expanding its outgoing steps for the claim. A state reachable only after
  B SHALL have no value/rank row or contribution to the accumulated reward;
  a post-B cycle alone SHALL NOT invalidate this profile. Objective targets
  SHALL be exactly the B keys in this stopped graph. Query-expression
  evaluation solely after B is not required; earlier original-subject
  admission refusals remain authoritative.
- `reward` and `unit` SHALL use the acyclic profile's actual checked
  FR-196 model/reward identity, selected comparison unit, exact conversion
  graph and null/declared/compound UnitId descriptor. Independently
  evaluate every relevant semantic transition and typed draw BEFORE
  coalescing, preserving operation/receiver/non-random-argument identity.
  Missing R contributes zero; admitted costs are defined, finite and
  nonnegative integers or quantities. At every non-B state s with a finite value
  row check `V(s) = sum_e p(e) * (r_R(e) + V(to(e)))`, where p is the state's
  one probability distribution: the workload distribution, or, for a claim
  with no workload, the single distribution of the checked original graph.
  A state with a positive-infinity marker has no Bellman equation; its
  marker is checked independently, and a finite row has no positive-probability
  successor that carries a marker. Include the cost on the step entering B exactly
  once, and no cost on a step leaving B. Finite values SHALL be nonnegative
  exact rationals without an upper bound of 1; they are expressed in the
  checked comparison unit, not probabilities.
- Finite value rows and independently checked positive-infinity markers
  SHALL together cover exactly the stopped graph, without overlap. Natural-number
  ranks SHALL retain the existing graph-wide coverage in canonical complete-key
  order. Every finite-valued non-B state SHALL have
  positive rank and SOME independently rederived positive-probability edge
  to a finite-valued successor of strictly smaller rank. This applies EVEN when its value and every
  step reward are zero. It does not require a positive successor VALUE,
  and it does not require every edge to decrease: retry self-loops and
  other cyclic edges may retain or increase rank. These are properness
  ranks, not exact acyclic heights. The checker SHALL verify this condition
  rather than trust producer `Prob1` labels or reuse the generic rank
  exemptions for reward or zero-value states. Independently established
  positive-infinite states do not need a finite properness witness; their
  markers do not exempt any finite-valued state from progress checking.
- On the finite-valued region of a finite DTMC, the rank condition excludes every closed non-B class:
  a minimum-rank member of such a class would have a positive edge leaving
  it to a lower rank. Thus B is reached almost surely, expected hitting
  time and finite admitted reward are finite, and reward Bellman equality
  has a unique finite solution. This is the independent finiteness check;
  the checker SHALL solve no linear system, run no value/policy iteration
  or import producer graph/cost/properness classifications. FR-198 still
  assigns positive infinity to nonreachability, including zero-cost
  nontermination. An offered V=0/rank=0 finite document for a closed
  non-B zero-cost class SHALL reject `RankBroken` at its first complete key,
  not accept through its otherwise true Bellman equations. A producer
  encountering infinity SHALL NOT replace it with a finite value in this proof
  profile. The FSpec FR-412-AC-45 mixed-root form retains the actual infinity
  markers and checks every finite row exactly. Infinity SHALL NOT become a finite rational or `broken()` result.
  When it makes an expected-reward `<= θ` claim false, EN-5 SHALL instead
  use FR-202's separate lower-certificate counterexample role; it does not
  serialize infinity as a finite exact result value or settle the false claim as
  unsupported.
- Either workload bound side SHALL be checked inclusively under existing S3
  expected-reward admission. Over admitted initial roots the checker SHALL
  retain every root and select the actual extremum, with positive infinity
  greater than every finite value: the minimum or maximum the claim's
  optimization names, and under a plain workload the least root value for
  `>=` and the greatest for `<=` (FR-203). In particular,
  zero is a valid expected-reward threshold; the probability-threshold
  endpoint policy SHALL NOT be imposed on reward bounds. Wrong values
  SHALL reject `InequalityFails`, wrong ranks `RankBroken`, and an otherwise
  valid document missing its bound `ThresholdMissed`, at the first
  applicable complete key. Conflicting identity SHALL refuse before graph
  enumeration; changed reward/unit/targets/optimization/profile SHALL
  refuse objective mismatch. Malformed, duplicate, missing, out-of-order,
  foreign-binding or model-only key/member data retain existing typed
  rule/locus behavior, including `Malformed` at `values` or `ranking` for
  coverage errors. No rejected/stopped check yields an accepted token.
- Original/stopped expansion, actual key construction, reward/unit and B
  evaluation, graph/rank passes, retained rows and exact sums SHALL use the
  real caller's byte/state/edge, representation/arithmetic and storage
  bounds with typed causes. State and edge visits use the item's single
  `exact_prob.max_state_edge_visits` allowance across production, checking,
  witness replay and re-exploration; it is not a work meter.
  The actual `Progress` phase SHALL run on the finite-valued region before
  accepting its properness ranks, using that same visit allowance and direct cancellation
  handle; mixed-infinity support SHALL NOT bypass this phase or an observed stop.
  Existing profiles retain their canonical bytes, admission and
  verdicts; the producer SHALL prefer the existing acyclic reward
  profile when it already applies. No completed
  implementation, full FR-201-AC-30/all-expansion memory qualification or
  shared FR-413 witness contract is claimed by this specification.

### Closed cyclic MDP expected-reward document profile

For checked `expected accumulate R until holds(B) op c` every-scheduler
claims, the codec SHALL additionally admit the distinct closed objective
`"filament.probability-objective/cyclic-mdp-expected-reward/v1"`. It SHALL
retain exactly the reward objective's `profile`, `targets`, `reward`,
`unit`, `optimization` and `fairness` members, and the exact document's
`identity`, `objective`, `kind`, `values` and `ranking` body. Kind SHALL be
`"exact"`, fairness empty, and optimization `"minimum"` for source Every
AtLeast or `"maximum"` for source Every AtMost. No other bound direction,
policy/action transport or scheduler semantics is introduced. Exact positive
infinity rows use the independently checked marker defined by FSpec FR-412;
they are never encoded as rational values.

- Admission SHALL require an untimed finite Markov subject with one
  initial state, at most one actual S3 binding and one post-state per
  draw. Preserve full original-subject identity, validity, action/draw
  and Markov admission before checking the first-B stopped graph.
  Earlier FR-187 refusals, including negative reward, retain precedence;
  post-admission undefined/negative query evaluation retains typed
  nonacceptance. No missing or refused action, draw or reward becomes
  zero. Authored fairness, workload selection, timed/general temporal,
  pending multi-post, multi-initial/binding and non-exact proof documents
  remain outside this profile. Expected-reward refutations use FR-202's
  separate subsystem counterexample role; an infinite expectation is not a
  numeric value.
- The document SHALL cover EVERY state reachable with positive probability
  under ANY actual action from the initial state before first B, including
  reached B states. A finite selected value is a canonical exact rational
  row; a positive-infinite selected value is the exact positive-infinity
  marker defined by FSpec FR-412. No row may be omitted, and infinity SHALL
  never be encoded as zero or as a rational. For minimum, a finite initial
  value remains valid when another action reaches a non-B trap whose selected
  minimum is positive infinity: the finite safe exit proves the lower bound,
  and the trap's marker records the independently checked infinite value.
  Incoming fabricated or misplaced markers remain subject to independent
  coverage, objective and properness checks.
  The checker SHALL reject a mismatch between a named row's finite or
  positive-infinite value kind and the independently derived value kind as
  `InequalityFails` at that full key before checking finite properness.
- Independently evaluate B on the stopped traversal. A reached B has
  value and rank zero and is not expanded for the query. Targets SHALL
  be exactly the stopped B keys; after-B-only states have no rows or
  query-cost contribution. Original admission is not waived, but query
  evaluation solely after B is unnecessary. Post-B cycles alone do not
  invalidate finite first-hit evidence. Use the checked FR-196 reward
  identity, selected comparison unit and actual null/declared/compound
  UnitId descriptor with existing exact conversion, not a display alias.
- At each non-B state s independently rebuild EVERY actual action a and
  its typed draws, retaining operation/receiver/non-random arguments and
  draw reward identity BEFORE coalescing. Define
  `c(s,a) = sum_e p(e)*r_R(e)` and
  `Q_a(V) = c(s,a) + sum_e p(e)*V(to(e))` for its positive-probability
  draws, independently checking exact nonnegative probabilities and total
  action mass 1. Missing named R contributes zero; evaluated costs SHALL be
  defined, finite and nonnegative. Check `V(s) = min_a Q_a(V)` or
  `V(s) = max_a Q_a(V)` as selected. Never average distinct actions,
  even when their post-state distributions agree. Include entry-B cost
  exactly once, no outgoing B cost. Values SHALL be nonnegative exact
  rationals in the comparison unit, with no upper bound of 1.
- Every non-B state, INCLUDING value-zero states, SHALL have positive
  natural rank and at least one actual action. For minimum, SOME TIGHT
  minimizing action with `Q_a(V) = V(s)` SHALL have a positive-probability
  successor of strictly smaller rank. For maximum, EVERY actual action
  SHALL have such a successor. B alone is a boundary; a lower-rank
  successor may have value zero. Probability-zero edges do not progress.
  A non-B terminal SHALL fail finite properness: universal progress
  SHALL NOT pass vacuously on an empty action set (an implicit terminal
  self-stutter likewise supplies no progress). These are properness
  ranks, not union-graph BFS heights; no first-action or first-tight-action
  assumption is permitted.
- For minimum the tight progressing actions select a proper policy:
  a minimum-rank state in any closed non-B class contradicts progress.
  Its finite Bellman solution realizes V. The all-action inequalities
  lower-bound every proper policy, while improper policies have FR-198
  infinity even at zero cost. For maximum, universal progress excludes
  every non-B end component under any policy; all policies are proper
  and Bellman equality gives the finite optimal value. The checker SHALL
  verify these local conditions without linear solving, iteration or
  trusting producer policies/qualitative classifications. Existing core
  proper minimum initialization and strict-only policy improvement do
  not authorize a different scheduler contract.
- Check admitted bounds inclusively at the initial full key; reward
  threshold zero is valid. Preserve strict canonical JSON/rationals,
  complete binding-bearing keys with monitor/accumulator/fairness/pending
  components actually null, sorted exact stopped coverage, early
  identity refusal and objective mismatch for changed reward, unit,
  targets, optimization or profile. Wrong Bellman values reject
  `InequalityFails`, failed properness `RankBroken`, and missed bounds
  `ThresholdMissed` at the first applicable canonical full key. Missing,
  duplicate, extra or malformed rows retain existing `Malformed` member
  loci at `values` or `ranking`; no failure yields accepted evidence.
- Original/stopped admission, actual raw/internal/full key construction,
  all-action/draw, B/reward/unit evaluation, exact sums and properness
  work/storage SHALL retain real caller byte/state/edge, representation,
  arithmetic, cumulative work/storage and cancellation causes. Existing
  profile bytes/defaults, producer preference for an
  eligible old acyclic or DTMC profile, and sealed acceptance remain
  unchanged. External transition construction/interpreter allocations
  remain their existing boundary; this specification claims no complete
  FR-201-AC-30/all-expansion qualification or FR-413 transport.

### Long-run claim profile admission

FSpec FR-407 defines `long_run_fraction holds(P)` as the expectation of the
limit of the fraction over `[0, n]`, with P a state predicate read at every
position and a window that reaches a terminal state continuing on its
stutter steps. The long-run operand has no temporal operator, so a
profile's operator admission and the event-position false extension do not
apply to it. For an untimed subject, this rule covers the unweighted
long-run claim under ADR-018 §1's two model-subject profiles,
event-position false-extension
(`filament.temporal.event-position.false-extension/v1`) and infinite-trace
(`filament.temporal.infinite-trace/v1`):

- EN-5 SHALL decide such a claim under either profile by FR-199 with
  FR-196's terminal stutter, the P label retained, never a false
  extension, and SHALL settle the same verdict and value under both. It
  SHALL NOT settle `unsupported`/`not-yet-implemented` for the profile.
- The codec SHALL admit, and the checker SHALL certify, the claim's proof
  document under either profile with identical conditions, in the closed
  unweighted DTMC long-run profile under a workload and the closed MDP
  long-run profile over every scheduler. The selected profile remains part
  of the checked claim the certificate's identity binds.
- FR-202's checked-subject long-run entry SHALL replay a refutation of
  the claim under either profile with the same certificate-role checks.

The closed weighted DTMC long-run profile's admission is not changed by
this rule. Long-run claims under the timed profile, including `weighted by
delay`, remain outside these profiles.

### Closed unweighted DTMC long-run document profile

For a checked unweighted `long-run fraction holds(P)` claim under an
authored workload, admitted as "Long-run claim profile admission" states,
the codec SHALL admit the separate objective profile
`"filament.probability-objective/dtmc-long-run/v1"`. The objective SHALL have
exactly `profile`, `predicate_states`, `optimization` and `fairness`;
`optimization` SHALL be `"workload"` and `fairness` SHALL be the empty
array. `predicate_states` SHALL be the complete ascending set of reachable
complete product keys where the checked state predicate P holds. It is
extensional evidence, not a target boundary: the checker SHALL evaluate P
independently on the entire original reachable graph and compare the set.
It SHALL rederive the workload from the checked claim and admitted subject,
not from that set, values, component rows or a producer's graph.

- Admission SHALL require one initial state, at most one actual S3
  binding, no clocks or authored fairness, and FR-196's existing Markov
  single-post successor restrictions. The finite original graph MAY
  cycle. At every live state the authored workload SHALL fully resolve
  semantic operation/receiver/non-random-argument choices and typed draws
  to one normalized distribution, without residual scheduler or post-state
  choice. A terminal SHALL use the existing infinite-trace stutter
  semantics: its same complete key has a probability-one self-loop and
  its P label is retained. No synthetic state/key or operation identity
  SHALL be invented for that implicit continuation. P states SHALL NOT
  absorb an enabled outgoing transition. The producer and checker SHALL
  preserve actual binding admission. This profile SHALL NOT invent a
  vacuous proof, binding, state or document, or prescribe higher-level
  planner behavior outside the direct entry.
- The document SHALL have exactly `identity`, `objective`, `kind`,
  `values` and `components`, with `kind` equal to `"long-run"`; `ranking`
  and `policy` SHALL be absent. Identity and exact rationals use the existing
  encodings. This no-reset profile uses the original eight-member FR-196
  binding-bearing model keys with null absent monitor/accumulator/pending,
  strict canonical JSON and unpadded base64url retain the existing owner
  contracts. `values` SHALL cover exactly the entire independently rebuilt
  original reachable graph, ordered by decoded complete key octets, with
  values in [0,1]. Reachability ranks or target labels SHALL NOT be used
  to substitute for long-run evidence.
- Each component SHALL use FSpec FR-331's existing exact
  `{value, gain, bias}` shape. `value` is `rho_C` in [0,1]; `gain` SHALL
  equal `rho_C`, the average original unweighted indicator reward in
  FR-199's result. `bias` SHALL have exactly the existing `{state, value}`
  rows: every member of that component once, sorted by decoded complete
  key, with signed exact rational bias values. Components SHALL be sorted
  by their first bias key. Bias keys identify the claimed membership;
  no component id, producer SCC number, trusted partition or additional
  top-level field is introduced. Empty components, duplicate/out-of-order
  rows, duplicate components, missing members and unknown members SHALL
  be rejected rather than normalized.
- The checker SHALL independently derive every positive-support SCC and
  closed bottom SCC (BSCC) of the original graph with its own bounded
  graph algorithms. The component list's bias-key sets SHALL match
  exactly those BSCCs, disjointly and completely; transient states SHALL
  occur in no component. This comparison SHALL NOT trust a producer's
  partition, even when its per-row equalities hold. There SHALL be at
  least one BSCC in the complete finite graph. In each BSCC C the checker
  SHALL require bias zero at C's first complete key and check, at every
  s in C, `gain_C = rho_C` and
  `h(s) = [P(s)] - rho_C + sum_t p(s,t) * h(t)`.
  Thus the centered reward `[P]-rho_C` has gain `gain_C-rho_C = 0`,
  exactly CE-3's condition. The transported gain remains FR-199's
  original-reward gain, not a second independently chosen component
  value. A different additive bias normalization SHALL NOT be silently
  rewritten into canonical evidence. The checker SHALL solve no equation,
  compute no stationary distribution and run no numerical iteration.
- Every state in C SHALL have `V(s) = rho_C`. At each transient state the
  checker SHALL check `V(s) = sum_t p(s,t) * V(t)` using the original
  workload distribution. These are the exact expected-component-value
  conditions: after all independently derived BSCCs are fixed, the
  remaining finite states are transient and the harmonic extension is
  unique. No reachability positive-value rank is required for this
  `long-run` kind; neither a nested certificate nor a new transport member
  is introduced. Exact `AtLeast` and `AtMost` proofs SHALL compare the
  initial V against the checked threshold inclusively, and SHALL be
  emitted only after independent acceptance. Thresholds and S3 constant
  evaluation SHALL use the existing exact checked conversion and caller
  limits. Proof-side acceptance retains its inclusive threshold and does not
  itself become an FR-202 refutation. FR-202 may independently check the
  same certificate conditions in a bound-specific counterexample role and
  apply the strict refutation comparison before replay can settle refuted.
- Conflicting identity SHALL refuse before enumeration. A changed
  predicate-state set, optimization or profile for an otherwise admitted
  claim SHALL refuse as objective mismatch before acceptance. Structural
  coverage/ordering/member failures SHALL reject `Malformed` at member
  `values` or `components` as appropriate. A component partition mismatch
  SHALL reject `InequalityFails` at the smallest complete key whose
  claimed component membership differs from its independently rederived
  BSCC membership, treating a transient state's membership as absent.
  An entirely missing component therefore uses its first key. A wrong
  component gain, normalization or
  state equation SHALL reject `InequalityFails` at the first failing key
  in complete-key order; a component-wide gain failure uses its first key.
  A wrong initial threshold SHALL reject `ThresholdMissed` at the initial
  complete key. No altered model-only key or foreign binding is an alias.
- Source/document admission, exact key construction, complete graph
  expansion, predicate/workload evaluation, SCC and membership passes,
  bias/value storage and exact arithmetic SHALL obey actual caller byte,
  state/edge, work/storage and scalar/rational limits and cancellation.
  Exhaustion or cancellation SHALL retain its typed stop and actual
  control/consumption, without acceptance or truth values. Undefined
  reachable predicate/workload evaluation SHALL preserve the existing
  typed undefined/refusal path and SHALL NOT be coerced to false, zero
  or a missing component. Weighted forms are outside this profile;
  a zero-weight component of those forms takes its unweighted fraction
  (FR-199) and is certified by the weighted document below.
  Unweighted every-scheduler proofs use the closed MDP long-run document
  profile below. Fairness, timed, multi-post, weighted and interval proof
  documents, including shared FR-413 wire, remain outside
  this profile. Long-run refutations use FR-202's separate subsystem
  counterexample role without widening this proof profile. All earlier profiles retain their bytes,
  admission and verdicts. No upstream budget API is claimed delivered by
  this specification.

### Closed weighted long-run document profile

For a checked `long-run fraction holds(P) weighted by R` claim under an
authored workload or over every scheduler with no fairness in the untimed
infinite-trace profile, the codec SHALL admit the separate objective profile
`"filament.probability-objective/dtmc-weighted-long-run/v1"`. Its objective
SHALL have exactly `profile`, `predicate_states`, `weight`, `unit`,
`optimization` and `fairness`. `optimization` SHALL be `"workload"` for a
workload, `"minimum"` for Every AtLeast or `"maximum"` for Every AtMost, and
`fairness` SHALL be empty. `predicate_states` retains the unweighted
profile's independently rederived complete original-graph key set.
`weight` SHALL be FR-196's actual `[model_node,identifier]` for checked R;
`unit` SHALL be its actual null, declared or compound UnitId descriptor.
The checker SHALL resolve both under the checked model and compare them
with the objective before accepting evidence. A display-name alias or
another same-dimension UnitId SHALL NOT substitute for that identity.

Ordinary source-transition policy choices SHALL use FR-181's closed typed
`TransitionIdentity` object, including the complete operation URI and the
shared typed reference encoding. The checker SHALL restore that URI against
the checked subject before comparing an enabled scheduled identity; an
unknown or ambiguous checked-subject URI SHALL NOT name a choice. An FR-725
native `Identity` action array SHALL NOT be accepted as a second encoding
for an ordinary source-transition row. FR-725's separately owned general
and reset document codecs retain their native action bodies.

- This profile SHALL retain the untimed finite one-initial/at-most-one-binding
  admission, complete original graph, canonical component ordering, strict
  transport and independent threshold checks. Workloads fully resolve their
  action distribution and use positive-support BSCCs. Every-scheduler claims
  preserve all actions and independently derive MECs. Predicate-true states
  SHALL NOT absorb their outgoing transitions. Fairness, timed, multi-post
  and interval proof documents, including shared FR-413 wire, remain
  outside this profile. Long-run refutations use FR-202's separate
  subsystem counterexample role without widening this proof profile.
- The checker SHALL independently evaluate the named checked reward on
  every reachable semantic transition and typed draw, using FR-196's
  operation/receiver/non-random-argument identity and the checked expression.
  An operation without R contributes zero. Admitted weights SHALL be
  defined, finite, nonnegative integers or quantities of R's checked type;
  quantities use the checked weight's unit and existing exact conversion
  graph. The threshold and fraction remain dimensionless, not quantities
  in that unit. Integer representation SHALL use the existing representation
  limit; numeric weight and weighted-row arithmetic SHALL still obey the
  existing scalar/rational arithmetic limits. Existing model-admission
  refusals, including FR-187's `invalid_probabilistic_model`/`negative-reward`,
  SHALL be preserved before profile evaluation; negative weights or
  unsupported reward types encountered after admission SHALL preserve
  explicit unsupported outcomes; undefined predicate, reward or workload
  evaluation SHALL preserve its typed nonacceptance, even in transient
  states. No invalid weight SHALL be coerced to zero. Complete actual
  draws SHALL be evaluated before any coalescing that could erase their
  different reward values.
- Write `p(e)` for the independently rederived normalized probability of
  an outgoing draw e from s and `r(e)` for its independently rederived
  magnitude in the checked weight unit. The checker SHALL compute
  `w(s) = sum_{e from s} p(e) * r(e)`. FR-199 weights the position by the
  step that leaves it: the centered immediate reward is
  `w(s) * ([P(s)] - rho_C)`, using the CURRENT state's predicate. It is
  neither `[P(to(e))]` nor an unweighted indicator. Implicit terminal
  stutter retains the original key and P label, contributes named reward
  zero and invents no reward-bearing operation.
- Under a workload, before checking component evidence the checker SHALL
  classify every independently rederived reachable BSCC as positive (at
  least one state with `w(s) > 0`) or all-zero (every `w(s) = 0`). The
  positive-denominator premise applies to the positive branch only: for a
  finite positive-support irreducible chain with nonnegative weights it is
  exactly positive stationary denominator, and every state has positive
  stationary mass. An all-zero BSCC takes its unweighted fraction (FR-199,
  FSpec FR-411): the document SHALL carry for it the unweighted gain–bias
  pair, and the checker SHALL verify that pair by the unweighted equations
  and that every weight of the component is 0.
  This includes a reachable terminal stutter, whose value is 1 when P holds
  there and 0 otherwise, and any reachable zero-weight BSCC alongside a
  positive-weight one. No component is discarded, assigned value zero
  without that check, or accepted through otherwise satisfiable zero
  equations.
  Zero-weight transient states alone SHALL NOT trigger this outcome.
- The document SHALL retain exactly `identity`, `objective`, `kind`,
  `values` and `components`, with kind `"long-run"` and `{state,value}`
  bias rows. The three-field `{value,gain,bias}` component and the
  convention `gain = value` apply only to the workload and native
  unweighted cases. A weighted every-scheduler component carries
  `{value,gain,bias,policy}` and, for a mixed MEC, the scalar
  `zero_weight` pair `{value,gain,bias,policy}` below; it is read only
  under a weighted every-scheduler objective, never under a workload or an
  unweighted one. Its gain is the centered gain zero, including for an
  all-zero weighted MEC, whose pair is then the unweighted fraction as
  `value`, gain zero and bias solving the unweighted equations centered at
  that value. For a
  weighted every-scheduler MEC with positive internal weight, every primary
  inequality keeps the actual action weight, including zero. The primary
  pair carries the positive-denominator optimum rho_plus and gain zero.
  Its selected policy attains equality at every state, including transient
  states, and has a bottom class with a positive-weight selected action.
  The component carries one scalar `zero_weight` class pair exactly when
  zero-action end components exist. Its value rho_zero bounds every
  independently derived maximal zero-action end component; its gain is zero
  and its ordered bias rows cover exactly their union. Its required policy
  covers exactly one witness component and uses only zero-weight actions
  staying there. The unweighted inequalities hold on every zero component,
  with equality for the witness policy. The checker computes the component
  result as min(rho_plus,rho_zero) or max(rho_plus,rho_zero). Incorrect bias
  coverage is malformed at components, and the presence or absence of the
  pair and its bias coverage are decided for every component before any
  equation of any component; incorrect witness coverage is malformed at
  policy. A refutation that names one scheduled witness checks no such pair,
  so a `zero_weight` member on it is malformed at components. This member is absent for workloads, unweighted
  objectives, positive-only and all-zero MECs. All-zero MECs retain their
  unweighted pair. Weighted every-scheduler bias offsets are unrestricted.
  The following workload equations retain their existing gain convention.
  Values
  and component values SHALL be exact rationals in [0,1]. Transported
  `gain_C` SHALL equal `rho_C`, FR-199's weighted-ratio result, not the
  numerator payoff `pi_C(R*[P])` or the centered reward's zero mean.
  Bias magnitudes SHALL be signed exact rationals in the selected weight
  unit, with zero at C's first complete key. At EVERY s in C the checker
  SHALL check
  `h(s) = w(s) * ([P(s)] - rho_C) + sum_t p(s,t) * h(t)`.
  Stationary averaging therefore gives
  `rho_C = pi_C(w*[P]) / pi_C(w)`: the checked denominator is positive.
  The checker SHALL compute no stationary distribution, solve no equation
  and reuse no producer partition, cost table, linear algebra or iteration.
  For weights multiplied by a positive scalar, rho stays the same while
  bias magnitudes scale; they SHALL NOT be copied unchanged from the
  unweighted profile.
- Every state in C SHALL have V equal to rho_C. Transient V rows SHALL
  satisfy the unweighted ORIGINAL transition harmonic equation
  `V(s) = sum_t p(s,t)*V(t)`, giving FR-199's expected component fraction,
  not a ratio of globally combined numerators and denominators. All BSCCs
  are independently matched before that check, so this extension is unique.
  Finite transient weights do not enter its recurrence. Inclusive AtLeast
  and AtMost proof checks SHALL use the checked dimensionless threshold
  and existing S3 admission and exact arithmetic; no endpoint-admission
  policy is changed. A document that misses its threshold rejects
  `ThresholdMissed` at the initial complete key and is not a refutation.
- Conflicting identity SHALL refuse before enumeration. Changed weight,
  unit, predicate set, optimization or profile SHALL refuse as objective
  mismatch. Structural member, coverage and ordering errors SHALL retain
  `Malformed` at `values` or `components`; mismatched BSCC membership,
  gain, normalization, equation or V SHALL retain the unweighted profile's
  first-complete-key `InequalityFails` rule. Model-only or foreign-binding
  keys are not aliases. Equivalent independently rederived draw costs may
  accept under a matching identity/objective; source changes alone are not
  a staleness rule. Source/document/key, graph, reward/unit evaluation,
  SCC, membership, value/bias storage and exact arithmetic SHALL retain
  actual caller byte/state/edge/work/storage/representation controls and
  cancellation with typed causes and no accepted truth value on a stop.
  Earlier profile bytes, meanings and verdicts SHALL remain unchanged.
  This contract is not a claim of completed implementation or whole-runtime
  allocation qualification.

### Closed MDP long-run document profile

For a checked unweighted `long-run fraction holds(P)` claim over every
scheduler with an empty checked fairness set, admitted as "Long-run claim
profile admission" states, the codec SHALL admit the separate objective
profile `"filament.probability-objective/mdp-long-run/v1"`. Its objective
SHALL have exactly `profile`, `predicate_states`, `optimization` and
`fairness`. `predicate_states` retains the unweighted DTMC profile's
independently compared complete original-graph key set. Source `Every`
AtLeast SHALL select `"minimum"` and `Every` AtMost `"maximum"`; no other
direction is added. `fairness` SHALL be the empty array. The certified
value is FR-199's: each maximal end component (MEC) C takes its optimal
fraction `rho_C` over the schedulers that stay in C, and the claim's value
is the minimum or maximum over every scheduler of the expected `rho` of the
component a behaviour ends in.

- Admission SHALL require an untimed finite Markov subject, one initial
  state, at most one actual S3 binding and FR-196's single-post-per-draw
  restrictions. The finite graph MAY cycle and MAY offer several actions at
  a state. The checker SHALL reconstruct EVERY enabled semantic action and
  its typed draws from the checked subject, as the cyclic MDP eventual
  profile does, and SHALL NOT merge distinct actions into one distribution.
  A terminal state's only action is FR-196's implicit terminal stutter, a
  probability-one self-loop on its same complete key with its P label
  retained; no synthetic key or operation identity is invented. P states
  SHALL NOT absorb an enabled transition. Workload claims keep the DTMC
  profiles above. Weighted, fairness, timed, multi-post, multiple
  initial/binding and interval proof documents remain outside this
  profile, as does shared FR-413 wire. Source threshold endpoint
  admission is unchanged.
- The document SHALL have exactly `identity`, `objective`, `kind`,
  `values`, `ranking` and `components`, with `kind` `"long-run"`; `policy`
  SHALL be absent. `values` and `ranking` SHALL each cover exactly the
  entire independently rebuilt reachable graph in decoded complete-key
  order; values are exact rationals in [0,1] and ranks natural numbers.
  Components retain the DTMC profile's `{value, gain, bias}` shape, row
  ordering, normalization (bias zero at C's first complete key) and
  structural rejections; `value` and `gain` are both `rho_C`.
- The checker SHALL derive the MECs itself with its own bounded graph
  algorithms: starting from every reachable state and every enabled action
  (including terminal stutter), it repeatedly computes the positive-support
  SCCs of the retained actions, removes every action with a
  positive-probability successor outside its source state's SCC, and drops
  every state left without an action, until nothing changes. Each remaining
  SCC is a MEC C, and the actions retained at s are its staying actions
  `A_C(s)`. The components' bias-key sets SHALL equal exactly these MECs,
  disjointly and completely; a state in no MEC SHALL occur in no component.
  A producer's component list, action sets, SCC numbering or qualitative
  labels are not evidence and SHALL NOT replace this derivation, even
  when every offered equation holds.
- At each s in C and each `a` in `A_C(s)` let
  `T_a(s) = [P(s)] - rho_C + sum_t p(s,a,t) * h(t)`. For maximum the
  checker SHALL require `h(s) >= T_a(s)` for every staying action and
  `h(s) = T_a(s)` for at least one; for minimum, `h(s) <= T_a(s)` for every
  staying action and equality for at least one. Actions outside `A_C(s)`
  do not enter these conditions. Summing the inequalities along any
  scheduler that stays in C bounds its expected fraction by `rho_C`; any
  selection of one tight staying action per state is a memoryless policy
  staying in C whose every recurrent class has, by the equalities,
  fraction exactly `rho_C`. So `rho_C` is the exact in-component optimum
  without trusting Dinkelbach's iteration. The component policy is the
  canonical-first tight staying action per state in full-product-action
  order, selected by the checker; the document transports no policy.
- The combination is modelled on the cyclic MDP eventual profile, with a
  stopping payoff `rho_C` in place of target value 1; its Bellman and rank
  rules are those stated here, not that profile's. That profile's
  minimum rules (progress under EVERY enabled action and a zero-support
  set Z) do not apply: every end component lies inside a MEC whose
  stopping payoff bounds the minimum, so the minimum, like the maximum,
  needs only SOME tight progressing action. For every reachable s and
  every enabled action a, including leaving actions, let
  `Q_a(V,s) = sum_t p(s,a,t) * V(t)`. For maximum the checker SHALL check
  `V(s) = max(rho_C, max_a Q_a(V,s))` at s in MEC C and
  `V(s) = max_a Q_a(V,s)` at a state in no MEC; for minimum the same with
  `min`. The stopping set S is the states s in a MEC C with
  `V(s) = rho_C`. Every state in S SHALL have rank 0 and every other state
  a positive rank. For both optimizations, EVERY state outside S SHALL
  admit SOME tight action (`Q_a(V,s) = V(s)`) with a positive-probability
  successor of strictly smaller rank; a nontight action's progress and a
  probability-zero edge SHALL NOT count. The Bellman inequalities bound
  every scheduler, since every behaviour ends almost surely in an end
  component inside some MEC; the tight progressing actions reach S almost
  surely, where the component policy realizes `rho_C`. V is therefore the
  exact extremum, and a Bellman fixed point carried by a cycle that never
  reaches S fails ranking. Ranks need not equal producer distances.
- The checker SHALL check, in this order, the MEC partition, then every
  component's conditions, then V, then ranks, then the threshold, each
  reporting its first failing complete key. A partition mismatch SHALL
  reject `InequalityFails` at the smallest complete key whose claimed
  membership differs from its derived MEC membership (a state in no MEC
  has none), so an omitted MEC uses its first key. `gain` different from
  `value`, nonzero first bias, a failed staying-action inequality or no
  tight staying action SHALL reject `InequalityFails` at that key; a
  failed V equation SHALL reject `InequalityFails`; a wrong rank or missing
  tight progress SHALL reject `RankBroken`. The initial V SHALL be
  compared with the threshold inclusively; a miss SHALL reject
  `ThresholdMissed` at the initial key and is not a refutation. Identity
  conflict refuses before enumeration; a changed predicate set,
  optimization, fairness or profile refuses objective mismatch.
  Structural member, coverage and ordering errors retain `Malformed` at
  `values`, `ranking` or `components`. Every-scheduler long-run
  refutations use FR-202's checked-subject subsystem entry over the
  witness scheduler's induced chain and do not widen this proof profile.
- The checker SHALL solve no equation, compute no stationary distribution
  and run no policy or value iteration. Source/document/key admission,
  all-action/draw reconstruction, MEC refinement passes, predicate
  evaluation, exact sums, tightness and ranking SHALL retain the actual
  caller byte/state/edge/work/storage/representation/arithmetic controls
  and cancellation with typed causes and no accepted truth value on a
  stop. Undefined P or source evaluation retains typed nonacceptance and is
  not coerced to false, zero or a missing action. Earlier profiles retain
  their bytes, admission and verdicts. This contract is not a claim of
  completed implementation.

### Closed bounded fair eventual document profile

The codec SHALL admit the separate profile
`"filament.probability-objective/bounded-fair-eventual/v1"` only for
origin-activated event-position `eventually[0,h] holds(P)`, finite integer
h >= 0, checked state predicate P, untimed finite Markov models, one subject
initial state, one admitted claim binding and a nonempty checked fairness
set. Only Every-scheduler AtLeast/minimum and AtMost/maximum exact proofs
are admitted. Source probability bounds remain strictly between 0 and 1;
this does not exclude transported state probabilities 0 or 1. Horizon zero
is admitted. Workload, clocks, rewards, unbounded and long-run events,
other temporal shapes, unresolved post-state nondeterminism, multiple
initial states/bindings and refutations remain outside this profile.

- The objective SHALL contain exactly `profile`, `targets`, `optimization`
  and `fairness`. Targets and optimization retain the bounded reachability
  profile's extensional meaning; optimization is `"minimum"` or
  `"maximum"`. Each fairness record SHALL contain exactly `fairness_kind`
  (`"weak"` or `"strong"`), `granularity` (`"whole"` or `"each"`) and
  `target`. Target SHALL reuse FSpec FR-322-AC-293's closed model-operation
  variant of `TemporalFairnessTarget`: exactly `{kind: "operation",
  declaration: NodeId, name: Identifier}`. The declaration is the actual
  declaring model type's structural identity, not an alias, inferred
  operation path, display name, AST encoding or private claim-hash bytes.
  Protocol and hybrid target variants are not admitted here.
- Fairness records SHALL be strictly ascending by unsigned lexicographic
  comparison of each complete record's RFC 8785 UTF-8 canonical octets.
  Duplicate records and noncanonical ordering SHALL be rejected as
  `Malformed` at certificate member `objective`. The checker SHALL resolve
  the checked claim's operations independently, deduplicate the exact
  checked constraints and compare the complete canonically ordered set
  before acceptance. A missing/extra record, changed strength, granularity,
  declaration or operation name SHALL refuse objective mismatch as invalid
  runtime input. It SHALL preserve distinct weak and strong constraints
  without implication-based pruning. Authored reorderings and duplicate
  spellings resolving to one checked constraint yield the same objective.
  Inherited operations resolve to their actual declaring identity; aliases
  do not substitute identity. Whole/each retain ADR-018 FA-1's actual
  scheduled-identity/receiver interpretation, not a certificate-supplied
  receiver list. Wrong source binding or receiver state cannot alias the
  admitted subject.
- The document SHALL retain exactly the existing bounded exact document's
  top-level members, structural identity, rational/count transport, strict
  parsing, complete reachable-state coverage, canonical row order, Bellman
  equality, decided targets and remaining-horizon ranking rules. The
  checker SHALL rebuild the monitor using the existing qualified checked
  root/profile/origin/binding constructor, initialization at position zero,
  observation transitions and terminal false-extension closure. The new
  certificate profile string SHALL NOT replace that context constructor.
  Keys retain FR-196's applicable canonical components. This bounded-fair
  profile has one initial state and no reset process, so its keys use the
  original eight-member form `[domain,binding,instance,activation,model,
  monitor,accumulator,pending]`, with null accumulator/pending here. The
  ninth `root` member belongs only to a multi-root reset process.
  Fairness is checked claim identity and objective content, not a key
  member.
  Equal fair/unfair numerical values do not establish equality of complete
  keys or checked claim identities.
- Under ADR-028 FS-2/FS-5 and FR-200's bounded rule, every finite scheduler
  prefix in this admitted finite-action model extends by the uniform
  scheduler to an almost-surely fair continuation. The checker SHALL reuse
  the bounded numeric operator and horizon proof; it SHALL NOT require fair
  end-component computation, a witness policy or a new vacuity verdict for
  this profile. The checked fairness set SHALL accompany the result and
  certificate. Empty checked fairness SHALL continue to use the existing
  unfair profile with unchanged canonical bytes and admission; it SHALL
  NOT be relabelled as this profile.
- Source fairness admission and unresolved-operation refusals SHALL retain
  their earlier typed outcomes. Identity mismatch precedes enumeration;
  malformed evidence, objective mismatch, false equality/rank and missed
  threshold retain the existing rejection/refusal rules and loci. No
  proof SHALL be emitted from Bounds or PrecisionBudget.
  Requested/Deadline cancellation and byte/state/edge/work/storage/
  representation/arithmetic limits SHALL retain their actual typed causes
  throughout intake, source-operation identity reconstruction, full-key
  construction, graph checking and canonical encoding. Declaration/node
  depth, text traversal and metadata comparison/encoding work SHALL be
  admitted against caller limits, using shared owner identity encoders and
  the reserved canonical writer rather than manual JSON or copied AST
  schemas. Existing external transition/private-reader and ordinary
  interpreter allocation boundaries remain outside this narrow raw-state
  proof qualification; this extension does not establish all AC-30.

## Shared runtime

When independent checking is selected the checker SHALL bind exact weighted rows and the objective to the originating request. Ordinary evaluation still establishes the probability claim and cannot label an unchecked result certified. See [FR-127-AC-22](./FR-127-settle-a-model-check-verdict-as-a-terminal-record.md).

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-201-AC-1 | §15.4 at threshold 0.95: the `Exact` certificate with values `24/25`, `4/5`, 1 at delivered states and 0 at the two-loss state is accepted with side `AtLeast`. The same certificate with `4/5` replaced by `9/10` is rejected, naming the first state in canonical order where the minimum over actions differs from the certified value; the item settles `inconclusive`, `CertificateRejected`. | Test (TC-636) |
| FR-201-AC-2 | §15.3's `LongRun` certificate (component value `1800/1801`, reward `[up] − 1800/1801`, gain 0, bias 0 at `up` and `−2000/1801` at `down`) is accepted; with the bias at `down` changed to `−2001/1801` it is rejected. §15.1's dyadic `Lower` certificate at 64 bits, ranked by remaining horizon, is accepted with side `AtLeast`. | Test (TC-636) |
| FR-201-AC-3 | A `Lower` certificate for §15.4 with its ranking omitted is rejected; one whose identity names a different claim is refused before any re-enumeration; §15.6's `FairTerminates` `Exact` certificate is accepted only after the checker recomputes that no fair end component exists, and the same certificate with its fairness set removed is rejected. With no authored fairness, FR-196's geometric timed policy is checked for derived TS-5 progress and its exact values5/4/3; rank3/2/1 has a positive-probability goal edge to rank0. Missing observation progress, an Observe-as-Delay policy, a finite maximum3 or a fabricated infinite-wait infinity witness is rejected. | Test (TC-636) |
| FR-201-AC-4 | When `exact_probability_check` is selected with supplied evidence whose certificate the checker accepts, the proof settles `proved` `Certified`; with a checker `max_states` of 2 the check stops and the item settles `Incomplete(LimitReached{…})` naming `max_states`. The same applies while rederiving R/waiting components or checking randomized observation evidence, with the actual consumed value/setting retained. | Test (TC-636) |
| FR-201-AC-5 | An `Opt` model whose initial state has the actions `go`, which activates and then sets `M` to 1 with probability `1/4` and to 3 with `3/4`, and `skip`, which never activates. For `quantile 0.5 of (M) >= 3` (`M` is a placeholder for the claim's parenthesised measure) over every scheduler, the `Upper` certificate with `y = 0` at the initial state and `−1/4` after `go` is accepted with side `AtLeast`: only `skip` is tight, and no activated state is reachable through it. The same claim over a variant whose `go` sets `M` to 1 and 3 with `1/2` each, with `y = 0` at both states, is rejected, naming the activated state after `go`, since `go` is tight. | Test (TC-636) |
| FR-201-AC-7 | Given a `ReplayRequestWire` whose measured encoded size is `B`, when the checker receives caller-configured `ReplayLimits` with `input_bytes = B - 1`, it returns `ReplayRefusal::Request(ReplayRequestRefusal::BoundExceeded(BoundExceeded { bound: B - 1, actual: B }))` before byte-provision lookup or recompile. | Test |
| FR-201-AC-6 | Rejection rules and loci: AC-1's certificate with `4/5` replaced by `9/10` is rejected `InequalityFails` at the `ProbabilisticProductState` of that first state; AC-2's `LongRun` certificate with the changed bias, `InequalityFails` at the `down` state; AC-3's probability-profile `Lower` certificate with its ranking omitted, `Malformed` at `CertificateMember("ranking")` before any re-enumeration; expected-reward `Lower` certificates omit ranking and reject a supplied ranking as `Malformed` at that member; AC-2's `Lower` certificate with one named non-target state's rank removed, `RankMissing` at it, and with that rank raised to the rank of its only positive successor, `RankBroken` at it; AC-1's accepted certificate offered for a `>=` threshold above its initial state's value, `ThresholdMissed` at the initial state; AC-5's rejected variant, `InequalityFails` at the activated state after `go`. Each rejection is written with FSpec FR-331's rule spelling at its `{product_key}` or `{member}` form. | Test (TC-1197) |
| FR-201-AC-8 | Over each of those ACs' own model, the checked-subject form gives the verdict, rule and locus that AC states: AC-1's certificate over §15.4's `Link`, including the `4/5` replaced by `9/10` rejection; AC-2's `LongRun` certificate over §15.3's model and its dyadic `Lower` certificate over §15.1's; AC-3's `FairTerminates` certificates over §15.6's `Coin` model, the fairness-removed one rejected; and AC-5's tight-action cases over its `Opt` model. | Test (TC-636) |
| FR-201-AC-9 | For an admitted acyclic eventual claim, writing and reading the closed profile preserves identity, exact rational values, complete keys, targets and required ranks byte for byte. Duplicate/out-of-order rows, unreduced 2/4, denominator 0, missing ranking, extra fields, padded base64url and a model-only key are rejected. | Test |
| FR-201-AC-10 | A valid document offered for another identity refuses before enumeration; replacing its targets or optimization while retaining valid Bellman rows refuses objective mismatch. A same-model key with a different binding is rejected rather than merged. Altering a value fails equality; removing or breaking positive-value rank progress fails ranking even when equalities hold. | Test |
| FR-201-AC-11 | Minimum AtLeast, maximum AtMost and resolved-workload exact proofs pass the `reachability/v1` profile checker at an attained threshold; a threshold strictly beyond the certified initial value fails. Forms offered to this profile that are unbounded cyclic, timed, reward, fair, multi-initial or multi-binding, bounded forms outside the admitted subset, and non-exact kinds return explicit unsupported with no accepted `reachability/v1` certificate. This profile-specific rejection does not apply to a `conditional` `optimum` certificate: when its reset process has multiple canonical initial roots, FR-196 keys retain the root index and the checker validates each root's rows as required by FSpec FR-412-AC-35..41. Pre-cancelled input and exhausted byte/state/edge/arithmetic budgets stop without a truth value. | Test |
| FR-201-AC-12 | ADR-028 §15.4's bounded Deliver at horizon 2 gives accepted exact minimum AtLeast at 24/25, maximum AtMost at 99/100 and Even workload at 391/400; after one loss the minimum is 4/5 and workload 17/20. Each threshold beyond the certified side fails. Existing unbounded profile documents retain their verdict and canonical bytes. | Test |
| FR-201-AC-13 | A model that stays undelivered with probability 1/2 and delivers with probability 1/2 per step has bounded horizon-2 probability 3/4 despite its raw self-cycle. The initial and one-loss visits share the model key but have distinct full formula-bearing keys and ranks 2 and 1. Horizon 0 accepts iff P holds at position 0. A terminal undelivered state closes to rejection by false extension without enumerating stutter positions. | Test |
| FR-201-AC-14 | For AC-13's valid certificate, replacing a running monitor with a local StateId, null, another remaining horizon, or another binding cannot certify the claim. Changing rank 2 to 3 while retaining valid values fails RankBroken at that full key. An exact document fabricated from a dyadic interval is never emitted; FR-1042 lower/upper documents and precision stops produce no accepted exact certificate. | Test |
| FR-201-AC-15 | For until, an initial A-and-not-B state has choices a and b reaching B with probability 1/4 and 3/4 respectively, otherwise a neither-A-nor-B state that later reaches B. Exact minimum AtLeast 1/4 and maximum AtMost 3/4 are accepted; an equal-weight resolved workload accepts both sides at 1/2. The failure state has value 0 and its later B successor is not expanded. Thresholds 1/3 for minimum AtLeast, 2/3 for maximum AtMost, and 3/5 AtLeast or 2/5 AtMost for that workload fail ThresholdMissed. A reached B-and-not-A state has value 1; initial B accepts at 1, initial neither-A-nor-B at 0, and terminal A-and-not-B at 0. | Test |
| FR-201-AC-16 | For always, an initial nonterminal P state has choices a and b reaching terminal P with probability 1/4 and 3/4 respectively, otherwise not-P followed by terminal P. Direct-event minimum AtLeast 1/4, maximum AtMost 3/4 and equal-weight resolved workload both sides at 1/2 are accepted. A prefix not-P has value 0 despite later P; initial terminal P has value 1 and initial not-P value 0. Treating the initial P as target, using 3/4 as minimum via an unswapped complement, or changing either boundary value fails checking. The beyond-side thresholds of AC-15 fail here too. | Test |
| FR-201-AC-17 | Canonical state-predicate documents for AC-15 and AC-16 round-trip byte for byte. Replacing until B by a different checked predicate that changes the derived target set, or always P by one that changes failures, prevents acceptance of the original document under that claim even with internally consistent old rows. Changed event/optimization/targets/failures refuses objective mismatch; a foreign S3 binding or altered complete key is not an alias. Altered value, missing coverage or broken positive-value rank fails its existing check. A reachability/v1 document cannot encode these events by relabelling its targets. | Test |
| FR-201-AC-18 | AC-15 and AC-16 obey pre-cancellation and byte/state/edge/arithmetic limits throughout independent admission, original/stopped graph construction and checking, with typed stop/cancellation and no accepted truth value. Under `state-predicate/v1`, cycles in the original graph even after an early success (certified instead by the closed cyclic until and always profiles, FR-201-AC-58 to FR-201-AC-62), nonempty fairness, clocks, rewards, multiple bindings, nested temporal forms, unresolved workload and non-exact documents remain explicitly unsupported. Every admitted initial state is covered and compared according to FR-203-AC-23. No state-predicate proof document is treated as a refutation witness. | Test |
| FR-201-AC-19 | For an acyclic two-step source with named integer reward R, initial choices a (cost 1, then cost 2 to B) and b (cost 4 directly to B) have exact minimum 3 and maximum 4. The minimum AtLeast 3 and maximum AtMost 4 documents accept at equality; thresholds 4 and 3 respectively reject ThresholdMissed. An equal-weight resolved workload has value 7/2 and accepts either bound at 7/2. Values above 1 are accepted; a probability-style target value 1 rejects. | Test |
| FR-201-AC-20 | A draw-dependent authored reward of 2 or 6 with equal probability on an edge entering B gives value 4, including the entry cost. Swapping costs 2 and 6 between those equally probable draws preserves the value 4; the same certificate accepts after independent recomputation when every equation, target, identity and rank remains valid. Changing the costs to 2 and 8 falsifies the certified initial value 4 and rejects; substituting a fixed unit-step cost also rejects because its value 1 fails that equation. Initial B has value 0 even with an enabled positive-cost operation. A reached B absorbs a later positive-cost edge; a reached non-B terminal, including a zero-cost terminal, is explicitly unsupported under FR-198's nonreachability rule. A raw reachable cycle beyond B is unsupported before stopping. | Test |
| FR-201-AC-21 | A checked quantity reward expressed as 2 ms and 6 ms under equal draws gives 4 ms and accepts a source threshold 0.004 s after exact checked-unit normalization. Wrong reward name/model, target set, optimization, binding or full key prevents acceptance; changing the claimed reward/unit identity with the same numeric magnitudes prevents objective acceptance. Equivalent independently rederived costs under the actual admitted subject may accept under a matching identity/objective; source changes alone are not a staleness rule and do not bypass [FR-498](FR-498-carry-a-probabilistic-claim-s-checked-package-identity.md)'s claim identity. A dimensionally wrong source bound preserves the typing refusal. Noncanonical, duplicate, omitted or oversized keys/rows/rationals refuse or stop under the actual caller control; missing/wrong ranks reject, including a zero-cost live state's wrong height. | Test |
| FR-201-AC-22 | The checker independently checks analyze's AC-19 to AC-21 exact documents with no fsl-analyze/provider dependency or reused solver graph/cost labels. Negative/undefined reward evaluation, unsupported profile/kind, exhausted graph/arithmetic/representation budgets, pre-cancellation and cancellation during expansion or reward evaluation preserve typed nonacceptance without truth values. Existing reachability/v1 and state-predicate/v1 canonical bytes/verdicts are unchanged. | Test |
| FR-201-AC-23 | A DTMC s with probabilities 1/3 each to s, target g and non-target absorbing f has exact eventual probability 1/2; values (s,g,f)=(1/2,1,0), ranks (1,0,0) accept minimum AtLeast and maximum AtMost at 1/2. Target g absorbs despite its original outgoing cycle. An initial target has exact value 1 and accepts minimum AtLeast 1/2; a non-target terminal has exact value 0 under infinite stutter and accepts maximum AtMost 1/2. Thresholds 3/5 AtLeast and 2/5 AtMost reject ThresholdMissed for the mixed case. A target-free two-state closed cycle has exact values/ranks 0 and accepts maximum AtMost 1/2; assigning its states 1/2 despite valid harmonic equalities rejects. | Test |
| FR-201-AC-24 | In a transient SCC, a goes to b with probability 1, b to a with 1/2, target g with 1/4 and closed failure f with 1/4. Values a=b=1/2, g=1, f=0 and ranks a=2,b=1,g=f=0 accept; both SCC members having condensation rank 1 rejects RankBroken. A fully authored workload at s choosing equally between deterministic return-to-s and a distribution g:1/3,f:2/3 resolves to s:1/2,g:1/6,f:1/3 and accepts exact value 1/3, rank 1 on either workload bound at equality; 2/5 AtLeast and 1/4 AtMost reject. | Test |
| FR-201-AC-25 | AC-23/24 documents round-trip canonically; wrong values, distances, missing/extra coverage, foreign binding, altered complete model key, model-only key, changed derived targets/optimization or mismatched identity prevent acceptance. Changed source probabilities that falsify equations reject; equivalent source changes may accept. A live state with stay and exit scheduler choices refuses as unsupported even if a producer supplies a policy or equal values, including when that state lies beyond an early target. Unresolved workload, fairness, clocks, rewards, other formulas, multi-post and multiple bindings/initials remain unsupported. Existing profile bytes and verdicts are unchanged. | Test |
| FR-201-AC-26 | AC-23/24 independently check with no solver dependency. Source/document/key byte, state/edge, graph work/storage and scalar/rational budgets are exercised at exhaustion, including SCC, reverse reachability and distance construction; actual typed limit and consumption are retained. Pre-cancellation and cancellation during each pass or exact sum stop without acceptance or truth values; no fabricated upstream key-budget API or shared FR-413 wire is claimed. | Test |
| FR-201-AC-27 | Under Steady, the original up/down chain with up-to-up 1999/2000 and down-to-up 9/10 accepts a long-run document with one component value and gain 1800/1801, bias 0 at up and -2000/1801 at down (choose the fixture's canonical key order up before down), and both state values 1800/1801. Both workload bound sides accept at equality; AtLeast 1801/1802 and AtMost 999/1000 reject ThresholdMissed. These comparison thresholds lie strictly between 0 and 1 under the existing S3 admission policy. Changing the bias, setting transported gain to 0, or replacing long-run evidence by reachability values prevents acceptance. No P state absorbs its original transitions. | Test |
| FR-201-AC-28 | A transient self-cycling s goes to s with 1/2, P-terminal g with 1/6 and not-P-terminal f with 1/3. Independent terminal stutter gives BSCCs {g} and {f}, respective component value/gain 1 and 0 and bias 0; values s=1/3,g=1,f=0 accept both workload bounds at 1/3. A two-state deterministic cycle alternates P and not-P and accepts rho=gain=1/2 with normalized biases 0,-1/2 in that key order, despite periodicity. Merging/splitting/omitting a BSCC, adding a transient bias member or changing transient V rejects; harmonic values alone cannot certify a wrong recurrent value. | Test |
| FR-201-AC-29 | AC-27/28 documents round-trip canonically through a fresh checker process with no analyzer/provider dependency. Noncanonical rational/JSON/key encodings, duplicate or incomplete rows/components, foreign bindings, model-only keys, wrong normalization or missing components prevent acceptance. Identity conflict refuses before enumeration; a changed derived predicate set/optimization refuses objective mismatch. Equivalent source changes that preserve every checked condition may accept. Earlier profile bytes and verdicts remain unchanged. | Test |
| FR-201-AC-30 | Pre-cancellation and exhaustion/cancellation during admission, full-key creation, workload/predicate evaluation, SCC/membership passes and exact sums retain typed nonacceptance without truth values under the actual caller control. Reachable undefined P/workload evaluation is never relabelled false/zero. Weighted claims emit no document of this profile; a weighted zero-weight component takes its unweighted fraction (FR-199-AC-4). Unweighted every-scheduler claims emit no document of this profile and use the MDP long-run profile (FR-201-AC-70 to AC-74); event-position claims are admitted as "Long-run claim profile admission" states (FR-201-AC-74). So an every-scheduler `using inf` claim and a workload `using ev` claim no longer settle unsupported: the first settles through the MDP profile, the second through this profile. Unresolved workload, fairness, clocks, multi-post, multiple initials/bindings, the timed profile and unsupported kinds remain explicitly unsupported. With an initial state and no admitted `over` instance, the outcome is `NoInstance` as "Instancing outcomes" states. | Test |
| FR-201-AC-31 | FR-199-AC-3's Steady availability graph, with up-to-up 1999/2000, down-to-up 9/10, outgoing duration 1 at up and 3 at down, accepts the weighted profile with component value/gain 600/601, both state values 600/601, bias 0 at up and -2000/601 at down in that canonical key order. Both bound sides accept at 600/601; AtMost 999/1000 accepts and AtLeast 999/1000 rejects ThresholdMissed, while AtMost 599/600 rejects. Unweighted value/gain 1800/1801 or bias -2000/1801 fails. | Test |
| FR-201-AC-32 | A periodic chain alternates P state a and not-P state b; at a two equally probable draws to b have R magnitudes 1 and 3, and b's step to a has R 1. The weighted component accepts rho=gain=2/3 and biases (a,b)=(0,-2/3). Under a matching claim identity/objective, swapping the two a draw weights preserves acceptance; changing 3 to 5 falsifies that certificate. When changed workload weights, random support values/weights or reward expressions change the claim identity under [FR-498](FR-498-carry-a-probabilistic-claim-s-checked-package-identity.md), the old document refuses IdentityMismatch before enumeration. For numerical acceptance/rejection against the edited claim, rebind through the canonical writer to that actual claim, preserving all offered evidence (including values, gains, biases and any ranks) and objective without rederiving evidence. A zero-weight transient s entering this component and an all-P state c with probabilities 1/4 and 3/4, where c has an explicit probability-one self-step of R 1, accepts V(s)=11/12; a globally pooled numerator/denominator substitute 8/9 rejects. A reachable all-zero-weight BSCC, alone or beside a positive-weight BSCC, and any reachable terminal stutter take their unweighted fraction, certified by their unweighted gain–bias pair, which the checker accepts (FR-199-AC-4); none settles Unsupported(ZeroWeightComponent). | Test |
| FR-201-AC-33 | AC-31/32 documents round-trip canonical bytes through a fresh independent checker without analyzer/provider linkage. Wrong checked weight name/model or actual unit, changed predicate set/optimization/profile, foreign binding/model-only keys, malformed rational/JSON/key data and duplicate/missing/out-of-order component/value/bias members prevent acceptance with their specified typed rule/locus. Under a matching claim identity/objective, independently checked equivalent quantity expressions normalize through the actual weight UnitId and preserve acceptance; another same-dimension descriptor or matching display name cannot replace that UnitId. Source edits covered by FR-498 retain AC-32's IdentityMismatch refusal for the old document; numerical acceptance/rejection uses its unchanged offered evidence and objective canonically rebound to the actual edited claim as in AC-32. Gain 0, a numerator payoff in gain, unscaled unweighted bias, false BSCC coverage or changed transient values reject. Older unweighted/reward/eventual profiles keep their bytes/verdicts. | Test |
| FR-201-AC-34 | Pre-cancellation and exhaustion/cancellation during actual admission, key construction, graph/draw expansion, predicate/weight/unit evaluation, SCC/membership and exact weighted sums retain the actual typed limit/cancellation cause with no acceptance. Undefined or negative reachable weights, undefined predicates/workload and unsupported reward types preserve typed nonacceptance rather than zero. Unsupported shape/kind/fairness/every-scheduler cases issue no weighted proof. With an initial state and no admitted `over` instance, the outcome is `NoInstance` as "Instancing outcomes" states. Integer representation and exact weight arithmetic retain their respective existing limits, without imposing a probability-value range on weights. No weighted claim is relabelled as an unweighted profile or an FR-202 refutation. | Test |
| FR-201-AC-35 | A DTMC retry state s has self and B-entering draws each of probability 1/2 and R=1 on both. The cyclic reward profile accepts V(s)=2, V(B)=0 and ranks (s,B)=(1,0), at both workload equality bounds. AtMost 3/2 and AtLeast 5/2 reject ThresholdMissed. Changing only entry-B R to 3 accepts V(s)=4; offering 2 rejects InequalityFails. Swapping equally probable draw costs preserves 4, while changing their mean falsifies it. Costs 2 ms on self and 6 ms on entry give 8 ms and accept an equivalent 0.008 s bound through actual checked conversion; declared/compound descriptors retain their actual identity rather than a fixed step cost or display alias. | Test |
| FR-201-AC-36 | A zero-cost retry with positive exit probability accepts V(s)=V(B)=0 and ranks (1,0), including either bound at 0. Giving s rank 0 rejects RankBroken despite zero values. A closed non-B zero-cost self-loop or cycle rejects otherwise Bellman-valid finite V=0 evidence as RankBroken; the producer preserves FR-198 infinity without a finite document. Initial B accepts only its zero value/rank even when its original outgoing operation has positive cost. An admitted A-to-B subject with a positive-cost cycle reachable solely after B accepts first-hit evidence with rows only for A and B; adding after-B value/rank/target keys rejects the specified coverage/objective rule. | Test |
| FR-201-AC-37 | AC-35/36 documents round-trip canonically through a fresh checker without analyzer/provider linkage. Changed actual reward name/model/unit, target set, optimization/profile or binding prevents acceptance; dimension-equivalent foreign UnitIds are not aliases. Noncanonical rational/JSON/key data, malformed or duplicate/missing/out-of-order rows, model-only keys, false Bellman values, and absent/wrong progress ranks retain precise rule/locus diagnostics. The old acyclic reward and probability/long-run profile bytes/verdicts remain unchanged; an eligible acyclic producer keeps its existing profile. | Test |
| FR-201-AC-38 | Pre-cancellation and phase-observed Requested/Deadline or byte/state/edge/work/storage/representation/arithmetic exhaustion during original/stopped admission, raw/internal/full keys, draw/B/reward/unit evaluation, progress checking and exact sums preserve the actual typed cause with no accepted truth. Earlier model refusals and deferred undefined/negative evaluation are not coerced to zero. Unsupported kind/shape/fairness/nondeterministic every-scheduler, multi-post or refutation requests emit no finite cyclic reward proof; FSpec FR-412-AC-45's exact mixed-root markers retain their declared admission. With an initial state and no admitted `over` instance, the outcome is `NoInstance` as "Instancing outcomes" states. | Test |
| FR-201-AC-39 | A live state s has actions a with probabilities (self,target,fail)=(1/2,1/5,3/10) and b with (1/2,2/5,1/10). With target value 1 and false-terminal fail value 0, the new profile accepts minimum 2/5 under AtLeast 2/5 and maximum 4/5 under AtMost 4/5, with rank(s)=1 and boundary ranks 0. Minimum AtLeast 1/2 and maximum AtMost 3/4 reject ThresholdMissed. Changing an otherwise matching actual action probability, omitting a source action from the extremum or replacing separate actions by their averaged distribution cannot verify the old vector. Separately let S choose A=(1/2 fail,1/2 T) or B=(1/4 fail,3/4 T), and let T step to target with probability 2/3 and S with 1/3. Minimum (vS,vT)=(2/5,4/5) and maximum (2/3,8/9) accept with rank(S)=rank(T)=1 and boundary ranks 0: S progresses only to value-zero fail, while its positive successor T has equal rank. | Test |
| FR-201-AC-40 | For wait-to-self versus go-to-target, the actual minimum is 0. A bogus minimum v(s)=1/2 satisfies Bellman equality but rejects RankBroken because wait supplies no lower-rank successor, even though go does. For wait-to-self versus attempt to target/fail with probabilities 4/5 and 1/5, the maximum is 4/5: bogus v(s)=9/10 is a Bellman fixed point through wait but rejects RankBroken because only the nontight attempt progresses; at v(s)=4/5 the tight attempt and rank 1 accept under AtMost 19/20. Zero-valued live minimum states require a closed zero-support action; maximum zeros require all action supports to remain zero. Lower-rank value-zero successors count, but probability-zero successors do not. | Test |
| FR-201-AC-41 | AC-39/40 valid documents round-trip canonical bytes through a fresh checker without analyzer/provider linkage. Target/non-target-terminal boundaries, stopped targets/coverage and complete full-key bindings are independently checked. Wrong objective/identity, malformed rational/JSON/key data, duplicate/missing/out-of-order values or ranks, extra after-target rows, model-only keys, false Bellman values, zero support and rank progress prevent acceptance with the specified rule/locus. A valid post-target cycle alone does not add certificate rows. Earlier profile bytes/verdicts and eligible producer preferences remain unchanged. | Test |
| FR-201-AC-42 | Actual pre-cancellation and phase-observed Requested/Deadline or byte/state/edge/work/storage/representation/arithmetic exhaustion during original/stopped admission, raw/internal/full keys, all-action and draw reconstruction, min/max sums, zero-support and progress checks retain their real typed cause without an accepted truth. Undefined predicates/workload or source refusals are not coerced to zero or dropped actions. Fairness, workload selection, rewards, timed/general temporal, pending multi-post, multiple-initial/binding, non-exact or refutation requests issue no new-profile proof. With an initial state and no admitted `over` instance, the outcome is `NoInstance` as "Instancing outcomes" states. Existing source thresholds 0/1 stay refused and no new min-AtMost/max-AtLeast syntax is added. | Test |
| FR-201-AC-43 | A non-B s chooses actions a or b, each with self/B probabilities 1/2 and 1/2 and costs R=1 or R=2 on both draws respectively. The new cyclic MDP reward profile accepts minimum V(s)=2 under Every AtLeast 2 and maximum V(s)=4 under Every AtMost 4, with V(B)=0 and ranks (s,B)=(1,0). Bounds 5/2 and 7/2 respectively reject ThresholdMissed. Distinct action costs cannot be averaged despite identical successor distributions. Changing entry-B draw R changes the required value; actual unit conversion accepts an equivalent bound, while a foreign dimension-equivalent UnitId refuses objective mismatch. | Test |
| FR-201-AC-44 | For WAIT self R=0 versus GO to B R=1, minimum V(s)=1 accepts with rank 1. Bogus minimum V(s)=0 or 1/2 satisfies Bellman equality through WAIT but rejects RankBroken because no tight action progresses. Maximum is infinity: no finite native document is emitted, and bogus maximum V(s)=1 rejects RankBroken despite Bellman equality. A zero-cost positive-exit retry accepts V(s)=0 with positive rank at bound 0; rank 0 rejects. Non-B terminals and closed zero-cost classes have infinity and cannot pass vacuous universal progress. With a safe GO action of cost 1 and another action to an infinite non-B trap, the minimum accepts exact value 1 with the trap represented by an independently checked positive-infinity marker; omitting or moving that marker rejects. | Test |
| FR-201-AC-45 | AC-43/44 documents round-trip canonically through a fresh checker without analyzer/provider linkage. Entry-B cost is counted once, initial B has V/rank zero, and an otherwise admitted post-B cycle adds no rows or costs. Wrong checked reward/model/unit, targets, optimization/profile, identity or binding; changed actual draw R; false values/progress; malformed rational/JSON/full-key data; missing/duplicate/out-of-order/extra rows, omitted or misplaced infinity markers, and model-only keys prevent acceptance under the precise existing rule/locus. Old acyclic and DTMC bytes/verdicts, producer preferences and sealed acceptance remain unchanged. | Test |
| FR-201-AC-46 | Actual pre-cancellation and phase-observed Requested/Deadline or byte/state/edge/work/storage/representation/arithmetic exhaustion during original/stopped admission, actual raw/internal/full keys, all-action/draw/B/reward/unit reconstruction, exact sums, tightness and universal/existential progress preserve the typed cause without accepted truth. Earlier model/negative-reward refusal and deferred undefined or unsupported evaluation are not coerced to zero or omitted actions. Unsupported shape/fairness/workload/timed/multi-post/refutation forms issue no new-profile proof; exact positive infinity uses FR-412's checked marker and is not treated as an unsupported form. With an initial state and no admitted `over` instance, the outcome is `NoInstance` as "Instancing outcomes" states. No new bound directions or full all-expansion memory qualification are claimed. | Test |
| FR-201-AC-56 | A `Health` chain whose `ok` state stays `ok` with `9/10` per step and otherwise moves to a fault state: `probability >= 0.75 [always[0,2] holds(ok)]` under its workload settles `proved`, `ExactValue{81/100}`, with a `reachability/v1` bounded document whose undecided keys (remaining horizon 2 and 1) have values `81/100` and `9/10` and ranks 2 and 1, whose `targets` are the accepting decided keys after position 2, and which `fsl-probability-check` accepts; the fault state is a rejecting decided key with value 0, and a variant whose fault state is terminal closes by false extension with the same values. The value `81/100` replaced by `9/10` is rejected `InequalityFails` at the initial key. | Test (TC-636) |
| FR-201-AC-47 | The bounded fair profile admits the exact Every/minimum AtLeast and maximum AtMost slice with nonempty checked weak/strong whole/each operation fairness; horizon zero and transported 0/1 values work with interior source bounds. The fair and unfair bounded fixture both have minimum 24/25, while fair result/objective retain the exact checked set. Fairness-empty documents retain existing bytes. Unsupported shapes and zero instances emit no new-profile proof. | Test |
| FR-201-AC-48 | Canonical fairness records reuse the closed shared operation target and independently match the resolved checked set, including inherited declaring identities and whole/each receiver semantics. Authored reorder/duplicate spellings normalize identically; missing, extra, changed-kind/granularity/model/name, duplicate or out-of-order records and malformed/foreign targets cannot establish the claim. Distinct weak/strong constraints are retained. | Test |
| FR-201-AC-49 | Independent bounded reconstruction checks exact targets, optimization, complete FR-196 keys (the original eight-member form for this profile, which has no reset process), actual monitor context and remaining-horizon ranks without producer linkage. Wrong identity/binding/receiver, goal, monitor, horizon, values/ranks, coverage or canonical transport cannot be accepted, with existing precise rule/locus. Numeric invariance introduces no fair-MEC, policy, key member or new vacuity outcome. | Test |
| FR-201-AC-50 | Actual Requested/Deadline cancellation and byte/state/edge/work/storage/representation/arithmetic exhaustion during checked fairness/source declaration intake, structural identity traversal/encoding, canonical writing, raw/full-key admission and independent graph/arithmetic/rank checking retain typed causes without accepted truth. Earlier source refusals and unsupported/undefined evaluation remain distinct. External transition/private-reader and ordinary interpreter allocation boundaries are not claimed qualified. | Test |
| FR-201-AC-51 | `fsl-probability-check`, run as a separate process with no `fsl-analyze` linkage, accepts an EN-5 `Exact` certificate for FR-201-AC-1, `Lower` and `Upper` certificates for a value-bounds proof of a cyclic DTMC eventual claim (FR-1042-AC-1), a `LongRun` certificate for FR-201-AC-27, an unbounded fair eventual `Exact` certificate over a cyclic MDP (FR-1041-AC-5), a finite-horizon quantile certificate under every scheduler (FR-1043-AC-6) and a digital-clock certificate for FSpec FR-421-AC-1, each read from its bytes with the byte provision of an emitted package; each with one value altered is rejected with its FR-201 rule and locus. | Test (TC-2065) |
| FR-201-AC-52 | Over FSpec FR-407-AC-18's model, written as an `on each (x: T) when (g)` claim, EN-5 emits for `probability >= rational(1, 2)` over every scheduler an `Optimum` `Conditional` certificate (`post` 1 and `1/2` at the two first activating states, `reset` `1/2` at the initial state with policy `b`) that `fsl-probability-check` accepts with side `AtLeast`; with `reset`'s initial value `1/4` it is rejected `InequalityFails` at the initial state with `part` `reset`, and for `rational(3, 5)` `ThresholdMissed`. Under the workload choosing both actions with `1/2` each, the `Ratio` certificate (numerator `3/8`, denominator `5/8`) is accepted at `rational(3, 5)`; with the denominator replaced by 1 it is rejected `InequalityFails` with `part` `denominator`. | Test (TC-3061) |
| FR-201-AC-53 | Over the variant where `g` is unreachable, a `Vacuous` certificate is accepted under both scheduler clauses, and over the model itself it is rejected `InequalityFails` at the initial state; a `Conditional` certificate without `conditional` is rejected `Malformed` naming `conditional`, one whose `mode` is `"workload"` `Malformed` naming `mode`, a `Ratio` certificate offered under every scheduler `Malformed` naming `mode`, and a `Ratio` certificate whose `numerator` is a `Lower` certificate `Malformed` naming `numerator`. | Test (TC-3061) |
| FR-201-AC-54 | Over FSpec FR-407-AC-18's model with the further action `stay` at `s0` (FR-196-AC-16), for `probability >= rational(1, 2)` over every scheduler, the `Optimum` certificate whose `reset` has `x(s0) = 1/2`, `x` at the state after `a` from which `g` is unreachable `1/2`, policy `b` at `s0` and ranks 1 and 2 is accepted: under `stay` and `Reset`, `1/2 <= 1/2`, under `a`, `1/2 <= 1/4 + (3/4)(1/2) = 5/8`, under `b`, `1/2 <= 1/2`. A `reset` with `x(s0) = 0` and policy `stay` is rejected `RankBroken` at `s0` with `part` `reset`, since `stay` has no successor of smaller rank; with policy `b` it is rejected `InequalityFails` at `s0`, since `F_b(x) = 1/2`. So the improper value 0 is never certified. For `<= rational(9, 10)` the `reset` with `y(s0) = 1` and policy `a` (`1/4 + (3/4)(1) = 1`) is accepted and the claim is refuted. | Test (TC-3061) |
| FR-201-AC-55 | On FR-201-AC-54's `stay` model, for `<= rational(9, 10)` over every scheduler, an `Optimum` certificate whose `reset` has `y(s0) = 1/2`, policy `b` and no row for the state `u` after `a` from which `g` is unreachable is rejected `Malformed` at `values` and proves nothing. Read with `u` as 0, it would pass `F_a(y) = 1/4 <= 1/2`, although the true maximum is 1. With `u` at `1/2` it is rejected `InequalityFails` at `s0` with `part` `reset` (`F_a(y) = 5/8`). Without a fairness set, a `Randomized` `reset` policy entry is rejected `Malformed` at `policy`. | Test (TC-3061) |
| FR-201-AC-57 | Over the engines `Coin` model (initially tails, as in its `data/coin-tails.json`; `flip` sets heads or tails with equal weight), with the `ev` profile under every scheduler on origin, `probability <= 0.5 [ holds(c.heads) ]` is admitted as `eventually[0,0] holds(c.heads)`: position 0 decides rejection, the maximum is `ExactValue{0}`, `targets` is empty, the initial key has value 0 and rank 0, `fsl-probability-check` accepts the `reachability/v1` `Exact` document with side `AtMost`, and the item settles `proved`. Over a fixture the test authors, the same `Coin` model with its one coin initially heads (the examples supply no such fixture), `probability >= 0.5 [ holds(c.heads) ]` decides acceptance at position 0, `targets` is the initial key, the minimum is `ExactValue{1}` with rank 0, the document is accepted with side `AtLeast`, and the item settles `proved`. For each claim, the verdict, optimization, target and decided structure, values, ranks and settlement equal those of the same claim spelled `eventually[0,0] holds(c.heads)`. The initial value replaced by `1/2` is rejected `InequalityFails` at the initial key under either spelling. No new profile string or document member appears. | Test (TC-3195) |
| FR-201-AC-58 | Workload chain: `s` satisfies P and moves to `t` and to `u` with `1/2` each; `t` does not satisfy P and returns to `s`; `u` satisfies P and loops at `u`. `always holds(P)` has value `1/2`. For `probability >= 1/2` the checker derives the rejecting union `{t}` and accepts the `cyclic-dtmc-state-predicate/v1` document with targets `{t}`, values `s = 1/2`, `t = 1`, `u = 0` and ranks 1, 0, 0, since `1/2 <= 1 − 1/2`. For `probability <= 1/2` it derives the accepting union `{u}` and accepts targets `{u}`, values `s = 1/2`, `t = 0`, `u = 1`, ranks 1, 0, 0. Both accept at equality. The same documents for `>= 3/5` and `<= 2/5` reject `ThresholdMissed` at `s`. `t` absorbs despite its return to `s`. Values `s = 1`, `t = 1`, `u = 1` under targets `{t}` satisfy harmonic equality at `s` but reject `InequalityFails` at `u`, whose all-P component accepts and is outside the union. A document with empty targets and every value 0 offered for `<= 2/5` refuses objective mismatch before any row check. | Test |
| FR-201-AC-59 | Workload chain: `s` satisfies A and not B and moves to `b` with `1/4`, to `n` with `1/4` and to `c` with `1/2`; `b` satisfies B and not A and `n` satisfies neither, and each returns to `s`; `c` and `d` satisfy A and not B and alternate deterministically. `holds(A) until holds(B)` has value `1/4`. For `probability >= 1/4` the checker classifies `{c, d}`, which holds no decided state, as rejecting and derives the rejecting union `{n, c, d}`; it accepts targets `{c, n}`, values `s = 3/4`, `b = 0`, `c = 1`, `n = 1` and ranks 1, 0, 0, 0, with no row for `d`, which is reachable only through `c` (`3/4 <= 3/4`). For `probability <= 1/4` it accepts targets `{b}`, values `s = 1/4`, `b = 1` and 0 at `n`, `c` and `d`, rank 1 at `s` and 0 elsewhere. The valid documents at `>= 3/10` and `<= 1/5` reject `ThresholdMissed` at `s`. Separately, the `>= 1/4` document with rank 2 at `s`, checked at `>= 1/4`, rejects `RankBroken` at `s`. For the false claim `probability >= 1/2`, a producer document with targets `{n}` and harmonic values `s = 1/4`, `n = 1`, `b = c = d = 0`, whose initial value would pass `1/4 <= 1/2`, refuses objective mismatch because the checker derives `{c, n}`. | Test |
| FR-201-AC-60 | Every scheduler: `s` satisfies P with actions `a`, to terminal P state `g` with `3/4` and to `f` with `1/4`, and `b`, to `s` with `1/2`, `f` with `1/4` and `g` with `1/4`; `f` does not satisfy P and returns to `s`. The minimum of `always holds(P)` is `1/2` and the maximum `3/4`. For `probability >= 1/2` the `cyclic-mdp-state-predicate/v1` document with optimization `maximum`, targets `{f}`, values `s = 1/2`, `f = 1`, `g = 0` and ranks 1, 0, 0 is accepted: `Q_a = 1/4`, `Q_b = 1/2` is tight and reaches `f` of rank 0, and `1/2 <= 1/2`. For `probability <= 3/4` targets `{g}`, values `s = 3/4`, `g = 1`, `f = 0` and ranks 1, 0, 0 are accepted: `Q_a = 3/4` is tight, `Q_b = 5/8`. `>= 3/5` and `<= 7/10` reject `ThresholdMissed`. The single-policy value `s = 1/4` of action `a` under targets `{f}`, offered for the false claim `>= 3/4`, rejects `InequalityFails` at `s` since `Q_b = 3/8`. Rank 0 at `s` in the `<= 3/4` document rejects `RankBroken` at `s`. A `workload` optimization refuses objective mismatch. | Test |
| FR-201-AC-61 | Every scheduler, end components: (i) `s` satisfies A and not B with actions `wait`, to `s`, and `go`, to a B state `b`. For `probability >= 1/2 [holds(A) until holds(B)]` the checker derives the end component `{s}` under `wait` as rejecting, since it holds no decided state, so the only row is the initial target `s` with value 1 and rank 0, and the document rejects `ThresholdMissed` (`1 > 1/2`), as the minimum is 0. A producer document with empty targets and values `s = 0`, `b = 0`, which satisfies maximum Bellman equality, refuses objective mismatch. (ii) `ok` satisfies P with actions `stay`, to `ok`, and `leave`, to `down`; `down` does not satisfy P and returns to `ok`. For `probability <= 1/2 [always holds(P)]` the checker derives `{ok}` under `stay` as accepting, so `ok` is the only row with value 1 and rank 0 and the document rejects `ThresholdMissed`; empty targets with values 0 refuse objective mismatch. For `probability >= 1/2` the targets are `{down}`; values `ok = 1`, `down = 1` with ranks 1, 0 reject `ThresholdMissed`; here `ok` lies in the accepting end component `{ok}` outside the union yet has value 1 and rank 1 through `leave`. Values `ok = 0`, `down = 1` with ranks 0, 0 reject `InequalityFails` at `ok`, since `Q_leave = 1` breaks maximum Bellman equality. | Test |
| FR-201-AC-62 | With `options.exact_probability_evidence` explicitly set to `expanded`, EN-5 settles AC-59's `probability >= 1/4` and AC-60's `probability >= 1/2` claims `proved` with their exact values and emits the AC-59 and AC-60 documents, which round-trip byte for byte and which `fsl-probability-check` accepts in a process with no `fsl-analyze` linkage; neither claim settles `unsupported` because of its cycle. An acyclic until or always subject keeps `state-predicate/v1` bytes and verdicts; a cyclic subject's document offered under `state-predicate/v1` is unsupported. Changing `event`, `optimization`, `fairness` or `profile`, a foreign identity, a model-only key, a foreign binding, missing, duplicate, extra or out-of-order rows, nonreduced rationals or noncanonical bytes prevent acceptance with the existing rule and locus. Every admitted initial state is covered and compared according to FR-203-AC-23. Fairness, clocks, rewards, nested, bounded or event-predicate forms, multiple bindings, an unresolved workload and `lower`, `upper` or interval documents issue no proof in these profiles. | Test |
| FR-201-AC-63 | Pre-cancellation, Requested or Deadline cancellation and byte, state, edge, work, storage, representation and arithmetic exhaustion during original admission, classification-graph construction, end-component and bottom-component decomposition, certificate-graph construction, predicate evaluation, full-key materialization, Bellman or harmonic sums and rank passes over AC-59 and AC-60 preserve the actual typed cause with no accepted truth or proof. An undefined predicate is not read as false. | Test |
| FR-201-AC-64 | FR-201-AC-58's chain over every scheduler, each live state having one semantic enabled distribution. For `probability >= 1/2 [always holds(P)]` the `cyclic-dtmc-state-predicate/v1` document with optimization `maximum`, targets `{t}`, values `s = 1/2`, `t = 1`, `u = 0` and ranks 1, 0, 0 is accepted, and for `probability <= 1/2` the document with optimization `maximum`, targets `{u}` and AC-58's accepting-union values and ranks is accepted. Either document with optimization `minimum` or `workload` refuses objective mismatch. EN-5 settles both claims `proved` and emits the DTMC profile, not `cyclic-mdp-state-predicate/v1`, for this subject. | Test |
| FR-201-AC-65 | FR-201-AC-59's `probability >= 1/4 [holds(A) until holds(B)]` claim, whose exact violated quantity is `3/4`, with `max_rational_bits` 1 settles `Incomplete(LimitReached{MaxRationalBits, 1, exact_prob.max_rational_bits})` with no certificate and no truth value, and not `proved`, `unsupported` or `failed`; EN-5 emits no FR-1042 document for it. With the default setting the claim settles `proved` as in FR-201-AC-62. | Test |
| FR-201-AC-66 | FR-1042-AC-1's chain with the partial lower document of FR-1042-AC-18 is accepted by a fresh checker both at `max_states` 2 and at default limits, with initial value 7/16. A target reachable only after an unnamed successor is absent from this document's target set under either setting; omitting a target in the named-state scope refuses objective mismatch under both settings. | Test |
| FR-201-AC-67 | A claim-side lower naming two rows and reaching a third unnamed successor is admitted at `max_states` 2 and stops at 1. Edges to unnamed successors consume `max_edges`; setting it below the reconstructed edge count stops the check. The same document offered as a counterpart retains whole-product limits. | Test |
| FR-201-AC-68 | A claim-side expected-reward lower over an acyclic named prefix accepts with the same finite initial lower value at its named-row state limit and at default limits even when an unnamed continuation contains a cycle or a non-target terminal. Naming that continuation invokes the profile's acyclicity or terminal restriction; an Exact or upper document retains whole-graph admission. | Test |
| FR-201-AC-70 | FR-199-AC-2's `Avail2`: `up` (P) steps to `up` with 1999/2000 and to `down` with 1/2000; not-P `down` chooses `repair_fast` (to `up` 9/10, `down` 1/10) or `repair_slow` (to `up` 1/2, `down` 1/2). The checker derives the single MEC `{up, down}` with both repairs staying. Minimum: component value and gain 1000/1001, bias `up` 0 and `down` -2000/1001 (`repair_slow` tight; `repair_fast` gives -1200/1001 >= -2000/1001), V(up) = V(down) = 1000/1001, both ranks 0; it accepts Every AtLeast 999/1000 and AtLeast 1000/1001, and AtLeast 1001/1002 rejects ThresholdMissed. Maximum: value and gain 1800/1801, bias `down` -2000/1801 (`repair_fast` tight; `repair_slow` gives -2800/1801 <= -2000/1801), V 1800/1801; it accepts Every AtMost 1800/1801, and AtMost 999/1000 rejects ThresholdMissed. A minimum document carrying the maximum's component (value and gain 1800/1801, bias `down` -2000/1801) rejects InequalityFails at `down`, since -2000/1801 > -2800/1801 under `repair_slow`; one carrying the equal-weight workload value 1400/1401 as value and gain, with the bias -2000/1401 that satisfies `up`, rejects InequalityFails at `down` (-2000/1401 > -2400/1401). | Test (TC-3190) |
| FR-201-AC-71 | `Loop`: P state `c1` has `stay` to not-P `c2` and `quit` to P-terminal `g` with 3/4 and not-P-terminal `f` with 1/4; `c2` steps to `c1`; initial `c1`. The checker derives MECs `{c1, c2}` (staying actions `stay` and `c2`'s step, `quit` leaving), `{g}` and `{f}` (terminal stutter), with rho 1/2, 1 and 0 and biases `c1` 0, `c2` -1/2 (choose the fixture's canonical key order `c1` before `c2`). Minimum: V(c1) = V(c2) = 1/2, V(g) = 1, V(f) = 0, every state in S with rank 0; it accepts Every AtLeast 1/2 and AtLeast 2/5, and AtLeast 3/5 rejects ThresholdMissed. Maximum: V(c1) = V(c2) = 3/4 through `quit`, S = {g, f}, ranks c1 = 1, c2 = 2; it accepts Every AtMost 3/4 and AtMost 4/5, and AtMost 7/10 rejects ThresholdMissed. | Test (TC-3190) |
| FR-201-AC-72 | In AC-71, the bogus maximum V(c1) = V(c2) = 1 and the bogus minimum V(c1) = V(c2) = 0 satisfy every Bellman equation through the `stay` cycle but leave c1 and c2 outside S with only the cycle tight, so each rejects RankBroken at c1 when rank(c1) <= rank(c2) and otherwise at c2. Giving component `{c1, c2}` value and gain 3/4 (so c1 and c2 would join S) rejects InequalityFails in the component check before V is read: with bias c2 = -3/4 at c1, with c2 = -1/4 at c2. | Test (TC-3190) |
| FR-201-AC-73 | In AC-71, a producer-supplied component list that omits `{c1, c2}` (treating c1 and c2 as transient) with minimum V(c1) = V(c2) = 3/4 and ranks c1 = 1, c2 = 2 satisfies every offered Bellman and rank condition, yet would prove a false Every AtLeast 3/4 (true minimum 1/2); it rejects InequalityFails at the first key of `{c1, c2}` by the partition check. Splitting `{c1, c2}` into `{c1}` and `{c2}`, or adding `g` to it, rejects InequalityFails at the smallest differing key. AC-70/71 documents round-trip canonically through a fresh checker without analyzer/provider linkage; a `policy` member, missing or extra rows, wrong objective, identity or binding, and model-only keys prevent acceptance with the specified rule/locus. | Test (TC-3190) |
| FR-201-AC-74 | The AC-71 claims written `using` the event-position false-extension profile settle the same values and accept the same documents as under the infinite-trace profile: terminal `g` keeps value 1 by stutter rather than 0 by false extension. A workload long-run claim under that profile likewise uses the DTMC profiles (FR-201-AC-27's chain accepts at 1800/1801). Neither settles `unsupported`/`not-yet-implemented` for its profile. Weighted or fair every-scheduler, timed, multi-post and multiple initial/binding claims emit no MDP long-run document; pre-cancellation and exhaustion during MEC refinement or exact sums retain their typed cause with no accepted truth; with an initial state and no admitted `over` instance, the outcome is `NoInstance` as "Instancing outcomes" states. | Test (TC-3190) |
| FR-201-AC-75 | For a checked root `holds(c.heads)` with no temporal operator, `QualifiedBoundedMonitor::supports` and `QualifiedBoundedMonitor::supports_observations` both return true under the event-position false-extension profile and both return false under the infinite-trace profile. Under the event-position profile the monitor's initial canonical monitor-state key and decided verdict for the tails and heads initial observations equal those of `eventually[0,0] holds(c.heads)` apart from the checked formula context. For a temporal clause whose formula is a root `holds(c.heads)`, `bounded_shape` and `closure_shape` return what they return without this reading (no bounded shape), and `BoundedTranslation::clause` over an origin clause under the infinite-trace profile still refuses it `NotTranslated`. | Test (TC-3195) |
| FR-201-AC-76 | Over the `Link` model under `Even` with a start snapshot holding `m` undelivered and `n` delivered, the `on-each-reachability/v1` `Ratio` document for FR-875's claim `E` has, at `m`'s initial key, `numerator` `391/400` and `denominator` `1` (`m` activates at position 0) and, at `n`'s initial key, `0` and `0` (`n` never activates); at `rational(9, 10)` the checker accepts it with `m` the one compared instance (`391/400 >= 9/10`) and `n` vacuous, and at `rational(99, 100)` it rejects `ThresholdMissed` at `m`'s initial key with no `part` (`391/400 < 99/100`). | Test (TC-3208) |
| FR-201-AC-77 | Over a start snapshot holding only `n` (delivered), the `Ratio` document built over that snapshot, whose rows are `n`'s with `numerator` `0` and `denominator` `0` at `n`'s initial key, is rejected `InequalityFails` at `n`'s initial key with no `part`, and the `Vacuous` document of the profile (`values` `[]`, `conditional` `{mode: "vacuous"}`, the same `objective`) is accepted on the side of a proof. Over AC-76's snapshot the `Vacuous` document is rejected `InequalityFails` at `m`'s initial key with no `part`, since `m` activates. | Test (TC-3208) |
| FR-201-AC-78 | Over AC-76's snapshot, the document with `numerator` `1/2` at `m`'s initial key is rejected `InequalityFails` at `m`'s initial key with `part` `numerator` (the part's conditions run before the threshold); the document with `denominator` `1/2` there is rejected `InequalityFails` at `m`'s initial key with `part` `denominator`; and the document whose `numerator` ranking is `0` at `m`'s initial key is rejected `RankBroken` at that key with `part` `numerator` (a rank of 0 leaves no successor of smaller rank, whatever ranking the part otherwise uses). | Test (TC-3209) |
| FR-201-AC-79 | Over AC-76's snapshot, a `numerator` part that omits the row of `m`'s initial key, repeats it, lists two rows out of ascending order, or adds a row for a key the checker did not rebuild is rejected `Malformed` at `CertificateMember` `numerator`, and the same fault in the `denominator` part is rejected `Malformed` at `CertificateMember` `denominator`, before any arithmetic. | Test (TC-3209) |
| FR-201-AC-80 | A `Ratio` document of the profile offered for FR-875's claim under every scheduler is rejected `Malformed` at `mode`; a claim of the on-each form over a cyclic continuation graph, with authored fairness or over a timed subject is not admitted by this profile: no `on-each-reachability/v1` document is written or accepted for it. | Test (TC-3209) |
| FR-201-AC-81 | In FR-196's cap-2 no-operation timed oracle, whose single initial root has no reset process, let T, V and J be the complete non-clock state, actual time UnitId and actual clock identity that FR-196 rederives, and let β be the actual FR-181 typed reference of the admitted `over` object whose clock the checked predicate reads. The complete canonical initial product key is K0=`["filament.probability-product-key/v1",β,null,null,["filament.simulation.state-key/v1",["digital",T,V,"1",[[J,"0","2"]],null,"running"]],null,null,null]`; K1 and K2 retain β, with clock values `"1"` and `"2"` and tail `"idle-delayed"`. The absent reset, activation, monitor, accumulator, pending and deadline members are actual null; J's receiver is the bound clock object. The finite maximum-side `MeanTime` Lower document has `values` `(K0,5 ms),(K1,4 ms),(K2,3 ms)`, `ranking` `(K0,3),(K1,2),(K2,1)`, deterministic EnterIdleDelay at K0 and IdleDelay at K1, and the geometric policy IdleDelay with probability 3/4 and IdleObserve with probability 1/4 at K2. This 5 ms is the policy's finite expectation and a lower bound on the supremum, not a minimum or finite exact maximum. `fsl-probability-check` accepts the document in counterexample role for the original `expected elapsed until holds(G) <= 3 ms` item, retaining its Maximum objective. Each route derives its own checked claim identity and β, without assuming source and package claim node keys coincide. | Test |
| FR-201-AC-82 | On AC-81's graph each pretarget row has positive rank and at least one positive-probability successor in the offered policy support has smaller rank, counting an independently rederived goal-observation edge as terminal rank 0 even when its target has the same physical key. Other supported successors may retain rank: K2's geometric IdleDelay self-loop is accepted. The checker independently validates almost-sure first observation and the original infinite continuation's TS-5 observation/time progress, without absorbing the goal for that continuation check; the AC-81 Lower document is accepted in its counterexample role. | Test |
| FR-201-AC-83 | On AC-81's document, omitting the `ranking` member rejects `Malformed` at `CertificateMember("ranking")` before graph enumeration. | Test (TC-639) |
| FR-201-AC-84 | On AC-81's document, changing only K0's rank from 3 to 2 while K1 remains rank 2 rejects `RankBroken` at K0, the initial pretarget key and first failing key in canonical order. | Test (TC-639) |
| FR-201-AC-85 | Over a subject with an empty `initial` list, the document form called with a document of another item's identity refuses `IdentityMismatch`, and with truncated bytes refuses `Malformed`; with a well-formed document of the claim's identity, whatever its kind, it returns `NoInitialState`, the wire form returns `CertificateCheck::NoInitialState`, and `fsl-probability-check` writes `status` `no-initial-state`. Over a subject with an initial state and no admitted key the three give `NoInstance` and `no-instance`. | Test (TC-3241) |
| FR-201-AC-86 | The wire form, the document form and `fsl-probability-check`, given a well-formed document of the claim's identity, refuse `RequiresBound` over a subject with a universe missing and an empty `initial` list, never returning `NoInitialState`; and refuse `invalid_runtime_input/conflicting-identity` over records typing `c` as `Animal` in `animals` and `Dog` in `dogs`, never accepting or rejecting the document. | Test (TC-3241) |
| FR-201-AC-87 | A claim occurrence with ordinal `u32::MAX + 1` cannot acquire the same O-09 `ObligationIdentity` as the occurrence at ordinal `u32::MAX`; construction returns a typed overflow refusal. | Test (TC-3243) |
| FR-201-AC-88 | A clock-reading expected-elapsed lower uses an observation-edge boundary of value and rank zero whenever the checked goal holds after that observation, including a no-op discrete step returning to a physical key first reached by an unobserved delay. The no-operation prefix of AC-81 retains initial lower 1. Adding an enabled no-op observation at x=1 gives remaining lower 0 at that running key; changing that row to 1 is rejected `InequalityFails` there by a fresh checker. A goal already true initially gives lower 0 and a positive initial lower is rejected `InequalityFails` at the initial key. The original policy continuation is still checked without absorption. | Test |
| FR-201-AC-89 | The clock-reading expected-elapsed observation-aware profile admits only digital `lower` documents. A structurally valid `exact` or `upper` document for that clock-reading item returns unsupported, never an accepted value. Existing complete non-clock expected-elapsed profiles retain their admission and checking rules. | Test |
| FR-201-AC-90 | When the source-backed checker returns an original-subject admission failure, `fsl-probability-check` reports `refused` for native `Refused`, and `stopped` for native `Incomplete` or `Fault`, preserving the original diagnostic in `reason`. It emits no accepted evidence, invented numeric limit or certificate locus for that failure. | Test |
| FR-201-AC-91 | When probability evidence is explicitly requested, an exact DTMC expected-reward document covering finite and independently established positive-infinite roots retains FR-412-AC-45's acceptance and all-row value checks. A no-workload every-scheduler subject is admitted by producer and checker only after each independently checks at most one actual distribution per original state; a genuinely nondeterministic original state retains `Unsupported` for this profile. Its finite-valued non-target rows still need positive properness ranks with a positive-probability edge to a smaller finite rank, including zero-valued rows; changing such a rank to zero rejects `RankBroken` at that row. Missing or extra ranking rows reject `Malformed` at `ranking`; wrong infinity markers retain `InequalityFails`. An original requested cancellation or deadline stop in the actual finite-region `Progress` phase yields no acceptance and preserves the direct `cancelled` or `deadline` cause. Evidence generation, checking, witness replay and re-exploration use their own applicable limits; charge totals and stop positions need not match. | Test |
| FR-201-AC-92 | A false weighted lower 1/2 on s0 not-P with weight-1 and weight-0 actions to s1 P, and weight-0 s1 to s0, with complete scalar zero evidence, centered gain zero and primary biases (0,1/2), rejects InequalityFails at s1; its mirrored upper rejects there too. A valid MEC where A P offers zero-weight A to B and weight-1 A to C, B not-P returns to A at weight zero, and C not-P goes to B at weight one, proves both directions at 1/2 with primary biases (0,0,-1/2) and a separate zero-cycle potential (0,-1/2), up to canonical normalization. Producer, writer, fresh reader and independent checker agree. Missing/duplicated scalar zero-pair membership, an incorrect auxiliary potential, cancellation and resource stops yield typed nonacceptance; all-zero and all-positive controls retain their existing results. | Test |

## Dependencies

- ADR-028 SP-5, AR-4, CE-1 to CE-7 (CE-7 records the qualified-core
  placement), FS-9; ADR-013 O-09.
- [FR-098](FR-098-execute-a-replay-request.md),
  [FR-196](FR-196-build-the-probabilistic-product.md),
  [FR-200](FR-200-decide-every-scheduler-claims-over-fair-schedulers.md).

## References

- FSpec half, which owns the certificate wire and the checker's conditions:
  FSpec FR-412 (Linear STD-137).
- ADR-029 (owning record of the qualified core and RU-2) is on its own draft
  branch: Linear QSL-390.
- Owning ticket: Linear QSL-371.

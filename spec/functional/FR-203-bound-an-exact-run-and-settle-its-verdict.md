---
id: FR-203
title: "Bound an exact run and settle its verdict"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-741
    type: references
  - target: ix://agent-ix/filament-spec-language/US-023
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-014
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-028
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-069
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-125
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-127
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-201
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-202
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-331
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-412
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-1042
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-621
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-875
    type: references
---
# FR-203: Bound an exact run and settle its verdict

## Description

EN-5's work SHALL be bounded by finite value-size, owner-storage,
discrete-search, live-frame, input-size and time limits that the request
sets, and by direct cancellation (ADR-014 B-5, ADR-028 LM-1 to
LM-3). Reaching one SHALL stop the run and name the budget, its value and
the request setting that raises it. FSL SHALL settle every item routed to
EN-5 as exactly one FR-331 terminal record with ADR-018's verdict kinds and
the numeric `ProofBasis` members `ExactValue` and `ValueBounds` (XV-1 to
XV-7), or the existing value-free `Exhaustive` basis for conditional
vacuity below, never with ADR-024's `measured`. Evidence writing and
independent certificate or witness checking are requested explicitly through
FR-201's item option. Omission runs no independent checker or replay and
writes no proof evidence; it does not weaken EN-5's mathematical acceptance
rules or its checked rejection outcomes when evidence is requested.

## Use case

An operator's exact check of a large model stops at `max_states`. The result
names `max_states`, its value and `exact_prob.max_states`; the operator raises
it and reruns. A completed numeric proof settles `proved` with `ExactValue`
and the least favourable initial state, or a refutation settles `refuted`
from its exact semantic witness. When evidence is explicitly requested,
the result also includes the requested certificate or witness and its
independent check.

## Inputs

```rust
pub struct ExactProbLimits {
        pub model: ModelCheckLimits,      // FR-126: max_states, max_transitions, max_automaton_states, its defaults

    pub max_iterations: u64,          // interval-iteration sweeps; default 1_000_000
    pub precision_bits: u32,          // starting dyadic precision; default 64
    pub max_precision_bits: u32,      // default 4_096
    pub max_rational_bits: u64,       // default 65_536
    pub max_policy_iterations: u64,   // default 10_000
    pub max_witness_paths: u64,       // default 1_024
}
pub enum ExactProbLimit { MaxStates, MaxTransitions, MaxAutomatonStates, MaxIterations, MaxPrecisionBits, MaxRationalBits, MaxPolicyIterations, Time, MaxCandidates, Cancelled }
```

- An EN-5 outcome (FR-197 to FR-200) with its certificate check (FR-201) or
  witness replay (FR-202).

## Outputs

```rust
// ProofBasis gains:
//   ExactValue { value: Rational, reductions: Vec<AppliedReduction> },
//   ValueBounds { lower: Rational, upper: ExtRational, method: BoundsMethod, reductions: Vec<AppliedReduction>, exploration: Exploration },
// Exploration: Complete, or Partial for a lower proof found on a partial product (FR-1042), whose
//   upper is the objective's least upper bound (+∞ for an expected reward) and which has no counterpart
pub enum BoundsMethod { BackwardInduction { precision_bits: u32 }, IntervalIteration { precision_bits: u32, sweeps: u64 } }
// IncompleteCause gains: PrecisionBudget { lower: Rational, upper: Rational }

// UnsupportedCause gains: DelayDistribution (exact evidence over a continuous
//   delay distribution only; FR-204). Zero-weight components (FR-199), strict
//   constraints, form shapes, zero-delay cycles and time-locks (FR-204) settle
//   verdicts.
// ExactEntry belongs to numeric results only; certified conditional vacuity has no numeric entries.
pub struct ExactEntry { pub initial: u32, pub binding: Option<Binding>, pub instance: Option<Binding>, pub value: ExactOrBounds, pub extremum: Option<Extremum> } // Extremum: Min or Max
```

## Behavior

### Budgets

- Each `ExactProbLimits` member SHALL be set by the request, with the
  default above when omitted. Every member's setting name SHALL be
  `exact_prob.` followed by the member name, the `model` members included
  (`exact_prob.max_states`, `exact_prob.max_transitions`,
  `exact_prob.max_automaton_states`), as FSpec FR-411's flat limits object
  names them (FR-255's engine table); the `model` members keep FR-126's
  defaults. FSpec FR-411 owns each limit and its setting name; FSL
  publishes the default values. No member SHALL be fixed by the language, and none
  enters the obligation identity. The method choices the budgets drive
  SHALL be recorded in the result.
- Reaching a budget before the method completes SHALL settle V-7:
  `Incomplete(PrecisionBudget{lower, upper})` when an interval still
  straddles the threshold at `max_precision_bits`, and
  `Incomplete(LimitReached{limit, value, setting})` naming the budget, its
  value and its setting otherwise, unless partial evidence already settles the
  item (FR-202).
- Product search, certificate construction, checking, witness production,
  replay, and undefined-path exploration each use their own limits for the
  discrete work they perform. Search limits retain their semantic meanings
  for states, transitions and rounds; independent checking does not debit the
  product search's counts. A local count stop has no truth value. Cancellation
  and deadline retain their direct stopped causes.

### Certificate-production counts and storage

The passes this section names read a product that is already built: proof
and ranking assembly of a certificate document, the state-event and
eventually-chain passes, the fair-minimum zero states, the admission of a
weighted run's step weights and the subsystem witness base.

- **Visits.** Each pass SHALL enforce its owner-specific discrete count for
  queue entries, document rows, candidate components and (obligation, state)
  checks. State and edge visits use the limit owned by their current search or
  checking phase. Every count is checked before the next visit and a local
  limit stop has no truth value.
- **Component analysis.** Strongly connected component analysis SHALL count
  each state and edge visit against its phase-owned bound. Cancellation SHALL
  be polled during the traversal. EN-5's decision-side refinement and policy
  bottom-component passes use their own outgoing-edge bounds.
- **Storage.** Before retaining a document row or canonical key, the owner
  SHALL reserve its measured bytes against a finite storage limit and release
  them when the retained value is dropped. A failed reservation is a storage
  stop, distinct from a semantic limit or rejection. Temporary working
  collections also have an explicit bound derived from admitted graph size.

### Initial states and instances

- Before it admits the claim's form, builds a product, writes a certificate
  or reads one, EN-5 SHALL decide FR-125's instancing outcomes in FR-125's
  order: `RequiresBound`, `NoInitialState`, `conflicting-identity`,
  `NoInstance`. This holds for every claim form and activation.
- When the subject's `initial` list is empty and no universe is missing,
  EN-5 SHALL report `NoInitialState`, whatever the universes hold.
- When the `initial` list is non-empty and the claim has no instance, since
  its `over` parameter or its `on each` activation type has no admitted key
  (FR-875 "Instances"), EN-5 SHALL report `NoInstance`.
- Neither outcome is a fault (FR-621). EN-5 SHALL settle each as the
  settlement table states, with no runtime diagnostic, verdict, certificate,
  counterexample or numeric entry, and SHALL NOT read the empty set as
  probability zero or as vacuous truth. The causes are FR-125's. Another
  route may refuse for a reason of its own first, as FR-189 and FR-315 state.
- `conflicting-identity` is a request refusal with no terminal record.
- FR-201's certificate checker derives the same outcomes by its own code and
  returns them as FR-201 "Instancing outcomes" states, including which
  refusals of the certificate itself come first.

### Product admission before materialization

- EN-5 SHALL check the remaining `exact_prob.max_transitions` capacity
  before constructing outgoing planned edges for an undecided product
  node. With no capacity remaining it SHALL stop with the existing
  `MaxTransitions` limit before invoking successor construction for that
  node.
- While constructing successors, EN-5 SHALL admit each next edge against
  the remaining transition capacity before materializing that planned
  edge, and each new product-state key against
  `exact_prob.max_states` before constructing or retaining its planned
  target representation. Only the work needed to establish the target key
  and whether it already exists may precede state admission. A target whose key
  already exists consumes no new state slot. The builder SHALL NOT
  construct the complete planned-edge or target vector before applying
  these ceilings. Candidate work needed to discover a key SHALL remain
  bounded by `expansion.max_candidates` and cancellation, even when
  an outer state or transition slot remains.
- A denied state or edge admission SHALL retain the existing typed limit,
  configured bound and `exact_prob.` setting in incomplete settlement;
  it SHALL NOT produce a truth value or broaden engine admission.

### Bounded-always early refutation

- For an origin-activated, finite-horizon `always[0,h] holds(P)` claim with an
  `AtLeast(theta)` bound in FR-202's bounded checked-subject path-set subset,
  EN-5 MAY settle `refuted` before completing the product only when it has a
  exact rejecting-path set for the same package, claim, binding and bound
  workload or deterministic witness scheduler. When replay evidence is
  explicitly requested, FR-202 independently replays the path set; a stopped
  or disagreeing replay preserves its typed outcome. This does not admit claim
  forms, schedulers, fairness, initial states or bindings outside FR-202's
  subset.
- Every candidate path SHALL decide rejection at or before `h`; its exact
  probability SHALL be positive and independently derived. The paths SHALL be
  pairwise disjoint and prefix-free under FR-202. Their aggregate probability
  `R` SHALL be strictly greater than `1 - theta`. An observed false path alone
  SHALL NOT refute the probability bound: it establishes only its own path
  mass, not that the unrepresented mass also rejects. EN-5 SHALL NOT count
  unresolved, unexpanded or unrepresented mass as rejection.
- EN-5 SHALL settle `refuted` only when the exact rejecting-path mass exceeds
  the threshold and all represented paths reject. When evidence writing is
  explicitly selected, the result carries the path set. When supplied-evidence
  checking is selected, FR-202 checks the supplied path set; a rejection keeps
  the typed inconclusive outcome and does not change the mathematical
  threshold.
- Search, path production and independent replay use their phase-owned
  discrete bounds. A limit reached before sufficient rejecting mass is
  established yields the existing typed incomplete cause and no truth value.

### Settlement

The following evidence-specific outcomes apply only when the request
explicitly selects evidence writing or checking under FR-201. Evidence
writing and checking are separate selections. With both omitted, EN-5 does
not construct evidence, invoke FR-201 or FR-202, or write evidence members;
the exact result still follows the mathematical acceptance rules below. A
checking selection checks supplied evidence without requiring this run to
write it. A checked rejection retains its existing `inconclusive` outcome
and typed `CertificateRejected` or replay refusal.
Ordinary evaluation settles exact values, bounds and findings. The checks
that establish the mathematical answer still apply in every mode. A
value-free vacuous proof requires complete exploration with no reachable
activation.

- This conditional-vacuity settlement SHALL apply to every conditional
  reading admitted by FR-201, including bounded quantiles under a workload
  or every scheduler, with or without fairness. When complete exploration
  of such a claim finds no activating state reachable, so its condition has
  probability 0, EN-5 SHALL settle `proved` with the existing `Exhaustive`
  basis. When evidence writing is selected, it emits the item's `Conditional`
  certificate in `Vacuous` mode. When checking is selected, FR-201 checks the
  supplied document and rederives absence of reachable activation for every
  initial state and binding under the claim's admission rules. The document
  identity is bound to the checked package, subject, claim and binding.
- A vacuous proof SHALL have wire basis `{"type": "exhaustive"}`. A selected
  writer emits its FR-412 conditional certificate (`kind` `conditional`,
  `conditional` exactly `{"mode": "vacuous"}`, empty `values`, no
  conditional parts) as the result's `certificate`. A selected checker
  records its supplied-document result separately as `certificate_check`; an
  accepted check makes the terminal record `Certified`, while no selected
  check leaves the same mathematical proof `Uncertified`.
  It SHALL carry no `ExactValue`, `ValueBounds`, numerical result entries,
  numeric value, bounds, counterpart or generic `evidence` member.
  Settlement SHALL NOT fabricate 0, `0/0`, or any other numerical
  placeholder for an undefined conditional value, or introduce a new basis.
- For an `exhaustive` result, the only permitted emitted certificate SHALL be that
  conditional `vacuous` certificate; all other `exhaustive` results SHALL
  carry neither `certificate` nor `evidence`. A `ratio`, `optimum`, `exact`
  or other certificate SHALL NOT be accepted as the vacuity certificate.
  An `exact-value` basis SHALL still require its valid `Rational` value;
  omission, a scalar zero or a zero denominator SHALL refuse the result
  under FR-331's result contract.
- Partial exploration SHALL NOT establish vacuity. A cancelled or
  limit-stopped build or check SHALL retain its existing typed incomplete
  outcome, with no accepted vacuity evidence or proof record. A certificate
  offered in `Vacuous` mode when activation is reachable SHALL be rejected
  `InequalityFails` at FR-201's locus and settle `inconclusive`,
  `CertificateRejected{rule, at}`. Other malformed certificates, identity
  mismatches and refusals SHALL retain FR-201's existing typed rule and
  locus; none SHALL produce vacuity acceptance.

- The map from EN-5's outcome to `TerminalValue` SHALL be exhaustive, with
  no `_` arm:

| Outcome | FR-331 value | FR-243 basis | `TerminalValue` | O-16 category |
| --- | --- | --- | --- | --- |
| Complete conditional exploration finds no reachable activation | `proved` | `closed-scope` | `Proved{basis: Exhaustive, certification: Certified}` only when a selected check accepts the supplied `Conditional` `Vacuous` certificate; otherwise `Uncertified` | success |
| Exact value on the claim's side | `proved` | `closed-scope` | `Proved{basis: ExactValue{…}, certification: Certified}` only when a selected check accepts the supplied certificate; otherwise `Uncertified` | success |
| Sound interval on the claim's side | `proved` | `closed-scope` | `Proved{basis: ValueBounds{…}, certification: Certified}` only when a selected check accepts the supplied `lower` and `upper` documents, or the partial-product `lower` proof's one document (FR-1042); otherwise `Uncertified` | success |
| `ValueBounds` whose claim-side document is accepted and whose counterpart is rejected (FR-1042) | `inconclusive` | `unsettled` | `Inconclusive(CertificateRejected{rule, at})` with the counterpart's rule and locus | inconclusive |
| A selected check for a complete `ValueBounds` interval has no required counterpart document (FR-1042) | `failed`, diagnostic `runtime_invariant`/`established-invariant-broken` | `unavailable` | `Failed` | failed (ADR-013 O-16 internal failure) |
| The ordinary exact route establishes a strict violation with its concrete finding, including its initial binding, objective and required rejecting mass or undefined evaluation. | `refuted`, with the native finding and any original typed cause | `engine-finding` | `Refuted`, with no independent replay receipt | violation |
| Bound fails, witness replays | `refuted` | `decisive-counterexample` | `Refuted` | violation |
| Undefined evaluation at a state of positive probability, `Undefined` path replays | `refuted`, cause `UndefinedEvaluation{where, cause}` | `decisive-counterexample` | `Refuted` | violation |
| Interval straddles at the budget | `incomplete`, execution `resource-incomplete` | `unavailable` | `Incomplete(PrecisionBudget{…})` | incomplete |
| Another limit reached | `incomplete`, execution `resource-incomplete` | `unavailable` | `Incomplete(LimitReached{limit, value, setting})` (ADR-018 V-7) | incomplete |
| Cancelled through the `Cancel` handle | `incomplete`, `cancelled{source}` | `unavailable` | `Incomplete(Cancelled{source})` (ADR-018 V-7) | incomplete |
| Certificate rejected; replay disagrees or refuses | `inconclusive` | `unsettled` | `Inconclusive(CertificateRejected{rule, at})`, `Inconclusive(ReplayParity)`, `Inconclusive(ReplayRefused)` | inconclusive |
| `NotMarkov`, `DelayDistribution` (FR-204) | `unsupported` | `unavailable` | `Unsupported(cause)` | unsupported |
| `NoInitialState` (FR-125) | `inconclusive`, cause `no-initial-state` | `unsettled` | `Inconclusive(NoInitialState)` | inconclusive |
| `NoInstance` (FR-125) | `inconclusive`, cause `no-instance` | `unsettled` | `Inconclusive(NoInstance)` | inconclusive |

- When evidence writing is selected, a `proved` record carries the emitted
  certificate (FR-201) and a `refuted` record carries the replay witness
  (FR-202) as members of the item's FR-741 result. When checking is selected,
  the result carries a separate receipt for the supplied document. With both
  selectors omitted, neither certificate document nor check receipt is
  written.

### Build refusals and stops

- EN-5 SHALL settle a stop or refusal of FR-196's product build as the
  following table states, by the existing rules for the same kinds
  (FR-127, FR-192):

| Build result | FR-331 value | `TerminalValue` | Rule |
| --- | --- | --- | --- |
| `Stopped(Limit{limit, value})` for `MaxStates`, `MaxTransitions` or `MaxAutomatonStates` | `incomplete`, execution `resource-incomplete` | `Incomplete(LimitReached{limit, value, setting})` with its `exact_prob.` setting name | FR-127 V-7 |
| `Stopped(Cancelled(cause))` | `incomplete`, `cancelled{source}` | `Incomplete(Cancelled{source})` | FR-127 V-7 |
| `UndecidedSuccessor` | `inconclusive` | `Inconclusive(UndecidedSuccessor)` | FR-127 V-6 |
| `Expansion(stop)` naming no limit, an internal failure | `failed`, diagnostic `runtime_invariant`/`established-invariant-broken` | `Failed` | FR-192 |
| `Expansion(stop)` naming no limit, not an internal failure | `failed`, the stop's own `ExpansionStop.cause` as the one diagnostic | `Failed` carrying that diagnostic | FR-192 |
| `Internal(fault)` | `failed`, diagnostic `runtime_invariant`/`established-invariant-broken` | `Failed` | FR-127 |
| `NotMarkov` | `unsupported` | `Unsupported(NotMarkov)` | the `NotMarkov` row above |
| `NotStochastic` (FR-253) | `unsupported`, cause `not-stochastic` | `Unsupported(NotStochastic)` | FR-253 |
| `NotSimulated(EmptyInitial)` | `inconclusive`, cause `no-initial-state` | `Inconclusive(NoInitialState)` | FR-125 |
| `Expansion(stop)` naming `MaxCandidates` | `incomplete`, execution `resource-incomplete` | `Incomplete(LimitReached{limit, value, setting})` with `limit` written `max_candidates` (the `expansion.max_candidates` row's limit name, FR-255), `value` the request's `max_candidates` and `setting` `expansion.max_candidates` | FR-192, FR-255 |
| `Expansion(stop)` naming a search limit | `incomplete`, execution `resource-incomplete` | Shared stop record with the engine setting, bound, needed count, and product search position | FR-192, FR-255 |
| `PredicateRefused(KernelRefused(r))`, `r` not `CheckedInvariant`, or `PredicateRefused(FamilyRefused(code))` | `failed`, the refusal's catalog code and cause as the one diagnostic | `Failed` carrying that diagnostic | FR-100's refusal table |
| `PredicateRefused(Incomplete(i))` | `incomplete`, execution `resource-incomplete` | Shared stop record with the predicate stage's search setting, bound, needed count and current position | FR-255 |
| `PredicateRefused` holding `KernelRefused(CheckedInvariant)`, `NotBoolean`, `KernelUndefined` or `FamilyUndefined` | `failed`, diagnostic `runtime_invariant`/`established-invariant-broken` | `Failed` | FR-127 |
| `Translation(error)` | `failed`, diagnostic `runtime_invariant`/`established-invariant-broken` | `Failed` | FR-127 |
| `Admission(failure)`, `NotSimulated(RequiresBound)` or `NotSimulated(ConflictingIdentity)` | none: a request refusal, returned to the caller | no terminal record | FR-126, FR-196 |

- An undefined read is never a `PredicateRefused` (FR-196 returns
  `ProbBuild::Undefined`), and a checked claim's predicate completes a
  Boolean, so a `PredicateRefused` holding an undefined or non-Boolean
  outcome, or the kernel `CheckedInvariant` refusal, is a broken invariant.
- An automaton translation's own limit stops the build as
  `Stopped(Limit{MaxAutomatonStates, value})`, so a `Translation` error is
  never a reached limit.

- `TerminalValue::category` SHALL map both numeric `ProofBasis` members and
  the certified conditional-vacuity `Exhaustive` outcome to success, and
  proof accounting SHALL count them as proof.
- The record SHALL carry FR-242 truth and an FR-243 basis, and no `measured`
  value. For a numeric result, the basis SHALL state the least favourable
  (initial state, binding) pair; the result SHALL keep one entry per
  activating pair with its value or interval and, over every scheduler,
  whether it is a minimum or a maximum, and, with a fairness set, the set.
  For a conditional numeric result with at least one activating pair, the
  independent certificate acceptance SHALL account for every admitted
  (initial state, binding) pair, either by its checked numeric value or by
  independently established unreachable activation under FR-201's per-key
  rule. Settlement SHALL emit exactly one numeric entry for each activating
  pair and omit every independently checked nonactivating pair, without
  substituting 0, `0/0` or another numerical placeholder. Entries and the
  least favourable pair SHALL retain their actual admitted initial-state
  indices and bindings, including when the only activating index is not 0.
  An entry for a nonactivating pair, a missing activating entry, a duplicate
  entry or any mismatch between entries and accepted activating coverage
  SHALL settle `failed`, diagnostic
  `runtime_invariant`/`established-invariant-broken`, never `proved`.
  Coverage SHALL remain part of the independently checked acceptance,
  derived from the existing certificate values and admitted bindings;
  it SHALL NOT add an external coverage member or change the certificate
  wire shape. If no pair activates, settlement SHALL require the accepted
  `Conditional` `Vacuous` certificate and value-free `Exhaustive` basis
  above, without numerical entries. A certified conditional-vacuity proof
  SHALL retain the same claim and subject identity through that acceptance.
- The obligation identity SHALL bind the subject, the claim, its scheduler or
  `every`, its fairness set and its stated confidence parameters; the
  evidence kind SHALL enter the item's request, not the claim.

## Shared runtime

A probabilistic position SHALL retain objective and scheduler state. Ordered edges keep exact weights and rewards, including repeated destinations. Interruption cannot turn a partial bound into an exact value. See [FR-1097-AC-11](./FR-1097-define-exact-product-row-visitors-and-lifetimes.md).

## Acceptance Criteria

Certificate and witness assertions below apply when the corresponding
evidence writing or checking selector is explicitly enabled. With selectors
omitted, tests assert mathematical settlement without independent evidence
work.

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-203-AC-1 | §15.2 at `5 ms` settles `proved`, `closed-scope`, `Proved{ExactValue{24233/25000}, Uncertified}`, success, with one entry when no check is selected. When checking is selected, a supplied valid `Exact` certificate is accepted and the record is `Certified`; selecting writing independently emits a certificate document. §15.1 with `max_rational_bits` 1,024 settles `Proved{ValueBounds{…, BackwardInduction{64}}, Uncertified}` without a selected check; a selected check consumes supplied FR-1042 `lower` and `upper` documents and certifies after both are accepted. §15.4's `Deliver` settles `refuted` with an entry marked `Min`. Ordinary analysis reports `engine-finding`; requested replay reproduces its witness and reports `decisive-counterexample`. | Test (TC-638) |
| FR-203-AC-2 | FR-197-AC-4's straddling run settles `Incomplete(PrecisionBudget{lower, upper})` with `lower < 99/100 < upper`. §15.3's per-window claim with `max_states` 1,000 stops before the product completes and no partial evidence settles it: `Incomplete(ResourceExhausted)` naming `limits.max_states` and 1,000. A request omitting every limit runs with the defaults above. | Test (TC-638) |
| FR-203-AC-3 | With checking selected, FR-201-AC-1's supplied rejected certificate settles `inconclusive`, `CertificateRejected`, with a separate check receipt and no accepted certification; with replay checking selected, FR-202-AC-2's supplied prefix-duplicated path set settles `inconclusive`, `ReplayParity`. FR-204-AC-3's exponential delay on the exact route settles `unsupported`, `DelayDistribution`. None of these records carries a `measured` value. | Test (TC-638) |
| FR-203-AC-4 | A request whose proof summary holds AC-1's two proofs counts 2 proved items. `P95` with and without stated confidence parameters have different obligation identities, and the same claim requested with `exact` and with a changed `precision_bits` has one obligation identity. | Test (TC-638) |
| FR-203-AC-5 | FR-196-AC-5's refutation settles `refuted`, `Refuted`, category violation, with cause `UndefinedEvaluation{where: 1, cause: absent-key}`. Ordinary analysis retains the finding as `engine-finding`. When selected, FR-202 replays its FSpec FR-413 `undefined-path` evidence (FR-202-AC-24) before reporting `decisive-counterexample`. The claim's threshold plays no part. | Test (TC-641) |
| FR-203-AC-6 | A build stopped at `max_automaton_states` settles `incomplete`, `Incomplete(LimitReached{MaxAutomatonStates, value, exact_prob.max_automaton_states})`; a cancelled build settles `Incomplete(Cancelled{source})`; a build that meets an undecided successor settles `inconclusive`, `Inconclusive(UndecidedSuccessor)`; an expansion stop naming no limit settles `failed`, as an internal fault `runtime_invariant`/`established-invariant-broken` and otherwise with the stop's own cause; an `Internal` refusal settles `failed`. | Test (TC-638) |
| FR-203-AC-7 | The build-result map is exhaustive over `ProductRefusal` and `ClauseOutcome` with no `_` arm. A build stopped at `max_candidates` 2 and one stopped by the predicate stage's visit bound each settle `incomplete` with the shared stop record; neither yields a verdict. A predicate refused `integer_out_of_domain`/`outside-domain` settles `failed`; `NotBoolean`, `CheckedInvariant` and `Translation` each settle `failed`, `runtime_invariant`/`established-invariant-broken`; admission and RequiresBound failures return no terminal record. | Test (TC-1166) |
| FR-203-AC-8 | With certificate writing selected, the `proved` record of FR-203-AC-1 carries its emitted `Exact` certificate; independently, when checking is selected, the supplied certificate is accepted by `fsl-probability-check` in a later process and the terminal record is `Certified`. With neither selected, the same mathematical result is `Uncertified` and carries no certificate document or check receipt. The `refuted` record of FR-203-AC-5 retains its concrete finding in both modes. The independently checked mode reproduces the same witness and retains the replay receipt. | Test (TC-2065) |
| FR-203-AC-9 | A selected check of FR-1042-AC-2's complete `ValueBounds` proof whose claim-side `lower` document `7/16` is accepted and whose counterpart `upper` `7/16` is rejected settles `inconclusive`, `CertificateRejected{InequalityFails, s}`; a selected check handed only the `lower` document for that complete interval fails `runtime_invariant`/`established-invariant-broken`, category failed. A mathematically established complete interval without a selected check remains `proved`, `ValueBounds{7/16, 9/16, …}`, `Uncertified`, with no document required; with `exploration: Partial` and upper 1 it settles `proved`, `ValueBounds{7/16, 1, …}`. | Test (TC-3151) |
| FR-203-AC-10 | The untimed claim `quantile 0.5 of (steps from holds(false) until holds(true) within 4) <= 2`, checked separately under a resolved workload and under every scheduler (with and without an admitted fairness set) has no activating state in the complete reachable product. When checking is selected with a supplied `Conditional` `Vacuous` certificate, the checker accepts it and settlement returns `proved`, `closed-scope`, `Certified`, `Exhaustive`, category success. With no selected check, settlement returns the same mathematical proof as `Uncertified`. When writing is selected, the output carries a certificate with empty `values` and `conditional` exactly `{"mode": "vacuous"}`. The emitted result passes FR-331's contract with basis `{"type": "exhaustive"}` and no numeric value, numeric entries, bounds, counterpart or generic `evidence`; it contains neither `ExactValue` nor a fabricated 0 or `0/0`. | Test |
| FR-203-AC-11 | Changing AC-10's activation predicate to `holds(true)` makes the offered vacuous certificate reject `InequalityFails` and settle `inconclusive`, `CertificateRejected`, without vacuity acceptance. Offering an otherwise well-shaped `exact`, `ratio` or `optimum` certificate on `exhaustive`, or generic `evidence` with or without its permitted vacuous certificate, refuses the FR-331 result contract. An `exact-value` basis missing its value, using scalar zero or denominator zero refuses; AC-1's ordinary exact result with a valid `Rational` value remains admitted. An engine-only assertion, partial exploration, cancellation before or during checking, or a caller limit reached before checking completes produces no accepted vacuity evidence or proved record; cancellation and limits retain their typed incomplete causes. | Test |
| FR-203-AC-12 | `Retry` has `Msg.delivered`, terminal when delivered, and the resolved `Steady` workload whose `fast` step delivers with probability `1/2` and whose `slow` weight is 0. With request initial states ordered as index 0 `{delivered: true}` and index 1 `{delivered: false}`, the same admitted binding `m`, and `quantile 0.5 of (steps from holds(not m.delivered) until holds(m.delivered) within 4) <= 2`, when a supplied `Conditional` certificate is selected for checking, the independent checker accounts for both pairs: index 0 has unreachable activation with numerator and denominator 0, while index 1 activates immediately with numerator `3/4`, denominator 1 and ratio `3/4`. Settlement is `proved`, `ExactValue{3/4}`, `Certified`, with exactly one numeric entry for index 1 and the least favourable activating pair correctly naming index 1; index 0 is omitted without evaluating or emitting `0/0` or a scalar placeholder. Without a selected check, the same mathematical proof is `Uncertified`; a selected writer emits its document independently. Adding an entry for index 0, omitting index 1, duplicating its entry, or substituting index 0 for it settles `failed`, diagnostic `runtime_invariant`/`established-invariant-broken`, instead of proof. Both pairs remain accounted for by checked acceptance and the existing certificate values and binding derivation, without a new external coverage field. | Test |
| FR-203-AC-13 | Product search, certificate construction, checking, witness production, replay and undefined-path exploration use their respective finite limits. A limit in one phase does not consume another phase's allowance or change the mathematical acceptance rule. Exceeding a local count returns the applicable incomplete result without a truth value; cancellation retains its observed cause. | Test |
| FR-203-AC-14 | On a nonterminal product node with zero remaining transition capacity, an instrumented successor provider observes no successor-construction call before `MaxTransitions` incomplete settlement. With one edge slot remaining and multiple possible edges, only that slot is admitted before the next planned edge is denied; the full planned-edge vector is never materialized. At a full state ceiling an existing target key reuses its slot, while the first new key stops `MaxStates` before its planned target representation is constructed or retained, after only the work needed to establish the key. Stops name the configured bounds and `exact_prob.max_transitions` or `exact_prob.max_states`. | Test |
| FR-203-AC-15 | For an expected-reward claim `expected total <= 1`, EN-5 establishes `+infinity` from the checked objective and its complete root coverage; the ordinary item settles `refuted`, `engine-finding`, `Refuted`, category violation. Accepted replay reports `decisive-counterexample`. A bare provider assertion of `+infinity` without that derivation does not settle the claim. The result adds no infinite numeric entry and does not encode infinity as a finite `ExactValue`. With evidence writing selected it emits the lower certificate whose initial bound is `> 1`; writing alone does not run FR-202. With supplied-evidence checking selected, FR-202 independently checks the supplied lower certificate; a stopped or disagreeing check keeps its typed incomplete or inconclusive outcome. | Test (TC-3160) |
| FR-203-AC-16 | When FR-204's digital timed-product builder detects a reachable zero-delay cycle as `ProductRefusal::ZeroDelayCycle`, the item settles `unsupported` with the existing `zero-delay-cycle` cause and the cycle's ordered product-state identities. A cycle for which the existing time-divergence or subsystem rules decide the initial outcome remains `proved` or `refuted` under those rules; in particular FR-202-AC-42 and AC-46's initial-decided cyclic claims settle `refuted` from their exact semantic result. Requested replay evidence remains subject to FR-202 and does not gate that result. This criterion applies only to the timed-product refusal, not the exact graph check in AC-18. | Test |
| FR-203-AC-17 | When exact EN-5 encounters a digital timed state whose free delay is not stochastic, the item settles `unsupported` with the existing `not-stochastic` cause carrying that state's canonical product key and the typed transition identity (QSL-3143). This is one refusal family and does not turn a supported time-divergent zero-delay component into a refusal. | Test |
| FR-203-AC-18 | When the exact certificate/claim graph check returns `ExactProbabilityGraphError::Cycle` (outside FR-204's timed-product builder), the item settles `unsupported` with the existing `unsupported_construct/not-yet-implemented` cause, identifies the selected claim and cycle product form at the claim/form locus (QSL-3143), and emits no proof, counterexample, or numeric entry. FR-202-AC-42 and AC-46's initial-decided cyclic claims remain refuted through subsystem replay and do not take this graph-check refusal path. | Test |
| FR-203-AC-19 | When exact EN-5 cannot represent a required draw, the item settles `unsupported` with `unsupported_construct/not-yet-implemented` at the selected claim's draw-form locus and names the unsupported draw form (QSL-3143); no proof, counterexample, or numeric entry is emitted. | Test |
| FR-203-AC-20 | An exact item whose subject has an empty `initial` list and bounded universes settles `inconclusive` with cause `no-initial-state`, `Inconclusive(NoInitialState)`, for an `on origin` claim, a claim with an `over` parameter and an `on each` claim, and when those universes hold no key. It has no runtime diagnostic (never `failed` or `invalid_runtime_input/invalid-value`), verdict, certificate, counterexample or numeric entry. With a universe missing as well, the item is `RequiresBound` instead. An initial-state value rejected earlier by model admission or reading keeps that typed cause and locus. | Test (TC-3241) |
| FR-203-AC-21 | When exact EN-5 cannot build a selected claim binding, other than for lack of any admitted key (AC-34), the item settles `unsupported` with `unsupported_construct/not-yet-implemented` at that claim's binding-form locus and names the unsupported binding form (QSL-3143); no proof, counterexample, or numeric entry is emitted. | Test |
| FR-203-AC-22 | When exact EN-5 cannot translate the selected claim form to a product monitor, the item settles `unsupported` with `unsupported_construct/not-yet-implemented` at that claim's form locus and names the unsupported claim form (QSL-3143); no proof, counterexample, or numeric entry is emitted. | Test |
| FR-203-AC-23 | For an unconditional reachability claim, EN-5 computes exact value `v_i` separately from every admitted initial product state `i`, and emits an entry for each `i` with its initial-state identity and value. The aggregate exact claim value is `min_i(v_i)` for `>=` and `max_i(v_i)` for `<=` (QSL-3142); with one initial state the aggregate equals that state's value. | Test |
| FR-203-AC-24 | For an unconditional expected-reward claim, EN-5 evaluates every admitted initial product state and settles the claim-side objective using the minimum across initial states for `>=` and the maximum for `<=`; over finite initial values, entries retain every initial-state identity and its exact value or independently checked interval (QSL-3142, FR-1042). The aggregate finite interval uses that same minimum or maximum separately for each endpoint, regardless of initial-state order. The existing mixed-infinity certificate markers remain FR-201's; no finite numeric entry is fabricated for an infinite state. An infinite extremum's semantic refutation does not depend on replay; requested replay remains subject to FR-203-AC-15. | Test |
| FR-203-AC-25 | For an unconditional long-run-fraction claim, EN-5 evaluates every admitted initial product state and settles the claim-side objective using the minimum across initial states for `>=` and the maximum for `<=`; entries retain every initial-state identity and its value (QSL-3142). | Test |
| FR-203-AC-26 | For an unconditional subsystem claim, EN-5 evaluates every admitted initial product state and settles the claim-side objective using the minimum across initial states for `>=` and the maximum for `<=`; entries retain every initial-state identity and its value (QSL-3142). | Test |
| FR-203-AC-27 | For an unconditional elapsed-time claim, EN-5 evaluates every admitted initial product state and settles the claim-side objective using the minimum across initial states for `>=` and the maximum for `<=`; entries retain every initial-state identity and its value (QSL-3142). | Test |
| FR-203-AC-28 | The exact solver refuses before it builds a dense linear system and stops when cancelled while it solves one. Policy evaluation, reward evaluation, stationary distribution and bias each bound actual allocated workspace by `certificate_check.max_working_bytes` (`ExactProbLimits.document.storage_bytes`) before allocation; heap-held cell digits are excluded from the documented inline-size measure. A system over the bound settles `incomplete` with the typed limit, setting and bound; a request for 2^40 rows is refused without allocating, and a system within the bound is solved as before. Cancellation yields the typed `Cancelled{source}` outcome when observed. No poll cadence or stop position is part of the contract. | Test (TC-638) |
| FR-203-AC-29 | Certificate production obeys its configured search and document-size limits. A reached bound emits no partial certificate and settles without a truth value; phase-local work and stop positions need not match another route or phase. | Test |
| FR-203-AC-30 | Independent certificate checking obeys its configured search and document-size limits. A reached bound does not accept the certificate and settles with the typed incomplete outcome; phase-local work and stop positions need not match another route or phase. | Test |
| FR-203-AC-31 | Witness production obeys its configured search and storage limits. A reached bound emits no partial witness and settles without a truth value; no shared item-wide visit count or cross-phase charge order is required. | Test |
| FR-203-AC-32 | Witness replay obeys its configured search and storage limits. If a reached bound prevents replay from establishing the witness, it does not settle `refuted`; its typed incomplete outcome preserves the actual cause without a required replay position. | Test |
| FR-203-AC-33 | Undefined-path re-exploration and requested evidence work obey their configured search and storage limits. A reached bound yields the typed incomplete outcome and no verdict that depends on unfinished work; no phase-shared visit count or fixed poll position is required. | Test |
| FR-203-AC-34 | An exact item whose subject has a non-empty `initial` list and no admitted key for the claim's `over` parameter, or none for its `on each` activation type, settles `inconclusive` with cause `no-instance`, `Inconclusive(NoInstance)`, never `proved`, `unsupported` or `failed`, with no certificate, counterexample or numeric entry. This holds also when the claim's form is outside what EN-5 admits. | Test (TC-3241) |
| FR-203-AC-35 | FR-201's certificate checker, called directly with a well-formed document of the claim's identity, returns `NoInitialState` for AC-20's subjects and `NoInstance` for AC-34's, for an `on each` claim and for a claim that is not, and neither accepts the document nor reports it rejected, malformed or unsupported. The test states each expected cause itself and takes none from an engine result. | Test (TC-3241) |
| FR-203-AC-36 | Over FR-125-AC-13's records, an `Animal` under `c` in `animals` and a `Dog` under `c` in `dogs`, an exact claim over `Animal` is a request refusal `invalid_runtime_input/conflicting-identity` with no terminal record; with the universe of a third overlapping population removed it is `RequiresBound`. | Test (TC-3241) |
| FR-203-AC-37 | An exact item whose claim form EN-5 does not admit, over a subject with an empty `initial` list, settles `inconclusive`, `no-initial-state`, never `unsupported`. | Test (TC-3241) |
| FR-203-AC-38 | Certificate-production, checking and replay phases do not share an item-wide visit counter or require matching charge order. Each phase applies its own actual finite search and storage limits and returns its typed incomplete outcome when a limit prevents completion. | Test |
| FR-203-AC-39 | Each such pass reserves measured bytes against `certificate_check.max_working_bytes` for each key copy and document row it retains and releases them when dropped. Over a hand-written graph whose retained byte total `S` is derived from that rule, the pass completes under a bound of `S` and stops with `cause: storage-limit`, that setting, bound `S - 1` and needed size `S` under `S - 1`. | Test |
| FR-203-AC-40 | The origin-activated bounded path-set cases preserve completed proof and refutation results. Production and replay may reach their own configured limits independently; an unfinished phase returns its typed incomplete outcome without a required shared counter, stop position or route-equivalent prefix. | Test |
| FR-203-AC-41 | Component analysis obeys its actual finite state and edge search limits and returns an incomplete result with no truth value when a limit prevents completion. Cancellation returns its typed cause when observed; no exact polling cadence or position is required. | Test |
| FR-203-AC-42 | With the opt-in phase observer enabled on an admitted finite-horizon exact probability item, the run reports product construction, sparse transition-row weighted sums, and rational solve excluding those sums. Ordinary candidate construction and mandatory checks are reported under exact validation. Checked requests report evidence production and independent checking as separate elapsed-time observations. Observing phases preserves the settled result and command exit code. Only requests that supply the observer invoke its callback. | Test (TC-638) |

## Dependencies

- ADR-028 LM-1 to LM-3, XV-1 to XV-7, AR-4, SP-5; ADR-014 B-5 and ADR-013
  O-16, O-24 as amended by ADR-028.
- [FR-069](FR-069-implement-typed-proof-result-envelope.md),
  [FR-127](FR-127-settle-a-model-check-verdict-as-a-terminal-record.md)
  (the terminal record and `ProofBasis` it extends),
  [FR-201](FR-201-check-a-probability-certificate.md),
  [FR-202](FR-202-replay-a-probabilistic-witness.md).

## References

- [FSpec FR-331: Backend provider envelope](ix://agent-ix/filament-specification/FR-331)
  owns the value-free `exhaustive` result carrier and its sole permitted
  conditional `vacuous` certificate exception, with `evidence` forbidden.
  [FSpec FR-412: Probability certificate and its checker](ix://agent-ix/filament-specification/FR-412)
  owns the conditional `vacuous` certificate and the independent
  unreachable-activation check. The certified vacuity settlement above
  depends on both contracts.
- FSpec half, which owns `ExactProbLimits` and its setting names in the
  request, while FSL publishes the default values, and the result content
  onto FR-331 and FR-243: FSpec FR-411 (Linear STD-137).
- Owning ticket: Linear QSL-371.

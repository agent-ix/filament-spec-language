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

EN-5's cost SHALL be bounded only by `ExactProbLimits`,
[FR-120](FR-120-simulate-a-checked-package-s-state-family.md)'s cumulative
candidate and clause work allowance, its local expansion ceiling and the
existing cancellation and clause-meter limits, ADR-014 B-5 budgets
that the request sets, each with a published default (ADR-028 LM-1 to
LM-3). Reaching one SHALL stop the run and name the budget, its value and
the request setting that raises it. FSL SHALL settle every item routed to
EN-5 as exactly one FR-331 terminal record with ADR-018's verdict kinds and
the numeric `ProofBasis` members `ExactValue` and `ValueBounds` (XV-1 to
XV-7), or the existing value-free `Exhaustive` basis for certified
conditional vacuity below, never with ADR-024's `measured`.

## Use case

An operator's exact check of a large model stops at `max_states`. The result
names `max_states`, its value and `exact_prob.max_states`; the operator raises
it and reruns. A completed numeric proof settles `proved` with `ExactValue`
and the least favourable initial state, or a refutation settles `refuted`
after its witness replays. A conditional claim with no reachable activation
settles a certified, value-free `Exhaustive` proof after its vacuity
certificate is independently accepted.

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
pub enum ExactProbLimit { MaxStates, MaxTransitions, MaxAutomatonStates, MaxIterations, MaxPrecisionBits, MaxRationalBits, MaxPolicyIterations, Time, ClauseMeter, MaxCandidates, Cancelled }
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
- EN-5 SHALL debit all `work_units` charges made while settling one exact item
  against the same cumulative `accounting.work_units` allowance defined by
  FR-120, including product construction, exact certificate production and
  checking, counterexample witness production and replay, and any undefined
  re-exploration used to classify that item's outcome. None of these phases
  SHALL receive a replenished allowance. Their local ceilings, document
  storage limits, and cancellation checks remain independently enforced. A
  separate exact item begins with its own allowance as specified by FR-120.
  If the next charge would exceed the allowance, EN-5 SHALL stop before doing
  that charged work and settle `incomplete` with
  `Incomplete(LimitReached{work_units, B, accounting.work_units})`, where `B`
  is the configured bound; it SHALL emit no proof, refutation, accepted
  certificate, or replayed witness for that item.

### Certificate-production charges

The passes this section names read a product that is already built: proof
and ranking assembly of a certificate document, the state-event and
eventually-chain passes, the fair-minimum zero states, the admission of a
weighted run's step weights and the subsystem witness base.

- **Work.** EN-5 SHALL debit one `work_units` unit, before the work, for
  each state, work-queue entry or document row such a pass takes up and for
  each stored graph edge such a traversal follows. Each separate pass over
  the states takes them up again. The fair-minimum pass also debits one unit
  for each candidate component it examines and, for a check of each of
  several obligations against each of the candidate's states, one for each
  (obligation, state) pair. Model expansion, canonical-key encoding and exact
  arithmetic SHALL be charged by the rules of their owners; an edge found by
  expanding a state adds no unit here. The strongly connected component
  analysis that several passes share is charged by the next rule. Entering a
  pass and reserving storage cost no work, and a value a pass does not derive
  costs nothing.
- **Component analysis.** Each metered caller of the shared strongly
  connected component analysis, in these passes and in EN-5's decision-side
  end-component refinement and policy bottom-component passes, SHALL debit
  one `work_units` unit, before the work, per decomposition over `V` member
  states and `E` edges between members, for: each root considered and each
  depth-first stack step of the first pass (`2V + E`); each member taken up
  and each edge read while the reverse edges are built (`V + E`); each root
  considered, each state taken from the stack and each reverse edge read in
  the second pass (`2V + E`); and each member placed in its component (`V`).
  That is `6V + 3E` units. The caller SHALL poll cancellation at each unit
  and SHALL stop at the first unit that is unpaid or cancelled. EN-5's
  decision-side end-component refinement and policy bottom-component passes
  SHALL also debit one unit for each edge leaving the members, before the
  analysis starts. This rule does not cover the elapsed-region source walk, whose
  charges FR-204-AC-45 governs, or a caller that holds no work meter, which
  debits nothing.
- **Storage.** Before such a pass retains a document row or a copy of a
  canonical key in its result, EN-5 SHALL charge the key bytes plus the
  inline size of the entry against `certificate_check.max_working_bytes`.
  Moving a charged value into another container, and reading a value without
  keeping it, add nothing; a working collection the pass drops when it ends
  is bounded by the admitted graph and is not charged. A pass MAY reserve the
  bytes of several copies of one key together, as the certificate-graph walk
  of an `until` or `always` claim does. A value a pass does not retain is not
  charged.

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
  bounded by the cumulative work allowance and cancellation, even when
  an outer state or transition slot remains.
- A denied state or edge admission SHALL retain the existing typed limit,
  configured bound and `exact_prob.` setting in incomplete settlement;
  it SHALL NOT produce a truth value or broaden engine admission.

### Bounded-always early refutation

- For an origin-activated, finite-horizon `always[0,h] holds(P)` claim with an
  `AtLeast(theta)` bound in FR-202's bounded checked-subject path-set subset,
  EN-5 MAY settle `refuted` before completing the product only when it has a
  candidate path set that FR-202 independently replays and accepts for the
  same package, claim, binding and bound workload or deterministic witness
  scheduler. This does not admit claim forms, schedulers, fairness, initial
  states or bindings outside FR-202's subset.
- Every candidate path SHALL decide rejection at or before `h`; its exact
  probability SHALL be positive and independently derived. The paths SHALL be
  pairwise disjoint and prefix-free under FR-202. Their aggregate probability
  `R` SHALL be strictly greater than `1 - theta`. An observed false path alone
  SHALL NOT refute the probability bound: it establishes only its own path
  mass, not that the unrepresented mass also rejects. EN-5 SHALL NOT count
  unresolved, unexpanded or unrepresented mass as rejection.
- EN-5 SHALL settle `refuted` and retain the counterexample only after FR-202
  returns its reproduced-witness token for that path set. A path set whose
  aggregate mass is at most `1 - theta`, whose paths do not all reject, or
  which FR-202 does not accept SHALL NOT settle `refuted`.
- Early search, path production and independent replay SHALL debit the same
  cumulative `accounting.work_units` allowance as product construction and
  other exact work. If a work or product limit is reached before sufficient
  rejecting mass and accepted replay evidence have both been established, the
  item SHALL settle `incomplete` with its existing typed limit cause, no truth
  value and no accepted counterexample. The allowance SHALL NOT be replenished
  for this route.

### Settlement

- This conditional-vacuity settlement SHALL apply to every conditional
  reading admitted by FR-201, including bounded quantiles under a workload
  or every scheduler, with or without fairness. When complete exploration
  of such a claim finds no activating state reachable, so its condition has probability 0, EN-5 SHALL settle
  `proved`, `Certified`, with the existing `Exhaustive` basis only after
  FR-201's independent checker accepts the same item's `Conditional`
  certificate in `Vacuous` mode. The checker SHALL rederive absence of
  reachable activation for every initial state and binding under the
  claim's admission rules. Settlement SHALL require opaque acceptance of
  that certificate bound to the checked package, subject, claim and
  binding; an engine's vacuity assertion alone SHALL NOT authorize proof.
- This vacuous proof SHALL carry its accepted FR-412 conditional
  certificate (`kind` `conditional`, `conditional` exactly
  `{"mode": "vacuous"}`, empty `values`, no conditional parts) as the
  result's `certificate`. Its wire basis SHALL be `{"type": "exhaustive"}`.
  It SHALL carry no `ExactValue`, `ValueBounds`, numerical result entries,
  numeric value, bounds, counterpart or generic `evidence` member.
  Settlement SHALL NOT fabricate 0, `0/0`, or any other numerical
  placeholder for an undefined conditional value, or introduce a new basis.
- For an `exhaustive` result, the only permitted certificate SHALL be that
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
| Complete conditional exploration finds no reachable activation, `Conditional` `Vacuous` certificate independently accepted | `proved` | `closed-scope` | `Proved{basis: Exhaustive, certification: Certified}`, value-free, carrying only the permitted certificate | success |
| Exact value on the claim's side, certificate accepted | `proved` | `closed-scope` | `Proved{basis: ExactValue{…}, certification: Certified}` | success |
| Sound interval on the claim's side, its `lower` and `upper` documents accepted, or a `lower` proof found on a partial product with `exploration: Partial` and the objective's least upper bound, its one document accepted (FR-1042) | `proved` | `closed-scope` | `Proved{basis: ValueBounds{…}, certification: Certified}` | success |
| `ValueBounds` whose claim-side document is accepted and whose counterpart is rejected (FR-1042) | `inconclusive` | `unsettled` | `Inconclusive(CertificateRejected{rule, at})` with the counterpart's rule and locus | inconclusive |
| `ValueBounds` that reaches settlement with no counterpart and without `exploration: Partial` (FR-1042) | `failed`, diagnostic `runtime_invariant`/`established-invariant-broken` | `unavailable` | `Failed` | failed (ADR-013 O-16 internal failure) |
| Bound fails, witness replays | `refuted` | `decisive-counterexample` | `Refuted` | violation |
| Undefined evaluation at a state of positive probability, `Undefined` path replays | `refuted`, cause `UndefinedEvaluation{where, cause}` | `decisive-counterexample` | `Refuted` | violation |
| Interval straddles at the budget | `incomplete`, execution `resource-incomplete` | `unavailable` | `Incomplete(PrecisionBudget{…})` | incomplete |
| Another limit reached | `incomplete`, execution `resource-incomplete` | `unavailable` | `Incomplete(LimitReached{limit, value, setting})` (ADR-018 V-7) | incomplete |
| Cancelled through the `Cancel` handle | `incomplete`, `cancelled{source}` | `unavailable` | `Incomplete(Cancelled{source})` (ADR-018 V-7) | incomplete |
| Certificate rejected; replay disagrees or refuses | `inconclusive` | `unsettled` | `Inconclusive(CertificateRejected{rule, at})`, `Inconclusive(ReplayParity)`, `Inconclusive(ReplayRefused)` | inconclusive |
| `NotMarkov`, `DelayDistribution` (FR-204) | `unsupported` | `unavailable` | `Unsupported(cause)` | unsupported |
| `NoInitialState` (FR-125) | `inconclusive`, cause `no-initial-state` | `unsettled` | `Inconclusive(NoInitialState)` | inconclusive |
| `NoInstance` (FR-125) | `inconclusive`, cause `no-instance` | `unsettled` | `Inconclusive(NoInstance)` | inconclusive |

- A `proved` record SHALL carry its accepted certificate (FR-201) and a
  `refuted` record its replayed witness (FR-202) as members of the item's
  result in the `fsl analyze` result document (FR-741), so the evidence that
  settled the item leaves the run with it and can be checked again later by
  `fsl-probability-check`.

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
| `Expansion(stop)` naming `EvaluationMeter` | `incomplete`, execution `resource-incomplete` | `Incomplete(LimitReached{limit, value, setting})` for the typed `ClauseMeter`, naming the exhausted accounting counter by FR-255 Behavior 9's rule (its `limit` and `setting` the counter's name) and `value` that counter's configured bound | FR-192, FR-255 Behavior 9 |
| `PredicateRefused(KernelRefused(r))`, `r` not `CheckedInvariant`, or `PredicateRefused(FamilyRefused(code))` | `failed`, the refusal's catalog code and cause as the one diagnostic | `Failed` carrying that diagnostic | FR-100's refusal table |
| `PredicateRefused(Incomplete(i))` | `incomplete`, execution `resource-incomplete` | `Incomplete(LimitReached{limit, value, setting})` for the typed `ClauseMeter`, naming `i`'s counter by FR-255 Behavior 9's rule and `value` that counter's configured bound | FR-255 Behavior 9 |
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

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-203-AC-1 | §15.2 at `5 ms` settles `proved`, `closed-scope`, `Proved{ExactValue{24233/25000}, Certified}`, success, with one entry. §15.1 with `max_rational_bits` 1,024 settles `Proved{ValueBounds{…, BackwardInduction{64}}, Certified}` with FR-1042's `lower` and `upper` documents (FR-1042-AC-6). §15.4's `Deliver` settles `refuted`, `decisive-counterexample`, after FR-202's replay, with an entry marked `Min`. | Test (TC-638) |
| FR-203-AC-2 | FR-197-AC-4's straddling run settles `Incomplete(PrecisionBudget{lower, upper})` with `lower < 99/100 < upper`. §15.3's per-window claim with `max_states` 1,000 stops before the product completes and no partial evidence settles it: `Incomplete(ResourceExhausted)` naming `limits.max_states` and 1,000. A request omitting every limit runs with the defaults above. | Test (TC-638) |
| FR-203-AC-3 | FR-201-AC-1's rejected certificate settles `inconclusive`, `CertificateRejected`; FR-202-AC-2's prefix-duplicated path set settles `inconclusive`, `ReplayParity`; FR-204-AC-3's exponential delay with exact evidence requested settles `unsupported`, `DelayDistribution`. None of these records carries a `measured` value. | Test (TC-638) |
| FR-203-AC-4 | A request whose proof summary holds AC-1's two proofs counts 2 proved items. `P95` with and without stated confidence parameters have different obligation identities, and the same claim requested with `exact` and with a changed `precision_bits` has one obligation identity. | Test (TC-638) |
| FR-203-AC-5 | FR-196-AC-5's refutation settles `refuted`, `decisive-counterexample`, `Refuted`, category violation, with cause `UndefinedEvaluation{where: 1, cause: absent-key}`, after FR-202's replay of its FSpec FR-413 `undefined-path` evidence (FR-202-AC-24 for its checked-subject replay); the claim's threshold plays no part. | Test (TC-641) |
| FR-203-AC-6 | A build stopped at `max_automaton_states` settles `incomplete`, `Incomplete(LimitReached{MaxAutomatonStates, value, exact_prob.max_automaton_states})`; a cancelled build settles `Incomplete(Cancelled{source})`; a build that meets an undecided successor settles `inconclusive`, `Inconclusive(UndecidedSuccessor)`; an expansion stop naming no limit settles `failed`, as an internal fault `runtime_invariant`/`established-invariant-broken` and otherwise with the stop's own cause; an `Internal` refusal settles `failed`. | Test (TC-638) |
| FR-203-AC-7 | The build-result map is exhaustive over `ProductRefusal` and `ClauseOutcome` with no `_` arm. A build whose expansion stops at `max_candidates` 2 settles `incomplete`, `Incomplete(LimitReached{max_candidates, 2, expansion.max_candidates})`. A build whose `ProductRefusal`, asserted before settling, is `Expansion(stop)` naming `EvaluationMeter` (a subject whose successor expansion charges the meter before the claim reads any predicate, under an accounting bound `B` of `work_units` its first expansion exceeds) settles `Incomplete(LimitReached{work_units, B, accounting.work_units})`, naming the exhausted counter, `B` and the setting `accounting.<counter>` by FR-255 Behavior 9's rule (FSpec FR-461-AC-5); a build whose `ProductRefusal`, asserted before settling, is `PredicateRefused(Incomplete(i))` (the expansion fits under `B`, the predicate read's charge is the first one denied) settles the same way for `i`'s counter. A predicate refused `integer_out_of_domain`/`outside-domain` settles `failed` with that diagnostic; a constructed `PredicateRefused(NotBoolean)`, `PredicateRefused(KernelRefused(CheckedInvariant))` and `Translation` error each settle `failed`, `runtime_invariant`/`established-invariant-broken`; an `Admission` failure and a `RequiresBound` refusal return no terminal record. | Test (TC-1166) |
| FR-203-AC-8 | The `proved` record of FR-203-AC-1 carries its `Exact` certificate in its item result, and those certificate bytes are accepted by `fsl-probability-check` in a later process; the `refuted` record of FR-203-AC-5 carries its witness, which replays. | Test (TC-2065) |
| FR-203-AC-9 | A `ValueBounds` proof of FR-1042-AC-2's claim whose claim-side `lower` document `7/16` is accepted and whose counterpart `upper` `7/16` is rejected settles `inconclusive`, `CertificateRejected{InequalityFails, s}`; the same proof handed to settlement with no counterpart and no `exploration: Partial` settles `failed`, `runtime_invariant`/`established-invariant-broken`, category failed; with `exploration: Partial` and upper 1 it settles `proved`, `ValueBounds{7/16, 1, …}`. | Test (TC-3151) |
| FR-203-AC-10 | The untimed claim `quantile 0.5 of (steps from holds(false) until holds(true) within 4) <= 2`, checked separately under a resolved workload and under every scheduler (with and without an admitted fairness set) has no activating state in the complete reachable product. Native checking independently accepts its `Conditional` `Vacuous` certificate and settlement returns `proved`, `closed-scope`, `Certified`, `Exhaustive`, category success, carrying that certificate with empty `values` and `conditional` exactly `{"mode": "vacuous"}`. The emitted result passes FR-331's contract with basis `{"type": "exhaustive"}` and no numeric value, numeric entries, bounds, counterpart or generic `evidence`; it contains neither `ExactValue` nor a fabricated 0 or `0/0`. | Test |
| FR-203-AC-11 | Changing AC-10's activation predicate to `holds(true)` makes the offered vacuous certificate reject `InequalityFails` and settle `inconclusive`, `CertificateRejected`, without vacuity acceptance. Offering an otherwise well-shaped `exact`, `ratio` or `optimum` certificate on `exhaustive`, or generic `evidence` with or without its permitted vacuous certificate, refuses the FR-331 result contract. An `exact-value` basis missing its value, using scalar zero or denominator zero refuses; AC-1's ordinary exact result with a valid `Rational` value remains admitted. An engine-only assertion, partial exploration, cancellation before or during checking, or a caller limit reached before checking completes produces no accepted vacuity evidence or proved record; cancellation and limits retain their typed incomplete causes. | Test |
| FR-203-AC-12 | `Retry` has `Msg.delivered`, terminal when delivered, and the resolved `Steady` workload whose `fast` step delivers with probability `1/2` and whose `slow` weight is 0. With request initial states ordered as index 0 `{delivered: true}` and index 1 `{delivered: false}`, the same admitted binding `m`, and `quantile 0.5 of (steps from holds(not m.delivered) until holds(m.delivered) within 4) <= 2`, the independent conditional certificate check accounts for both pairs: index 0 has unreachable activation with numerator and denominator 0, while index 1 activates immediately with numerator `3/4`, denominator 1 and ratio `3/4`. Settlement is certified `proved`, `ExactValue{3/4}`, with exactly one numeric entry for index 1 and the least favourable activating pair correctly naming index 1; index 0 is omitted without evaluating or emitting `0/0` or a scalar placeholder. Adding an entry for index 0, omitting index 1, duplicating its entry, or substituting index 0 for it settles `failed`, diagnostic `runtime_invariant`/`established-invariant-broken`, instead of proof. Both pairs remain accounted for by checked acceptance and the existing certificate values and binding derivation, without a new external coverage field. | Test |
| FR-203-AC-13 | In a model-subject build, two expansions, two claim reads, and an expansion followed by a claim read each fit the caller's `accounting.work_units = B` individually but exceed B cumulatively. Each run stops at its first unpaid cumulative charge and settles `Incomplete(LimitReached{work_units, B, accounting.work_units})` with no truth. A separate run has a fresh allowance. A local candidate denial continues to settle `Incomplete(LimitReached{max_candidates, C, expansion.max_candidates})` at its configured C; cancellation retains `Incomplete(Cancelled{source})`. | Test |
| FR-203-AC-14 | On a nonterminal product node with zero remaining transition capacity, an instrumented successor provider observes no successor-construction call before `MaxTransitions` incomplete settlement. With one edge slot remaining and multiple possible edges, only that slot is admitted before the next planned edge is denied; the full planned-edge vector is never materialized. At a full state ceiling an existing target key reuses its slot, while the first new key stops `MaxStates` before its planned target representation is constructed or retained, after only the work needed to establish the key. Stops name the configured bounds and `exact_prob.max_transitions` or `exact_prob.max_states`; work needed to discover candidates remains subject to FR-120's shared allowance. | Test |
| FR-203-AC-15 | When an expected-reward claim `expected total <= 1` has exact engine value `+infinity`, the item settles `refuted`, `decisive-counterexample`, `Refuted`, category violation only after FR-202 replay reproduces a lower certificate whose initial bound is `> 1`. The item's result carries the replayed witness and does not add an infinite numeric result entry or encode infinity as a finite `ExactValue`; a bare engine infinity remains unsettled. | Test (TC-3160) |
| FR-203-AC-16 | When FR-204's digital timed-product builder detects a reachable zero-delay cycle as `ProductRefusal::ZeroDelayCycle`, the item settles `unsupported` with the existing `zero-delay-cycle` cause and the cycle's ordered product-state identities. A cycle for which the existing time-divergence or subsystem rules decide the initial outcome remains `proved` or `refuted` under those rules; in particular FR-202-AC-42 and AC-46's initial-decided cyclic claims still settle `refuted` after replay. This criterion applies only to the timed-product refusal, not the exact graph check in AC-18. | Test |
| FR-203-AC-17 | When exact EN-5 encounters a digital timed state whose free delay is not stochastic, the item settles `unsupported` with the existing `not-stochastic` cause carrying that state's canonical product key and the typed transition identity (QSL-3143). This is one refusal family and does not turn a supported time-divergent zero-delay component into a refusal. | Test |
| FR-203-AC-18 | When the exact certificate/claim graph check returns `ExactProbabilityGraphError::Cycle` (outside FR-204's timed-product builder), the item settles `unsupported` with the existing `unsupported_construct/not-yet-implemented` cause, identifies the selected claim and cycle product form at the claim/form locus (QSL-3143), and emits no proof, counterexample, or numeric entry. FR-202-AC-42 and AC-46's initial-decided cyclic claims remain refuted through subsystem replay and do not take this graph-check refusal path. | Test |
| FR-203-AC-19 | When exact EN-5 cannot represent a required draw, the item settles `unsupported` with `unsupported_construct/not-yet-implemented` at the selected claim's draw-form locus and names the unsupported draw form (QSL-3143); no proof, counterexample, or numeric entry is emitted. | Test |
| FR-203-AC-20 | An exact item whose subject has an empty `initial` list and bounded universes settles `inconclusive` with cause `no-initial-state`, `Inconclusive(NoInitialState)`, for an `on origin` claim, a claim with an `over` parameter and an `on each` claim, and when those universes hold no key. It has no runtime diagnostic (never `failed` or `invalid_runtime_input/invalid-value`), verdict, certificate, counterexample or numeric entry. With a universe missing as well, the item is `RequiresBound` instead. An initial-state value rejected earlier by model admission or reading keeps that typed cause and locus. | Test (TC-3241) |
| FR-203-AC-21 | When exact EN-5 cannot build a selected claim binding, other than for lack of any admitted key (AC-34), the item settles `unsupported` with `unsupported_construct/not-yet-implemented` at that claim's binding-form locus and names the unsupported binding form (QSL-3143); no proof, counterexample, or numeric entry is emitted. | Test |
| FR-203-AC-22 | When exact EN-5 cannot translate the selected claim form to a product monitor, the item settles `unsupported` with `unsupported_construct/not-yet-implemented` at that claim's form locus and names the unsupported claim form (QSL-3143); no proof, counterexample, or numeric entry is emitted. | Test |
| FR-203-AC-23 | For an unconditional reachability claim, EN-5 computes exact value `v_i` separately from every admitted initial product state `i`, and emits an entry for each `i` with its initial-state identity and value. The aggregate exact claim value is `min_i(v_i)` for `>=` and `max_i(v_i)` for `<=` (QSL-3142); with one initial state the aggregate equals that state's value. | Test |
| FR-203-AC-24 | For an unconditional expected-reward claim, EN-5 evaluates every admitted initial product state and settles the claim-side objective using the minimum across initial states for `>=` and the maximum for `<=`; over finite initial values, entries retain every initial-state identity and its exact value or independently checked interval (QSL-3142, FR-1042). The aggregate finite interval uses that same minimum or maximum separately for each endpoint, regardless of initial-state order. The existing mixed-infinity certificate markers remain FR-201's; no finite numeric entry is fabricated for an infinite state. An infinite extremum retains FR-203-AC-15's replay requirement for a refutation. | Test |
| FR-203-AC-25 | For an unconditional long-run-fraction claim, EN-5 evaluates every admitted initial product state and settles the claim-side objective using the minimum across initial states for `>=` and the maximum for `<=`; entries retain every initial-state identity and its value (QSL-3142). | Test |
| FR-203-AC-26 | For an unconditional subsystem claim, EN-5 evaluates every admitted initial product state and settles the claim-side objective using the minimum across initial states for `>=` and the maximum for `<=`; entries retain every initial-state identity and its value (QSL-3142). | Test |
| FR-203-AC-27 | For an unconditional elapsed-time claim, EN-5 evaluates every admitted initial product state and settles the claim-side objective using the minimum across initial states for `>=` and the maximum for `<=`; entries retain every initial-state identity and its value (QSL-3142). | Test |
| FR-203-AC-28 | The exact solver refuses before it builds a dense linear system and stops when cancelled while it solves one. Policy evaluation, reward evaluation, stationary distribution and bias each check the inline bytes of a `rows x (rows + 1)` system, counted for the rational system and for the integer system the elimination builds from it, against `certificate_check.max_working_bytes` (`ExactProbLimits.document.storage_bytes`) before the first row is allocated; digits a cell holds on the heap are not counted. A system over the bound settles `incomplete`, `Incomplete(LimitReached{CertificateMaxWorkingBytes, bound, certificate_check.max_working_bytes})`. The bound is exact to the byte, a request for 2^40 rows is refused without allocating, and a system at or under the bound is solved as before. The elimination polls the run's cancel handle at every matrix row and every pivot row, and a cancelled handle settles `incomplete`, `Incomplete(Cancelled{source})`. | Test (TC-638) |
| FR-203-AC-29 | With `accounting.work_units = B`, an exact item whose product construction consumes `P` units and whose certificate production requires `C` units, where `P <= B`, `C <= B` and `P + C > B`, stops at the first unpaid certificate-production charge with `incomplete`, `Incomplete(LimitReached{work_units, B, accounting.work_units})`; it emits no certificate and has no truth value. The same subject and claim with a bound of `P + C` completes certificate production as before. | Test |
| FR-203-AC-30 | With `accounting.work_units = B`, an exact item whose product construction and certificate production consume `P` units and whose independent certificate check requires `C` units, where `P <= B`, `C <= B` and `P + C > B`, stops at the first unpaid certificate-check charge with `incomplete`, `Incomplete(LimitReached{work_units, B, accounting.work_units})`; it emits no accepted certificate and has no truth value. The same subject and claim with a bound of `P + C` completes certificate checking as before. | Test |
| FR-203-AC-31 | With `accounting.work_units = B`, an exact item whose product construction consumes `P` units and whose counterexample witness production requires `W` units, where `P <= B`, `W <= B` and `P + W > B`, stops at the first unpaid witness-production charge with `incomplete`, `Incomplete(LimitReached{work_units, B, accounting.work_units})`; it emits no witness and has no truth value. The same subject and claim with a bound of `P + W` completes witness production as before. | Test |
| FR-203-AC-32 | With `accounting.work_units = B`, an exact item whose product construction and witness production consume `P` units and whose witness replay requires `W` units, where `P <= B`, `W <= B` and `P + W > B`, stops at the first unpaid replay charge with `incomplete`, `Incomplete(LimitReached{work_units, B, accounting.work_units})`; it does not settle `refuted` or emit a replayed witness. The same subject and claim with a bound of `P + W` completes replay as before. | Test |
| FR-203-AC-33 | For FR-196-AC-5's `Coin` model and `probability >= 0.5 [ always[0,3] holds(c.v = 0) ]` claim over `(c: M::Coin)` under workload `Even`, evidence `exact`, an instrumented run records the `work_units` charges of the first proof-only build (`P`), undefined-path re-exploration (`R`), and all later certificate or witness work (`W`). With `accounting.work_units = P + R - 1`, where `P <= P + R - 1` and `R <= P + R - 1`, the first unpaid re-exploration charge settles `incomplete`, `Incomplete(LimitReached{work_units, P + R - 1, accounting.work_units})` with no truth value. With a bound of `P + R`, the re-exploration completes, even if a later certificate or witness charge then stops the item. With a bound equal to the recorded full-run total `P + R + W`, the item settles as FR-196-AC-5 specifies, with `UndefinedEvaluation{where: 1, cause: absent-key}`; a separate item starts with a fresh allowance. | Test |
| FR-203-AC-34 | An exact item whose subject has a non-empty `initial` list and no admitted key for the claim's `over` parameter, or none for its `on each` activation type, settles `inconclusive` with cause `no-instance`, `Inconclusive(NoInstance)`, never `proved`, `unsupported` or `failed`, with no certificate, counterexample or numeric entry. This holds also when the claim's form is outside what EN-5 admits. | Test (TC-3241) |
| FR-203-AC-35 | FR-201's certificate checker, called directly with a well-formed document of the claim's identity, returns `NoInitialState` for AC-20's subjects and `NoInstance` for AC-34's, for an `on each` claim and for a claim that is not, and neither accepts the document nor reports it rejected, malformed or unsupported. The test states each expected cause itself and takes none from an engine result. | Test (TC-3241) |
| FR-203-AC-36 | Over FR-125-AC-13's records, an `Animal` under `c` in `animals` and a `Dog` under `c` in `dogs`, an exact claim over `Animal` is a request refusal `invalid_runtime_input/conflicting-identity` with no terminal record; with the universe of a third overlapping population removed it is `RequiresBound`. | Test (TC-3241) |
| FR-203-AC-37 | An exact item whose claim form EN-5 does not admit, over a subject with an empty `initial` list, settles `inconclusive`, `no-initial-state`, never `unsupported`. | Test (TC-3241) |
| FR-203-AC-38 | Each certificate-production pass of "Certificate-production charges" debits one `work_units` unit for each state, work-queue entry or row it takes up, each stored edge it follows and each fair-minimum candidate and (obligation, state) pair it checks, and none for entering the pass. Over a hand-written graph whose count `N` is derived from that rule, the pass completes with `accounting.work_units = N` and stops with the work refusal with `N - 1`. | Test |
| FR-203-AC-39 | Each such pass charges `certificate_check.max_working_bytes` for each key copy and document row it retains in its result and nothing for a value it does not retain. Over a hand-written graph whose byte total `S` is derived from that rule, the pass completes under a bound of `S` and stops with `Incomplete(LimitReached{CertificateMaxWorkingBytes, S - 1, certificate_check.max_working_bytes})` under `S - 1`. | Test |
| FR-203-AC-40 | For an origin-activated bounded `always[0,h] holds(P)` claim with `probability >= theta` in FR-202's bounded path-set subset, a replayed path set with pairwise disjoint rejecting-path masses `3/50` and `141/2500` refutes `theta = 9/10` even when `exact_prob.max_states = 8` prevents completion of a horizon-1,000 product; the replayed aggregate is at least `291/2500 > 1/10`, while neither path alone exceeds `1/10`. A one-step case with only one rejecting path of mass `1/20` and total satisfaction probability `19/20` settles proved, never refuted. If `accounting.work_units = 0` prevents establishing and replaying the sufficient path set, the long-horizon case settles incomplete with `LimitReached{work_units, 0, accounting.work_units}`, no truth value and no counterexample. | Test |
| FR-203-AC-41 | A metered caller of the shared component analysis of "Certificate-production charges" that decomposes `V` member states with `E` edges between members completes after exactly `6V + 3E` units of the analysis and stops with the work refusal when only `6V + 3E - 1` are granted. Cancelled after `k` paid units, for each `k` in `0`, `2V + E`, `3V + 2E`, `5V + 3E` and `6V + 3E - 1`, it returns the caller's cancelled result carrying the installed cause, with exactly `k` units paid. | Test |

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

---
id: FR-202
title: "Replay a probabilistic witness"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-023
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-028
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-098
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-128
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-200
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-201
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-1043
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-413
    type: depends_on
---
# FR-202: Replay a probabilistic witness

## Description

EN-5 SHALL refute a claim with a `ProbabilisticCounterexample` (ADR-028
WS-1 to WS-4): the initial state and binding, the bound, the witness
scheduler over every scheduler, and evidence that is either a prefix-free
set of finite paths whose exact probabilities sum past the bound, or a
certificate checked for its refutation role, including the finite-horizon
mean certificates below.
`fsl_replay::replay_probabilistic_witness`, a layer-6 facade entry beside
`replay_model_trace`, SHALL re-execute that evidence through `ModelSystem`
and settle the item `refuted` only when it agrees (WS-5).

## Use case

A protocol designer gets `refuted` for §15.4's `Deliver`. The witness says
an adversary that always picks `send_b` makes two losses in a row with
probability `1/25`, above the `3/100` the claim allows. Replay re-executes
the two steps, checks each step is the adversary's choice and each drawn
value is in its support, recomputes `1/25`, and reproduces the refutation.

## Inputs

```rust
pub struct ProbabilisticCounterexample {
    pub initial_state: u32,
    pub binding: Option<Binding>,
    pub instance: Option<Binding>,                 // the `on each` object of the failing instance (FSpec FR-413); None for `on origin`
    pub bound: Bound,
        pub scheduler: Option<WitnessScheduler>,     // present over every scheduler and under a workload with free delays (FSpec FR-413)

    pub evidence: WitnessEvidence,
}
pub struct WitnessScheduler { pub entries: Vec<(ProductKey, WitnessEntry)> }
pub enum WitnessEntry { Choice(ProductAction), Randomized(Vec<(ProductAction, Rational)>) }
// FR-196's closed ProductAction, including FreeDelays: per drawn given-delay vector, every free racing identity's delay
pub enum WitnessEvidence { Paths(Vec<WitnessPath>), Subsystem(ProbabilityCertificate),
    Undefined { path: WitnessPath, undefined: UndefinedEvaluation } }   // ADR-028 XV-8
pub struct WitnessPath { pub steps: Vec<WitnessStep> }  // CX-2 content plus mandatory semantic choice, post-key, draw, elapsed

pub fn replay_probabilistic_witness(
    wire: ReplayRequestWire,                     // FR-098
    subject: &ModelTraceSubject,                 // FR-128
    replay_limits: ReplayLimits,                  // FR-098 replay.input_bytes bound
    envelope: &WitnessEnvelope<ProbabilisticCounterexample>,
    limits: &ExactProbLimits,
) -> Result<ReplayOutcome, ReplayRefusal>;
```

Each WitnessStep SHALL retain ADR-018 CX-2's actual step content and drawn
vector (a merged step, FR-196, and a terminal stutter step have none), and additionally name its exact `ProductAction`, complete canonical
FR-196 post-ProductKey and exact nonnegative elapsed Rational in the model's
time unit (zero on untimed/IdleObserve steps). The action is the actual
resolved edge choice, not `action: None`, a local action number, a synthetic
operation NodeId, or a placeholder standing in for tail control. The actual
model post-state content stays as CX-2 specifies.

When a FR-196 product edge represents a same-instant tie, its ordered
identity-sequence label is checked as one edge from the source product key to
the final post-key. The replayed trace contains one position per identity in
that sequence, with the intermediate model state and complete replay product
key after that firing, and the same elapsed timestamp for every position.
Intermediate replay keys are trace evidence, not product graph vertices; only
the final key is the edge destination. A certificate rejection for a changed
sequence, probability or destination is located at the source product key and
the complete edge label.

A WitnessScheduler SHALL have at most one entry per full ProductKey, in
canonical key order; equality/order cannot use local product IDs. A Choice
names exactly one enabled semantic choice. A Randomized entry names distinct
enabled choices in canonical choice order with positive reduced exact
Rational probabilities summing to1; duplicates, zero/negative mass, missing
mass and disabled choices refuse. The canonical choice body is the FR-196
action body. A `FreeDelays` choice, `["free-delays",[[given,free],...]]`, is
enabled only at a mixed given/free workload race state (FR-204): its rows
cover the actual conditioned given-delay support once in FR-196's numeric
row order, each row's `given` and `free` name exactly the given and the free
racing identities sorted by full schedule bytes, and each free delay lies in
its identity's window; any other FreeDelays body is a disabled choice and
refuses. This race-policy form cannot name IdleObserve or change a fixed
workload weight. No guessed FSpec wire spelling is adopted by this semantic
contract.

Except for a mean-bound certificate's independently checked policy below,
EN-5 SHALL form the WitnessScheduler from the optimizer's attaining policy on
the evidence's states: each entry is the complete pre-choice ProductKey and the
ProductAction the policy takes there, chosen by FR-198's witness policy rules
(the MEC exit rule of a maximum first, then the attaining choice with ties
broken by canonical transition order). At a FreeDelays state the entry is the
whole action FR-198 chose, one row choice per row. A path step through a FreeDelays action is a merged step
(FR-196): it names the action, the post-key and the elapsed winning delay, and
no single given vector; replay recomputes its probability as the sum over the
action's rows of the row's given-vector probability times the mass the row's
race gives that post-key and elapsed amount.

## Behavior

### Emission

- EN-5 SHALL emit a path set when at most `max_witness_paths` paths, most
  probable first, reach the bound; otherwise subsystem evidence: a `Lower`
  certificate on the induced chain or under the workload, for `Pr(not E)`
  under a `>= θ` bound or `Pr(E)` under `<= θ`, with value past the bound,
  or an `Upper` certificate on `Pr(E)` below `θ`. Long-run and
  expected-reward refutations SHALL use certificate evidence.
  For FR-875's admitted untimed every-scheduler reachability profile, a
  refuted instance SHALL carry its conditional `Optimum` document as
  subsystem evidence. Replay SHALL independently validate the original
  claim identity, all post/reset equations, rankings and policy conditions,
  the named initial state and instance, and a strict violation of the
  original threshold. Equality SHALL NOT refute. This refutation role does
  not relax the proof-role threshold check. The path-count fallback for
  other on-each forms remains unbuilt (FR-875, QSL-3004).
- For an unwindowed `eventually holds(E)`, `always holds(P)` or
  `holds(A) until holds(B)` claim under `INFINITE-TRACE`, EN-5 SHALL run
  the path-set entry's original-graph acyclicity admission (Acyclic
  infinite-trace state-predicate path sets below) before starting any
  path-set search, for `always` and `until` as for `eventually`.
- When that admission finds a cycle apart from implicit terminal stutter,
  EN-5 SHALL NOT start the path-set search and SHALL NOT emit a path set for
  that subject.
- For such a cyclic subject the `max_witness_paths` rule above SHALL NOT
  apply.
- When such a cyclic subject lies within the checked-subject subsystem
  entry's admission below (an empty fairness set, no timed choices, and
  either a resolved workload with no free choices or every scheduler with a
  deterministic memoryless witness scheduler) and the engine's value lies
  past the threshold, EN-5 SHALL emit that entry's event-avoidance `lower`
  subsystem certificate, with the witness scheduler under every scheduler
  and no scheduler under a workload.
- EN-5 SHALL NOT settle an item admitted by the previous bullet
  `unsupported` because of its cycle. A cyclic subject outside that
  admission SHALL keep its existing settlement.
- For `mean of F op θ` (expectation of a bounded fraction), EN-5 SHALL
  emit FSpec FR-413 subsystem certificate evidence, with an `exact`
  [FR-1043](FR-1043-certify-finite-horizon-measure-verdicts.md) document or
  the refuting bound document of
  [FR-1042](FR-1042-certify-value-bounds-with-lower-and-upper-certificates.md),
  whose `base` is the same complete finite-horizon-measure objective a
  proof of that claim would use, with payoff `fraction`. The checker SHALL
  check its identity, objective/base, product coverage, payoff, extremum
  and certificate conditions independently under those requirements.
  Under a workload, an exact initial value `v < θ` refutes `>= θ`, and
  `v > θ` refutes `<= θ`; an accepted `upper < θ` or `lower > θ`,
  respectively, also suffices. Under every scheduler, `>= θ` SHALL be
  refuted only by an exact minimum below `θ` or an `upper` certificate on
  that minimum below `θ`; `<= θ` SHALL be refuted only by an exact maximum
  above `θ` or a `lower` certificate on that maximum above `θ`. The bound
  document SHALL use FR-1042's independently checked policy for that
  extremum, synthesized in canonical full-product-action order where a hint
  is absent and checked against the offered action where a hint is present. The
  counterexample's scheduler SHALL agree with that selected policy; an exact
  document's witness SHALL attain its deciding extremum.
  EN-5 SHALL construct a mean-bound counterexample's scheduler from the
  policy returned by its independent FR-1042 check, rather than retain an
  optimizer policy that differs under a slack bound. Where an intended
  witness choice has an existing representable policy-hint form, EN-5 MAY
  offer that matching hint before checking; the witness SHALL still use
  the checker's accepted action. For implicit terminal stutter or
  post-state choices without such a form, EN-5 SHALL omit the hint and use
  the independently synthesized action without inventing a wire operation.
- When checking that mean certificate as refutation evidence, the checker
  SHALL apply the strict refutation comparison above after the certificate
  conditions, rather than FR-1042's proof claim-side kind and inclusive
  threshold check. Missing the original claim's proof threshold SHALL NOT
  reject an otherwise valid refuting document. A value or bound equal to
  `θ` SHALL NOT refute. Replay SHALL settle `refuted` only with the opaque
  accepted evidence returned by that independent check for the same
  identity, base and deciding extremum. A numerical engine verdict, a
  document not checked for this role, or a path set SHALL NOT establish a
  mean refutation: a fraction expectation is not a violating probability
  mass. The existing replay refusal, parity, bounded-resource and
  cancellation rules continue to apply.
- The mean-certificate checker SHALL reject a valid document that fails the
  strict refutation comparison, including equality, with `ThresholdMissed`
  at the initial product key. A `lower` for `>= θ` or `upper` for `<= θ`
  SHALL be rejected `Malformed` at `kind`, even if its number lies on the
  wrong side. Failed certificate conditions SHALL retain FR-201's typed
  rule and locus. Each such rejection SHALL settle `inconclusive`,
  `CertificateRejected{rule, at}`. A witness disagreeing with the checked
  policy or failing to attain an exact extremum SHALL settle `inconclusive`,
  `ReplayParity`, without accepted evidence. Identity and objective/base
  mismatches SHALL retain FR-201's existing typed refusal.
- For a fraction base, the checker SHALL enumerate the full stopped product
  for `exact` and `upper` documents. A `lower` document MAY name a subset,
  including one explored before a caller limit, under FR-1042's lower
  conditions; the checker SHALL expand its named states and successors,
  assigning each unnamed successor the fraction payoff's least value 0.
  An independently accepted partial `lower > θ` SHALL refute `<= θ`,
  including a maximum under every scheduler, without an upper counterpart.
  The checker SHALL still enforce its own live limits and cancellation;
  a stopped check SHALL return incomplete without accepted evidence.
- For a quantile claim, replay SHALL classify each path as violating or
  not activated, sum their exact probabilities into `V` and `N`, and apply
  FSpec FR-413's two-mass rule: `quantile q of M <= c` refutes when
  `V > (1 − q) · (1 − N)`; `quantile q of M >= c` refutes when `V > 0` and
  `V >= q · (1 − N)`. A path set that fails the rule SHALL settle
  `inconclusive`, `ReplayParity`. Subsystem evidence for a quantile claim
  SHALL carry a `Lower` certificate for `V` and one for `N`, and the same
  rule SHALL apply to their values.
- For an `on each` instance, replay SHALL apply FSpec FR-413's conditioned
  rule the same way: a path is violating when it reaches a first activating
  state (FR-196) and its event read from there is false under `>= θ` or true
  under `<= θ`, and not activated when it ends at a waiting state from which
  replay's own graph search finds no first activating state reachable; it
  refutes when `V > (1 − θ) · (1 − N)` for `>= θ` and `V > θ · (1 − N)` for
  `<= θ`. Every path SHALL start at the initial key of the counterexample's
  `instance`, whose object SHALL belong to the claim's `on each` population
  in the start snapshot.
- The witness scheduler SHALL be defined on the evidence's states only:
  memoryless and deterministic, or memoryless and randomized for a claim
  with a fairness set (FR-200), or for the derived TS-5 observation
  admissibility of a digital timed subject (ADR-028 §13a) even without an
  authored fairness set. The policy covers its reachable recurrent
  continuation support as well as the finite quantity evidence; no implicit
  default choice or absorbing goal self-loop establishes admissibility.
- Evidence on a partial product SHALL settle the item when it is a path set
  or a `Lower` certificate refuting a `<= θ` bound, or a `Lower` proof of a
  `>= θ` bound, found before a limit stopped exploration (XV-5).

### Replay

#### Checked-subject long-run, reward and event-avoidance subsystem entry

Layer 6 SHALL expose a checked-subject subsystem replay entry for untimed
long-run fractions, expected rewards and unwindowed eventual, always and
until claims with an
empty fairness set and no timed choices, taking the checked package, admitted
subject, actual claim occurrence and binding, typed FR-413 evidence, caller
limits and cancellation. This entry's workload profile requires a resolved
workload with no free choices. It SHALL bind the certificate to the item and
claim in the checked package, then rebuild the workload-induced chain or the
chain induced by the witness scheduler. A workload counterexample in this
profile SHALL have no scheduler. An every-scheduler counterexample SHALL
carry the deterministic memoryless scheduler required by FR-200; replay
SHALL reject a missing, extra, non-deterministic or non-memoryless scheduler.
Other replay profiles retain their existing workload and scheduler rules.

Over several admitted initial states the evidence SHALL name one of them, and
replay SHALL root the entry at that state alone: the chain it rebuilds, the
scheduler's coverage of that chain and the strict refutation comparison all
start there. Evidence whose certificate does not hold at the named state, or
whose named state meets the bound, yields no token, whatever the other
initial states' values. This follows FR-203's aggregation across initial
states, under a workload and over every scheduler alike.

For a long-run certificate the entry SHALL run the independent FR-412
`long-run` checker over the rebuilt chain, including complete bottom
component coverage and each gain-bias equation, then apply the strict
refutation comparison in Behavior above. For an expected-reward certificate
it SHALL run the independent FR-412 `lower` or `upper` checker over the
rebuilt chain, including properness ranking when required, then apply the
strict comparison. For an event-avoidance certificate it SHALL independently
derive the induced chain's event-free bottom components, check the
certificate's lower bound for the probability of reaching their union, and
apply the strict complement comparison. The checker SHALL not use analyzer
values, policy optimality assertions, an engine-built graph, or proof-side
acceptance as a substitute for these checks.

For `eventually holds(E)` with a `<= θ` bound, and for `always holds(P)` and
`holds(A) until holds(B)` with either bound, the event-avoidance
check SHALL use the same machinery over the complete reachable finite
induced chain, reading each state predicate with the actual checked
occurrence, infinite-trace profile and binding, and absorbing each decided
state as the acyclic state-predicate subset below decides it: for
eventually, an E state accepts; for until, a
B state accepts even when A is false and a state satisfying neither A nor B
rejects; for always, a not-P state rejects, including before a later P
state. A genuine model terminal keeps its state predicates on its infinite
stutter. The checker SHALL derive that chain's bottom strongly connected
components and classify each one: a component holding an accepting decided
state accepts, one holding a rejecting decided state rejects, and a
component with no decided state rejects for eventually (E is never reached)
and for until (B is never reached, as
FSpec FR-411 counts remaining in A-and-not-B as missing B) and accepts for
always (not-P is never reached). For a `>= θ` bound the violated quantity is
the probability of reaching the union of rejecting components, and the
checked lower bound SHALL exceed `1 − θ`; for a `<= θ` bound it is the
probability of reaching the union of accepting components, and the checked
lower bound SHALL exceed `θ`. The checker SHALL require value 1 at every
union state and SHALL apply the ordinary `lower` inequalities and progress
ranks, as in the eventual role. The checker SHALL confirm the union is
closed and correctly classified; a producer-supplied component set or
classification is not evidence. The eventual `>= θ` case coincides with the
event-avoidance check above. The always `<= θ` case is the eventual
event-avoidance check for the event not-P, with the comparison `> θ`, not
`> 1 − θ`; the always `>= θ` case is a lower bound on reaching not-P.

For every event-avoidance certificate in this entry, a certificate whose
conditions hold but whose checked initial lower bound fails the strict
comparison, including equality, SHALL be rejected `ThresholdMissed` at the
initial product key and SHALL settle `inconclusive`,
`CertificateRejected{ThresholdMissed, at}`, without a token.

The entry SHALL return opaque reproduced evidence bound to the package,
claim, binding, scheduler (when present), and checked certificate only after
the certificate has passed its counterexample-role checks and a final
cancellation poll. EN-5 SHALL settle `refuted` only with that matching
evidence. A bare engine value, a proof-side acceptance without the strict
refutation comparison, a certificate for another item or a disagreement
SHALL produce no token. Rejections retain FR-201's typed rule and locus and
settle `inconclusive`; exhaustion and cancellation retain the actual typed
`incomplete` cause. This entry adds no proof-side acceptance and does not
change the existing certificate document shapes.

#### Checked-subject mean-certificate replay entry

The producer and checker SHALL restrict ordinary expected-elapsed chosen-delay
chain and mean-policy refutations to free-delay subjects (FR-922-AC-15). A declared Given or mixed
delay law is not a scheduler's choice of a delay. This evidence-role
restriction does not remove their source admission or their numerical and
law-preserving value/certificate routes.

Layer 6 SHALL expose a checked-subject mean-certificate replay entry taking
`CheckedPackage`, its admitted `ModelSystem`, the claim occurrence and
binding, typed subsystem certificate evidence and witness scheduler,
caller-configured limits and `&Cancel`. Native replay SHALL route
mean/fraction subsystem evidence to this entry. The entry SHALL bind the
claim from the checked package and independently check the original
finite-horizon-measure product under the mean-refutation rules above,
without recompilation or an engine-supplied product, payoff or threshold.
It SHALL return opaque reproduced evidence binding the package, claim,
binding, certificate, base and deciding extremum only after successful
role checking, witness agreement and a final cancellation poll. EN-5 SHALL
require that matching opaque outcome before settling `refuted`. Rejections,
refusals, parity and incomplete outcomes SHALL follow the typed rules above
without reproduced evidence. The wire facade SHALL dispatch mean subsystem
evidence to the same checks after decoding and re-admission; the path-set
entries' unsupported-subsystem restriction does not apply to this entry.

#### Checked-subject path-set entry

In addition to the wire facade below, layer 6 SHALL expose a checked-subject
path-set replay entry for untimed acyclic unbounded reachability claims, the
acyclic infinite-trace state-predicate subset and the bounded event-position
subset below, with no fairness,
one or more initial states, at most one bound instance, and a deterministic memoryless
witness scheduler (or the bound workload). It SHALL take the `CheckedPackage`,
its admitted `ModelSystem`, the claim occurrence and binding, typed path-set
evidence, caller-configured expansion/work/storage limits and `&Cancel`.
This entry decodes no wire and recompiles nothing, as the checked-subject
certificate entry in FR-201 does. It SHALL bind the claim from the package,
rather than accept an engine-supplied predicate or threshold.

For a subject with multiple initial states, typed evidence's initial model
state and complete product key SHALL identify an admitted initial state. Replay
SHALL start every path at that selected state and SHALL NOT combine path masses
from different initial states. This is sufficient for a refutation because
FR-203 aggregates the claim value by the minimum across initial states for
`>=` and by the maximum for `<=`; one initial state whose independently
replayed value violates the bound disproves the aggregate bound. Multiple claim
bindings remain outside this path-set profile.

Typed evidence SHALL retain actual semantic action identities, resolved
`ModelTransition` content and draws, initial and post-state content, and complete
canonical product keys. The entry SHALL reuse the qualified semantic types
(`ScheduledIdentity` and `ModelTransition`) without importing `fsl-analyze`
product/action types or treating local state/action numbers as identities.
The core SHALL independently re-enumerate enabled transitions, evaluate target
predicates, check the scheduler, and recompute exact path mass and prefix freedom
under the Replay rules below. An asserted transition probability, target label,
terminal marker or optimizer result SHALL NOT establish replay agreement.

For an `AtMost` bound `Pr(E) <= theta`, accepted paths SHALL end at their first
target hit and their mass SHALL exceed `theta`. For an `AtLeast` bound
`Pr(E) >= theta`, accepted paths SHALL avoid the target and end at leaves where
the core independently confirms no enabled continuation; their mass SHALL
exceed `1 - theta`. An initial target is a first hit with an empty path; a live
non-target prefix is not a terminal nonreach leaf. These are sufficient
refutations under the bound workload or a consistent deterministic witness
policy; an engine's assertion that a policy is optimal is not replay evidence.

The entry SHALL produce an opaque reproduced-witness token only after all
checks and a final cancellation poll. The token SHALL bind the package, claim
occurrence, subject binding and accepted evidence. Layer-6 EN-5 terminal
construction SHALL require the matching token to settle `refuted` and retain
the probabilistic counterexample evidence in the analyze record. A caller
SHALL NOT construct the token or turn a bare engine verdict into `refuted`.
Replay disagreement/refusal SHALL retain OP-2's `replay_parity`/`replay_refused`
settlement; exhaustion and cancellation SHALL remain `incomplete` without a
token. Claim, package or binding mismatch SHALL refuse before acceptance.

For the unbounded and infinite-trace subsets this entry SHALL report a
cyclic subject unsupported, without a token. Such a subject's refutation is
the checked-subject subsystem entry's (Emission above); EN-5 SHALL NOT
settle the item `unsupported` because this entry does not admit it.
The checked-subject path-set subsets SHALL report unsupported for subsystem evidence,
randomized schedulers, fairness, multiple initial states/instances, timed or
other claim forms outside this slice. It SHALL NOT project them onto this
slice. Mean subsystem evidence uses the separate checked-subject
mean-certificate replay entry above. `Undefined` evidence has its own checked-subject entry
("Checked-subject undefined entry" below), for every form. This additional entry does not change the wire facade obligation, the
broader replay rules, or any public JSON key or witness codec.

#### Acyclic infinite-trace state-predicate path sets

The checked-subject entry SHALL additionally admit `holds(A) until holds(B)`
and `always holds(P)` under `INFINITE-TRACE`, using FR-201's acyclic
state-predicate admission: one initial state, at most one actual S3 binding,
empty fairness, untimed subjects, existing Markov successor restrictions,
minimum `AtLeast`, maximum `AtMost`, or a single resolved workload distribution
with either comparison. Source bounds SHALL retain `MinAtLeast`/`MaxAtMost`
threshold admission in the open interval (0,1); event probabilities 0 and 1
remain valid. Nested/bounded temporal forms, event predicates, rewards,
unresolved workloads and residual post-draw choices outside that admission
SHALL remain unsupported. No horizon or bounded false-extension rule applies.

Before absorbing any outcome, the core SHALL independently enumerate the
original reachable model graph and establish acyclicity apart from implicit
terminal stutter. A cycle beyond an initial or intermediate decided outcome
SHALL still refuse admission. An engine's stopped graph, supplied labels or
terminal flags SHALL NOT establish admission or replay agreement.

Replay SHALL bind the actual checked occurrence, formula, infinite-trace
profile, threshold, scheduler/workload and S3 parameter node/selected instance
from the package and admitted subject. Qualified state-predicate evaluation
SHALL classify position 0 and each actual semantic successor independently.
For until, B decides acceptance even when A is false; neither A nor B decides
rejection; A and not B continues until a decision or a genuine model terminal,
where it rejects because infinite stutter never reaches B. For always, not-P
decides rejection immediately, including before a later P state; nonterminal P
continues, and terminal P decides acceptance because P holds on its infinite
stutter. A live P prefix SHALL NOT establish always. Paths SHALL stop at their
first decision. Terminal closure contributes probability 1 and no fabricated
transition, draw, elapsed time or synthetic state.

Evidence SHALL use actual initial/post-state content, semantic scheduled
identities, resolved model transitions and draws, and FR-196's complete
binding-bearing model-state keys with absent monitor, accumulator and pending
components null, as in FR-201's state-predicate profile. Formula-monitor keys,
local state/action numbers, surrogate predicates, fabricated S3 nodes or
synthetic terminal keys SHALL NOT substitute. This reuses the native evidence
types and independent transition re-enumeration, not the reachability-only
first-target/terminal-nonreach classifier or a trusted solver graph.

Each path SHALL have positive recomputed exact mass. The core SHALL check
pairwise prefix-free, disjoint execution/draw cylinders and deterministic
memoryless scheduler consistency at every represented full choice key.
Distinct supported draws reaching one state remain distinct cylinders;
duplicates SHALL NOT multiply mass. Workload evidence SHALL contain no witness
policy; replay SHALL rederive its exact action and draw weights. A witness
policy need cover only represented choice states and requires no optimality
assertion, because the admitted remaining choices can be extended consistently.

Let R sum the submitted rejecting-path masses and A sum the accepting-path
masses. For minimum `AtLeast theta` (or workload `AtLeast`), every submitted
path SHALL reject and replay SHALL require `R > 1 - theta`; the event probability
under that policy/workload is at most `1 - R < theta`. For maximum `AtMost theta`
(or workload `AtMost`), every path SHALL accept and replay SHALL require
`A > theta`; the event probability is at least A. These are sufficient bounds,
not an exact whole-event value. Unrepresented mass SHALL remain unknown.
Equality, insufficient mass, opposite-verdict paths, duplicate/overlapping
cylinders or continuation past a decision SHALL yield replay parity without
a reproduced token.

EN-5 SHALL emit this subset's path evidence only from exact results. `Bounds`
intervals and `PrecisionBudget` SHALL NOT be relabelled exact. The existing
opaque matching-token and retained-evidence settlement contract applies;
certificate acceptance, a bare engine verdict or a reachability witness alone
SHALL NOT settle these events refuted. Refused predicates and unsupported
inputs retain their typed outcomes. Expansion/work/storage/arithmetic exhaustion
and cancellation, including original-graph admission and the final acceptance
poll, SHALL yield no truth, reproduced token or accepted evidence in a refuted
record. This entry adds no wire spelling or shared FR-413 codec; that facade
remains blocked on the closed shared contract prerequisite.

#### Bounded checked-subject path sets

The same native entry SHALL additionally admit origin-activated untimed
`eventually[0,h] holds(P)` and `always[0,h] holds(P)` (FR-201's bounded
subset, including its reading of an unwindowed atom claim `holds(P)` as
`eventually[0,0] holds(P)`, which replay applies unchanged), with finite
nonnegative event-position horizon h,
one initial state and at most one admitted binding, for minimum `AtLeast`,
maximum `AtMost`, and a bound workload with either comparison. Admission SHALL
retain FR-201's bounded subset's supported Markov successor restrictions and
single resolved workload distribution; unsupported residual post-draw choices
SHALL NOT be silently resolved by selecting a successor. Other temporal forms,
timing, rewards, fairness and randomized policies remain outside this increment.
The unbounded subset retains its existing semantics.

Replay SHALL independently bind the actual checked claim occurrence, threshold,
formula, profile and scheduler/workload from the `CheckedPackage` and admitted
`ModelSystem`. For an `over` claim the monitor context SHALL use the actual S3
parameter node and selected instance key, as FR-201's bounded checker does;
an alias, fabricated parameter node or engine-supplied predicate SHALL NOT
replace it. The existing item/package and binding checks and reproduced-token
settlement contract apply unchanged.

The core SHALL use `fsl-eval`'s qualified bounded-monitor initialization, step,
canonical key and terminal false-extension operations. It SHALL read position 0
once, advance one position per actual resolved model step, include position h,
and stop a path at its first decided verdict. Complete initial and post-product
keys SHALL carry FR-196's actual formula-monitor context, parsed automaton key
and remaining horizon/debts; decided keys SHALL use the counter-free absorbing
verdict. Local monitor indices, model-only keys, a null monitor and unbounded
reachability keys SHALL NOT substitute for them. An undecided state's rank
context is its independently rederived remaining future positions/debts, and a
decided state's is 0, as in FR-201; this adds no witness rank field. Revisits to
one model state at different remaining horizons SHALL remain distinct product
states. A raw model cycle SHALL NOT cause rejection when the finite undecided
monitor product terminates. Replay SHALL NOT run the unbounded raw-graph
acyclicity test or search beyond h to decide this bounded event.

At an undecided model leaf, replay SHALL independently establish that there is
no enabled continuation and apply qualified terminal false-extension closure.
This closure contributes mass factor 1 and no model step, draw or elapsed time;
the final supplied model-step key remains the actual post-observation key, and
the closed decision is derived by replay. It SHALL NOT require fabricated
stutter steps or treat a live non-target prefix as a rejecting leaf. Horizon
exhaustion may decide rejection at a live model state. Horizon 0 is decided by
the initial position alone, permitting an empty path with mass 1 when its
verdict is the required one.

Every represented path SHALL have positive independently recomputed exact
probability, rederived semantic steps/draws and keys, and pairwise disjoint
prefix-free execution cylinders. Duplicate paths and paths that continue past
a decided verdict SHALL fail replay agreement. Under every scheduler, the
deterministic witness policy SHALL agree at every represented full product key;
it need cover only the evidence's choice states. Remaining finite-horizon
choices can be extended arbitrarily to enabled choices, so no assertion of
optimality is required. Under a workload the policy SHALL be empty, and replay
SHALL independently rederive the workload's exact action/draw probabilities.
Distinct represented draws into one post-state retain disjoint cylinders;
their probabilities SHALL NOT be duplicated by naming the same draw twice.

Let R be the sum of represented rejecting-path probabilities, and A the sum of
represented accepting-path probabilities, under that consistent policy or
workload. For `AtLeast theta`, every submitted path SHALL decide rejection and
replay SHALL reproduce a refutation only if `R > 1 - theta`: the actual event
probability under that scheduler/workload is at most `1 - R < theta`, hence
the minimum also fails. For `AtMost theta`, every submitted path SHALL decide
acceptance and replay SHALL reproduce only if `A > theta`: the event probability
under that scheduler/workload is at least A, hence the maximum also fails.
Unrepresented mass SHALL NOT be assumed accepting or rejecting. These are
sufficient path-set bounds, not claims that the represented mass is the exact
whole event probability. Equality, insufficient mass or an opposite-verdict
path SHALL yield replay parity without a reproduced token.

This increment SHALL emit bounded path evidence only from FR-197 `Exact`
results. `Bounds`, `PrecisionBudget`, refused predicates, unsupported shapes,
unreplayed engine results and certificate acceptance alone SHALL NOT become a
bounded refutation or reproduced token. Expansion/work/storage/arithmetic
exhaustion and cancellation, including the final acceptance poll, SHALL preserve
their original non-truth outcomes with no token or accepted probabilistic
evidence in a refuted record. The global FSpec FR-413 witness wire still lacks
the closed bound, scheduler-choice and semantic product-action/key contracts
needed by this slice. Its facade remains blocked on that shared-owner work;
this increment specifies native typed overload behavior only and introduces no
JSON spelling, wire schema or transport capability.

#### Checked-subject undefined entry

Layer 6 SHALL expose a checked-subject entry for `Undefined` evidence beside
the path-set entries above, taking the `CheckedPackage`, its admitted
`ModelSystem`, the claim occurrence and binding, the typed evidence, the
caller's expansion/work/storage limits and `&Cancel`. It decodes no wire and
recompiles nothing, binds the claim, profile, scheduler or workload,
fairness set, `over` binding and `on each` instance from the package, and
issues the same opaque reproduced-witness token on agreement. It admits every
form EN-5 reads during FR-196's build, under a workload and under every
scheduler with or without fairness: the bounded event-position forms through
`fsl-eval`'s qualified bounded monitor (`eventually[0,h]` and `always[0,h]`),
the unbounded infinite-trace forms through qualified state-predicate
evaluation, bounded measures through FR-1043's measure and fraction control,
expected rewards through each step's reward and long-run fractions through
each position's predicate and weight; a timed subject uses FR-921's own
timed enumerator.

- Each step SHALL be re-executed as a path-set step is below, with positive
  exact probability. Under every scheduler each step SHALL take the witness
  scheduler's choice at its complete product key, and a complete key that
  repeats on the path SHALL settle `ReplayParity`, since the memoryless
  scheduler the evidence names is not defined there; a step that departs
  from the scheduler refuses `invalid_runtime_input`/`invalid-value`. Under a
  workload no scheduler is involved and a repeated key is admitted.
- Replay SHALL rebuild the claim's control along the path with those
  qualified operations, not EN-5's, and SHALL require it to be undecided at
  every position before the read (for an unbounded form, no target or
  failure reached): a claim already decided reads no later value, so an
  undefined value after its decision refutes nothing.
- At the read, the first undefined evaluation in ADR-018 UE-5's order SHALL
  be at the evidence's `where` (locus, position and complete pre-read
  product key) with its cause, and SHALL equal the item's
  `UndefinedEvaluation` cause; the bound plays no part. Any other outcome
  SHALL settle `ReplayParity` without a token. Exhaustion and cancellation
  SHALL remain `incomplete` without a token.
- The FSpec FR-413 `undefined-path` writer SHALL write the evidence's
  `UndefinedEvaluation` as the `undefined` member, with
  `where.product_state.key` the complete pre-read `ProbabilityProductKey`.

#### Wire facade and shared evidence checks

- `replay_probabilistic_witness` SHALL decode `wire` through FR-098's
  canonical `ByteProvision` and recompile path, passing `replay_limits` to
  `decode_replay_request` so the encoded request is bounded by
  `replay.input_bytes` before provision access. It SHALL re-admit the initial
  states, universes and expansion limits in `subject`, as FR-128 does. It
  SHALL NOT accept or reuse an EN-5 solver product as trusted replay data.
- For a path set it SHALL re-execute each path through `ModelSystem`:
  rederive the named semantic action and complete post-key, select each
  step's successor by its post-state; check that each
  drawn value lies in its support; over every scheduler, and under a workload
  at a state with a free delay, check that each step takes a choice the
  witness scheduler gives positive probability at its product state;
  recompute each path's probability exactly, as the product
  of its draw probabilities and the scheduler's choice probabilities, or of
  its step probabilities under the workload; evaluate the event with SM-1;
  check that the paths are pairwise prefix-free; and check the sum against
  the bound.
- For `Undefined` evidence it SHALL apply the checks of the
  checked-subject undefined entry above: re-execute the path as a path of a
  path set, check that every step has positive probability, and evaluate
  the claim's letters along it by ADR-018 UE-5, with no sum against the
  bound. The first undefined evaluation at `where` with an equal cause
  SHALL settle `reproduced-with-evaluated-witness`; any other result
  SHALL settle `inconclusive`, `ReplayParity`.
- For subsystem evidence other than a mean certificate it SHALL rebuild
  the induced chain over the certificate's support by applying the witness
  scheduler, and run FR-201's checker on it. For a mean certificate it
  SHALL check the original finite-horizon-measure base product, preserving
  its workload, minimum or maximum optimization and the coverage rules
  above; applying the witness scheduler SHALL NOT replace that base with
  an induced-chain objective.
- Digital replay SHALL distinguish UnitDelay in running, EnterIdleDelay
  from quiescent running, IdleDelay from idle-ready/idle-delayed and
  IdleObserve only from idle-delayed. It SHALL check their actual
  clock/deadline/tail post-state, elapsed1/scale versus0, and no-letter
  versus current-clock stutter letter. A pending discrete resolution applies
  only its already-delayed discrete relation. Target predicates are checked
  on observations only; a goal observation terminates the quantity, not
  the original subject continuation required for admissibility.
- Region bounded-window replay (FR-196 "Idle tail of a timed window
  monitor") SHALL accept an `EnterIdleTail` step only from a quiescent
  running state of that product, as FR-196 item 1 enables it, and SHALL
  check that the step takes no time, reads no letter and reaches the key
  of its source with `tail` `"idle-entry"`, every other member byte for
  byte unchanged; any other `EnterIdleTail` step refuses
  `invalid_runtime_input`/`invalid-value`. A path that reaches a tail-entry
  state ends there. Replay SHALL evaluate the claim's event on such a path,
  and SHALL value a tail-entry state of subsystem evidence, as that
  state's tail value for the item's optimization (1: the event holds; 0:
  it fails), computed by the checker's own tail search of FR-921 item 7
  under FR-196 items 3 to 6, never read from the witness or from EN-5. A
  tail search that reaches its limit stops replay with FR-203's
  `Incomplete(LimitReached{MaxStates, value, exact_prob.max_states})`; it
  settles neither `refuted` nor `ReplayParity`.
- With a fairness set it SHALL check every reachable bottom strongly
  connected component of the induced chain meets FR-200's fair
  end-component condition. For a digital TS-5 subject it SHALL additionally
  rederive observation edges and require an observation edge in every
  reachable recurrent component on the original continuation graph,
  irrespective of authored fairness. Actual TA-5 zero-delay-cycle refusal
  and positive delays still apply. This is almost-sure admissibility; it
  does not exclude probability-zero non-progress draw sequences or impose
  a finite observation period. An absorbing analysis sink does not pass
  this check in place of a real continuation.
- Agreement SHALL settle `reproduced-with-evaluated-witness` and the item
  `refuted`. A sum at or below the bound, paths that are not prefix-free, an
  event that evaluates the other way, or an unfair/TS-5-inadmissible witness SHALL settle
  `inconclusive`, `ReplayParity`.
- A step that is not enabled, a value outside its
  support, or a choice the scheduler gives probability 0 SHALL refuse
  `invalid_runtime_input`/`invalid-value`.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-202-AC-1 | §15.4's `Deliver`: a one-path set (`send_b` lost, `send_b` lost) with scheduler `send_b` at both live states replays `refuted` with path probability `1/25 > 3/100`. §15.2 at `2 ms`: the one-path set (`request`, `attempt` with `d = 3 ms`, `outcome = Ok`) replays with probability `343/5000 > 1/20`. | Test (TC-637) |
| FR-202-AC-2 | §15.4's path with its second step changed to `send_a` refuses `invalid_runtime_input`/`invalid-value` (not the scheduler's choice); with `lost` drawn as a value outside `{true, false}` it refuses the same; the path listed twice settles `inconclusive`, `ReplayParity` (not prefix-free). | Test (TC-637) |
| FR-202-AC-3 | §15.3's per-window claim is refuted with subsystem evidence: a dyadic `Lower` certificate for `Pr(not E)` with value above `1/100`, which replay accepts through FR-201's checker. FR-200-AC-2's `Coin2` witness replays `refuted` and passes the fairness check; the same witness with the scheduler taking `wait` at the live state forever fails the fairness check and settles `inconclusive`, `ReplayParity`. With no authored fairness, FR-196's capped x2 policy chooses IdleDelay3/4 and IdleObserve1/4, gives elapsed value5>3 and replays the threshold refutation; the same choice distribution after each observation supplies almost-sure continuation. A delay-only recurrent policy fails derived observation admissibility. Observe from idle-ready or its operation-identity alias refuses invalid-value; replacing Observe by Delay cannot reproduce its letter/post-key/elapsed. | Test (TC-637) |
| FR-202-AC-4 | With `max_witness_paths` 0, §15.4's refutation carries subsystem evidence instead of a path set and still replays `refuted`. Replaying one envelope twice gives equal outcomes. | Test (TC-637) |
| FR-202-AC-7 | Given a `ReplayRequestWire` whose measured encoded size is `B`, when the replay facade receives caller-configured `ReplayLimits` with `input_bytes = B - 1`, it returns `ReplayRefusal::Request(ReplayRequestRefusal::BoundExceeded(BoundExceeded { bound: B - 1, actual: B }))` before byte-provision lookup or recompile. | Test |
| FR-202-AC-6 | Over the two-point model (`M` 1 or 3, probability 1/2 each), the path to `M = 1` (`V = 1/2`, `N = 0`) replays `refuted` for `quantile 0.5 of (M) >= 3` (`M` is a placeholder for the claim's parenthesised measure) (equality refutes), and settles `inconclusive`, `ReplayParity` for `quantile 0.9 of (M) >= 3`, which holds. Over its variant that activates with probability 1/2 (`M` 1 or 3 with probability 1/4 each), the path set of the `M = 1` path and the not-activated path (`V = 1/4`, `N = 1/2`) replays `refuted` for `quantile 0.5 of (M) >= 3`, and the `M = 1` path alone settles `inconclusive`, `ReplayParity`. | Test (TC-637) |
| FR-202-AC-8 | FR-204-AC-10's `Detour` maximum witness (`FreeDelays` rows given `[1]` to `B` delay 2 and given `[3]` to `B` delay 1, path set `A` at 1 ms and `B` at 1 ms followed by `G` at 2 ms) replays `refuted` with `3/4 > 7/10`, the first step's merged probability `1/2` recomputed from row `[1]` and the `B` step's `1/2` from row `[3]`. The same witness with its rows swapped in order, with the row given `[3]` removed, with `B` delay 4 (outside `[1, 3]`), or as a `Choice` naming `WorkloadResolve{B, 1}` at that state refuses `invalid_runtime_input`/`invalid-value`. | Test (TC-637) |
| FR-202-AC-5 | FR-196-AC-5's `Undefined` evidence (`drop` with `b = 0`, `UndefinedEvaluation{where: 1, cause: absent-key}`) replays `refuted`; the same evidence with `where` set to 0 settles `inconclusive`, `ReplayParity`. | Test (TC-641) |
| FR-202-AC-9 | A checked-subject acyclic reachability fixture replays a target-first-hit path set of mass `2/3` against `AtMost 1/2` and a terminal-nonreach path set of mass `2/3` against `AtLeast 1/2`; each produces a token permitting only its matching EN-5 refuted record, with the accepted evidence retained. Repeating replay gives equal semantic outcomes. Neither replay needs an emitted package or analyzer graph types. | Test |
| FR-202-AC-10 | In AC-9, altering the claim occurrence, package or binding refuses; altering an action, draw, post-state or full key cannot produce a token. Duplicate/prefix-overlapping paths, inconsistent scheduler choices, an earlier target on a first-hit path, and a live non-target leaf cannot reproduce a refutation. Mass equal to the relevant threshold yields replay parity. | Test |
| FR-202-AC-11 | A pre-cancelled call, cancellation at the final acceptance poll, or exhaustion of each configured expansion/work/storage limit returns incomplete without a token or a refuted record. For this path-set entry, unbounded cyclic, randomized-policy, and multiple-binding inputs, timed inputs outside the explicit FR-202-AC-8 / FR-204-AC-10 `Detour` FreeDelays witness, subsystem inputs outside the explicit FR-202-AC-3 §15.3 per-window subsystem witness, and fairness inputs outside the explicit FR-202-AC-3 / FR-200-AC-2 `Coin2` fair witness report unsupported without a token. The timed, subsystem, and fair witnesses remain admissible and replay as AC-8 and AC-3 state. A caller cannot construct a reproduced token or settle EN-5 refuted from a bare engine result. | Test (TC-637) |
| FR-202-AC-12 | A cyclic undelivered model has action slow delivering with probability 1/2 and otherwise returning undelivered, and fast delivering with probability 3/4 and otherwise returning undelivered. For origin eventually[0,2] holds(delivered), slow at both full choice keys refutes minimum AtLeast 4/5 with the two-failure path of mass 1/4 greater than 1/5; fast at both keys refutes maximum AtMost 9/10 with first-hit paths of masses 3/4 and 3/16, sum 15/16. Equal-weight resolved workload has per-step delivery 5/8: all two-failure action/draw cylinders sum to 9/64 and refute AtLeast 7/8; all first-hit cylinders sum to 55/64 and refute AtMost 4/5. Each produces only its matching token and refuted record retaining evidence; repeat replay gives equal semantic outcomes. | Test |
| FR-202-AC-13 | AC-12 initial and one-failure states share model content but carry different complete formula keys with remaining contexts 2 and 1. Changing a supplied key to a model-only key, null/local-index monitor, another remaining horizon or binding prevents a token. Rebinding to a changed source package, horizon, threshold, claim occurrence, actual S3 over-parameter node or selected instance prevents reuse of the original token/evidence as an accepted refutation of that item. A checked source with two possible object values is restricted to one admitted over binding; replay uses that object's predicate and actual S3 node, never a fabricated binding node. | Test |
| FR-202-AC-14 | At horizon 0, initially true P gives an empty accepting path of mass 1 refuting AtMost 1/2, while initially false P gives an empty rejecting path refuting AtLeast 1/2; opposite-verdict empty paths yield parity. At horizon 2, a terminal initially false P closes by false extension with mass 1 and no fabricated stutter step, refuting AtLeast 1/2. A live undecided prefix after one failure does not refute; after two failures horizon rejection does, even though another model action is enabled. An initial true P path extended by an operation cannot reproduce. | Test |
| FR-202-AC-15 | In AC-12 a missing represented path cannot be counted, equal-threshold represented mass yields parity, and a changed action/draw/post-state, duplicated draw-cylinder, overlapping path or inconsistent choice at one full key cannot produce a token. First-hit masses under slow are only 3/4 and cannot refute AtMost 4/5. A policy may choose different enabled actions at the same model content with different remaining horizons; this is a consistent full-product policy. | Test |
| FR-202-AC-16 | AC-12 replay with pre-cancellation, cancellation at its final acceptance poll, or each configured expansion/work/storage/arithmetic budget exhausted returns its typed incomplete cause with no truth, token or accepted evidence in a refuted record. A refused predicate preserves its typed refusal; FR-197 Bounds and PrecisionBudget, unsupported bounded until/reward/timed/fair inputs, subsystem evidence and nonreplayed exact results produce no bounded path-set reproduced token. The native entry needs neither S4 emission nor FSpec FR-413 document transport. | Test |
| FR-202-AC-17 | Until fixture: initial A-and-not-B has actions a and b reaching B-and-not-A with probabilities 1/4 and 3/4, otherwise neither-A-nor-B followed by terminal B. At threshold 1/2, a's rejecting cylinder of mass 3/4 refutes minimum AtLeast, and b's accepting cylinder of mass 3/4 refutes maximum AtMost. Equal-weight resolved workload has accepting and rejecting mass 1/2 each: its rejecting cylinders refute AtLeast 3/5 and accepting cylinders refute AtMost 2/5. All four produce only their matching reproduced token and retain semantic evidence; repeat replay gives equal outcomes. The failure prefix stops before its later B; the B-and-not-A path accepts. | Test |
| FR-202-AC-18 | Always fixture: initial nonterminal P has actions a and b reaching terminal P with probabilities 1/4 and 3/4, otherwise not-P followed by terminal P. At threshold 1/2, a's not-P cylinder of mass 3/4 refutes minimum AtLeast and b's terminal-P cylinder of mass 3/4 refutes maximum AtMost. Equal-weight resolved workload refutes AtLeast 3/5 with rejecting mass 1/2 and AtMost 2/5 with accepting mass 1/2. Later P cannot repair the not-P prefix; the initial live P alone cannot be accepted. | Test |
| FR-202-AC-19 | With admitted threshold 1/2, empty paths of mass 1 refute AtMost for initial B-and-not-A until and initial terminal-P always; empty paths refute AtLeast for initial neither-A-nor-B until, terminal A-and-not-B until, and initial not-P always even with a later terminal P successor. Terminal A-and-not-B has until probability 0 and terminal P has always probability 1 without a fabricated stutter step. Source threshold endpoints remain refused; probabilities 0 and 1 are admitted. | Test |
| FR-202-AC-20 | In AC-17/18, changed source/package, foreign claim occurrence or S3 binding refuses identity mismatch; a changed formula that changes the represented verdict, changed threshold to equality, changed actual action/draw/post-state/full key, fabricated binding node, missing binding component or a formula-monitor key prevents a token. Formula spelling alone need not fail if the actual bound claim has identical semantics and identity checks pass. A wrong-verdict path, live undecided prefix, path extended beyond first success/failure, duplicate cylinder or prefix overlap yields no reproduced token; insufficient/equal mass yields replay parity. | Test |
| FR-202-AC-21 | AC-17/18 two evidence paths demanding different actions at one complete choice key fail policy consistency; a policy under a resolved workload fails replay. Distinct supported draws reaching the same post-state contribute their separate exact masses once, while repeating a draw cannot increase mass. A raw reachable cycle beyond initial B for until or initial not-P for always is not admitted to this path-set subset despite immediate absorption and yields no path-set token; EN-5 refutes such a subject through the checked-subject subsystem entry instead (FR-202-AC-36 to FR-202-AC-39 and FR-202-AC-42) and does not settle it `unsupported`. The refusal concerns the path-set subset only: no whole-graph ordering is a precondition of deciding an initial verdict, so the subsystem entry and its replay decide initial B or initial not-P first and are never refused for the cycle (FR-202-AC-46; FSpec FR-412-AC-28). Acyclic counterparts remain admitted. Fairness, timed/reward/nested/bounded forms, multiple initials/bindings, unresolved workload, subsystem and randomized-policy evidence remain unsupported in this path-set subset. | Test |
| FR-202-AC-22 | AC-17/18 pre-cancellation, cancellation at final acceptance, or exhaustion of each caller expansion/work/storage/arithmetic limit during original admission or replay preserves its typed incomplete outcome with no truth, token or accepted evidence in a refuted record. Refused predicates preserve refusal. Bounds, PrecisionBudget, certificate acceptance alone and unreplayed exact engine verdicts cannot settle refuted. Native replay needs no emitted package or witness wire codec and imports no analyzer graph types. | Test |
| FR-202-AC-23 | Over FR-201-AC-56's `Health` chain (value `81/100`), `probability >= 0.9 [always[0,2] holds(ok)]` is refuted by the checked-subject bounded entry with the rejecting cylinders fault after one step (`1/10`) and fault after two steps (`9/100`), mass `19/100 > 1/10`; the cylinder that reaches the accepting decided key after position 2 (`81/100`) refutes `probability <= 0.8 [always[0,2] holds(ok)]`. The rejecting set without its second cylinder (mass `1/10`, equal to `1 − 0.9`) yields replay parity, and a cylinder naming a model-only key yields no reproduced token. | Test |
| FR-202-AC-24 | The checked-subject undefined entry reproduces FR-202-AC-5's `Coin` evidence (`drop` with `b = 0`, `where` position 1, `absent-key`) for `probability >= T [ always[0,3] holds(c.v = 0) ]` at `T` 0.5 and 0.01 alike, with no emitted package; for `probability >= 0.5 [ always[0,3] holds(c.v = 1) ]`, whose monitor rejects at position 0, a forged undefined path to position 1 settles `ReplayParity` without a token. | Test (TC-3153) |
| FR-202-AC-25 | `Coin` with a further operation `keep` that never deletes, under every scheduler: AC-24's claim is refuted by the undefined path `drop` with `b = 0` and the scheduler entry `drop` at the initial key, although a scheduler that always takes `keep` keeps `c.v` defined; the same path with the entry `keep` at that key refuses `invalid_runtime_input`/`invalid-value`. | Test (TC-3153) |
| FR-202-AC-26 | Under the infinite-trace profile `probability >= 0.5 [ eventually holds(c.v = 1) ]` over `Coin` is reproduced by the checked-subject undefined entry with the path `drop` with `b = 0`, `where` position 1 and a pre-read key whose monitor and accumulator are null. Under `Even` the path `drop` with `b = 1` (which returns to the initial complete key) then `drop` with `b = 0`, probability `1/4`, `where` position 2, also replays; under every scheduler over the `keep` variant that path settles `ReplayParity`, because its key repeats. Pre-cancellation, cancellation at the final poll and exhaustion of each expansion, work or storage limit return `incomplete` with no token. | Test (TC-3153) |
| FR-202-AC-27 | Through the checked-subject mean-certificate replay entry, FR-1043-AC-5's workload mean `5/12` refutes `>= 1/2` using subsystem evidence containing the independently accepted `exact` `fraction` certificate; the same document checks in its refutation role despite missing the proof threshold. An unchecked document, an unreplayed engine value or a path set yields no accepted mean-refutation evidence. | Test |
| FR-202-AC-28 | FR-1043-AC-8's minimum `11/48` with an accepted `upper` bound `1/4` refutes every-scheduler `>= 1/2`; its maximum `5/12` with an accepted `lower` bound `2/5` refutes every-scheduler `<= 1/3`. A valid `lower` minimum document with initial bound `1/5` at `>= 1/2`, and a valid `upper` maximum document with initial bound `1/2` at `<= 1/3`, each reject `Malformed` at `kind` and settle `inconclusive`, `CertificateRejected`; their conditions hold but their refutation roles are wrong. | Test |
| FR-202-AC-29 | AC-27's exact `5/12` at `>= 5/12` or `<= 5/12`, and a valid workload `upper` bound `1/2` at `>= 1/2`, each reject `ThresholdMissed` at the initial key and settle `inconclusive`, `CertificateRejected`. Changing identity or base payoff/optimization retains the typed refusal; invalid certificate values settle `inconclusive`, `CertificateRejected{InequalityFails, at}`; a disagreeing witness policy settles `inconclusive`, `ReplayParity`; cancellation or a caller limit preserves its typed incomplete result without accepted evidence. | Test |
| FR-202-AC-30 | A mean minimum refutation with a slack `upper < θ` for which both the optimizer's attaining action and a different canonical-first action satisfy every FR-1042 condition emits a witness matching the independently checked policy: with no hint it uses the canonical-first satisfying full-product action; with a representable valid hint it uses that hinted action. Both replay as refuted. An old optimizer witness disagreeing with the checked selection settles `inconclusive`, `ReplayParity`; implicit stutter or post-state selection uses the same rule without a fabricated policy identity. | Test |
| FR-202-AC-31 | For the workload long-run fraction reproduction with transition weights 99:1 and claim `long-run fraction >= 0.995`, EN-5 emits no scheduler and its `long-run` subsystem certificate is independently checked against the rebuilt workload chain; because the checked initial value is below `0.995`, replay returns matching reproduced evidence and the item settles `refuted`. Equality, a proof-side acceptance without the strict comparison, or a bare engine value yields no token. | Test (TC-3156) |
| FR-202-AC-32 | For the workload expected-total reproduction with transition weights 99:1 and claim `expected total <= 1`, EN-5 emits no scheduler and a `lower` expected-reward certificate whose checked initial lower bound is strictly greater than 1. Replay checks its FR-412 inequalities, binds the workload-induced chain, applies `> 1`, returns matching evidence and settles `refuted`; a bound equal to 1 or an unreplayed value does not. | Test (TC-3157) |
| FR-202-AC-33 | Under the no-random-line expected-total variation, retain the degenerate case separately: when the initial state already satisfies the target, `expected total >= 1` has value 0, an empty scheduler, and an `upper` expected-reward certificate below 1; replay settles `refuted` without requiring a scheduler choice. Also require a non-empty witness case: a `Service` starts down, each `call` earns 1, and `call(ok=true)` moves it up; under every scheduler, `expected total >= 2` has minimum value 1. The counterexample includes the deterministic memoryless choice `call(ok=true)` at down and an `upper` certificate with down = 1, up = 0, and properness evidence. Replay rebuilds that scheduler's chain, checks the certificate and `< 2`, and settles `refuted`; omitting the down choice or changing it to `call(ok=false)` prevents acceptance. | Test (TC-3158) |
| FR-202-AC-34 | For the unwindowed `eventually` variation under every scheduler without a `random` line, claim `probability >= 1/2` has value 0. EN-5 emits a deterministic memoryless scheduler and an event-avoidance `lower` subsystem certificate with initial lower bound `> 1/2`; replay independently derives the event-free bottom component, checks the certificate and strict complement comparison, and settles `refuted`. A cyclic avoiding chain is accepted without a finite path set; a component containing an event state, a missing scheduler, or equality yields no token. | Test (TC-3159) |
| FR-202-AC-35 | An expected reward whose exact engine value is `+infinity` and whose claim is `expected total <= 1` settles `refuted` only when replay checks a finite `lower` certificate with initial lower bound `> 1`; the result carries the replayed counterexample and no infinite `ExactEntry` or fabricated finite exact value. If the value is finite and the same lower certificate conditions hold, the existing finite refutation path applies. A proof-side certificate is still checked with its original inclusive claim-side rule. | Test (TC-3160) |
| FR-202-AC-36 | A two-state workload chain: `ok` satisfies P and moves to `ok` and to `down` with `1/2` each; `down` does not satisfy P and returns to `ok` with 1. `probability >= 0.9 [always holds(P)]`, no window, has exact value 0. EN-5's acyclicity admission finds the cycle, and an instrumented path-set search observes no call. EN-5 emits no scheduler and a `lower` certificate with `x(ok) = 1`, `x(down) = 1`, ranks `ok` 1 and `down` 0. Replay, using the independent checker over its own rebuilt chain, derives `{down}` as the only rejecting component, checks the certificate and `1 > 1/10`, returns matching evidence, and the item settles `refuted`, `decisive-counterexample`, retaining the replayed counterexample; it neither settles `unsupported` nor stops `incomplete`. The same certificate with `x(ok) = 1/10` rejects `ThresholdMissed` at the initial key and settles `inconclusive`. If `down` also satisfies P, the value is 1: the claim is not refuted, EN-5 emits no counterexample and starts no path-set search, and its proof-side outcome is the one FR-201 gives today, unchanged by this requirement. | Test (TC-3162) |
| FR-202-AC-37 | Workload chain: `s` satisfies P and moves to `t` and to `u` with `1/2` each; `t` does not satisfy P and returns to `s`; `u` satisfies P and loops at `u`. `always holds(P)` has value `1/2`. `probability >= 1/2` and `probability <= 1/2` are each not refuted: EN-5 emits no counterexample and starts no path-set search, and their proof-side outcome is unchanged by this requirement. `probability >= 3/5` settles `refuted` with the rejecting-union certificate `x(s) = 1/2`, `x(t) = 1`, ranks 1 and 0 (`1/2 > 2/5`); `probability <= 2/5` settles `refuted` with the accepting-union certificate `x(s) = 1/2`, `x(u) = 1`, ranks 1 and 0 (`1/2 > 2/5`). The same two certificates offered for `>= 1/2` and `<= 1/2` sit at equality, reject `ThresholdMissed` at the initial key and yield no token. Giving `u` value 1 and rank 1 in the rejecting-union certificate rejects `RankBroken` at `u`, since `{u}` is an accepting component. | Test (TC-3163) |
| FR-202-AC-38 | Every scheduler: `ok` satisfies P and has actions `stay`, to `ok`, and `leave`, to `down`; `down` does not satisfy P and returns to `ok`. For `probability >= 0.9 [always holds(P)]` the minimum is 0. EN-5 emits the deterministic memoryless scheduler `leave` at `ok` and AC-36's certificate; replay rebuilds the `leave`-induced chain and settles `refuted`. A missing or randomized scheduler is rejected without a token; the scheduler `stay` with the same certificate yields no token, since `{ok}` is then the induced chain's only component and it accepts. For `probability <= 1/2 [always holds(P)]` the maximum is 1: the scheduler `stay` and the accepting-union certificate `x(ok) = 1`, rank 0, settle `refuted`. | Test (TC-3164) |
| FR-202-AC-39 | Until, under a workload. Two states satisfying A and not B alternate deterministically, so `holds(A) until holds(B)` has value 0. `probability >= 1/2` settles `refuted`: the component with no decided state is rejecting, and the certificate with value 1 and rank 0 at both states gives `1 > 1/2`. In a second chain, `s` satisfies A and not B and moves to `s` with `1/2`, to a B-and-not-A state `b` with `1/4` and to a neither-A-nor-B state `n` with `1/4`; `b` and `n` each return to `s`. The value is `1/2`. `>= 3/5` is refuted with the rejecting union `{n}` (`x(s) = 1/2`, `x(n) = 1`, ranks `s` 1 and `n` 0), and `<= 2/5` with the accepting union `{b}` (`x(s) = 1/2`, `x(b) = 1`, ranks `s` 1 and `b` 0). `n` and `b` absorb despite their return to `s`. At `>= 1/2` or `<= 1/2` the same certificates sit at equality, reject `ThresholdMissed` at the initial key and yield no token. | Test (TC-3165) |
| FR-202-AC-40 | Over the engines `Coin` model (initially tails, as in its `data/coin-tails.json`), with the `ev` profile under every scheduler on origin, `probability >= 0.5 [ holds(c.heads) ]` (value 0) is refuted through the bounded checked-subject entry by a counterexample whose `initial` and `initial_key` are the tails state and its rejecting decided key, with one empty path (mass 1) and an empty scheduler: `R = 1 > 1 - 1/2`, and replay reproduces `refuted` with its token. The same empty rejecting path, in a counterexample whose `item` and complete keys are rebuilt for `probability <= 0.5 [ holds(c.heads) ]`, is an opposite-verdict path and replays `ProbabilityWitnessReplay::Parity` without a token; the step 1 counterexample offered unchanged for that claim cannot be reused as its evidence (FR-202-AC-13). A counterexample over the tails subject whose `initial` is the heads state and whose `initial_key` is its accepting decided key is refused, with no token. Over a fixture the test authors, the same `Coin` model with its one coin initially heads (the examples supply no such fixture), an empty path of mass 1 refutes `probability <= 0.5 [ holds(c.heads) ]` (`A = 1 > 1/2`). Each outcome, token, refusal and parity equals the one replay gives for the same claim spelled `eventually[0,0] holds(c.heads)` (FR-202-AC-14), and repeating a replay gives equal semantic outcomes. | Test (TC-3196) |
| FR-202-AC-41 | Cyclic eventually at `<= θ`, under a workload: `s` does not satisfy E and moves to `s` and to `e` with `1/2` each; `e` satisfies E and returns to `s`. `probability <= 1/2 [eventually holds(E)]` has value 1. EN-5's acyclicity admission finds the cycle and an instrumented path-set search observes no call. EN-5 emits no scheduler and a `lower` certificate on the accepting union `{e}` with `x(s) = 1`, `x(e) = 1`, ranks `s` 1 and `e` 0; replay derives `{e}` itself, checks `1 > 1/2` and the item settles `refuted`. The certificate with `x(s) = 1/2` satisfies its inequalities but sits at equality, rejects `ThresholdMissed` at the initial key and settles `inconclusive` without a token. | Test (TC-3171) |
| FR-202-AC-42 | Initial-decided cyclic subjects reach EN-5 refutation. Until: the initial state `b` satisfies B and not A and moves to `s`, which satisfies A and not B and returns to `b`; `probability <= 1/2 [holds(A) until holds(B)]` has value 1. Always: the initial state `f` does not satisfy P and moves to `p`, which satisfies P and returns to `f`; `probability >= 1/2 [always holds(P)]` has value 0. Under a workload each path-set entry call reports the cycle without a token (AC-21's path-set clause). EN-5 starts no path-set search and emits a `lower` certificate on the absorbed initial state: accepting union `{b}` with `x(b) = 1`, rank 0, and rejecting union `{f}` with `x(f) = 1`, rank 0. Replay checks `1 > 1/2` in each case and both items settle `refuted`, not `unsupported`. | Test (TC-3172) |
| FR-202-AC-45 | Every-scheduler long-run refutation over FR-201-AC-70's `Avail2`: for `long-run fraction holds(up) >= rational(9993, 10000)` the minimum is 1000/1001. EN-5 emits FR-199's deterministic memoryless witness scheduler (`repair_slow` at `down`) and a DTMC `long-run` subsystem certificate for its induced chain (component value and gain 1000/1001, bias `down` 0, `up` 2000/1001), with product keys in canonical ascending order. This is the canonical gauge: adding 2000/1001 to each bias in the equivalent rows `up` 0, `down` -2000/1001 preserves every bias difference and certificate equation, while the first canonical product-key row has bias zero. Replay rebuilds that chain, checks the canonical certificate, applies the strict comparison and settles `refuted`. With scheduler `repair_fast`, the `repair_slow` certificate rejects `InequalityFails` at `down` and yields no token; `repair_fast` with its own valid certificate (1800/1801) misses the strict comparison and yields no token. For `<= rational(999, 1000)`, scheduler `repair_fast` with that 1800/1801 certificate settles `refuted`. The `>= rational(9993, 10000)` claim written `using` the event-position false-extension profile is refuted by the same scheduler and a certificate with the same component conditions bound to that claim (FR-201 "Long-run claim profile admission"); the infinite-trace claim's certificate bytes refuse `IdentityMismatch` there. A missing or randomized scheduler, equality at `>= rational(1000, 1001)`, or an accepted FR-201 MDP long-run proof document yields no token. | Test (TC-3191) |
| FR-202-AC-46 | A repeatable operation (a `Service::call` that returns to its own state) gives the raw graph a reachable cycle. For `probability >= 1/2 [always holds(P)]` whose initial state does not satisfy `P`, and for `probability >= 1/2 [eventually holds(E)]` whose event cylinder from the initial state is empty (value 0), the subsystem refutation is the `lower` certificate on the absorbed initial state (accepting or rejecting union of AC-42), and the item settles `refuted` (exit code 10 on the example card). The path-set entry reports the cycle without a token, no path-set search runs, and the item is not refused, not `unsupported`/`not-yet-implemented` and not `Graph(Cycle)`. A ranked `lower` certificate over the same cyclic chain is accepted as AC-41 and AC-42 state. Only the fair-minimum profile (FR-1041) requires an acyclic graph: its ranking part over a cyclic graph is rejected `inconclusive`, `certificate-rejected` with rule `malformed` at `{"member": "ranking"}`, and the initial verdict is unchanged by that rejection. The path-set no-token behaviour of AC-21 and the acyclic admissions are unchanged. | Test (TC-3172) |
| FR-202-AC-47 | A witness or undefined counterexample whose `binding` is not the claim's checked binding, or that names an `instance` for a claim with no `on each`, is refused and yields no token. This holds for every witness shape, the timed deadline witness included, and for replay over the source subject and over the package subject, of each claim the route reads. | Test (TC-637) |
| FR-202-AC-48 | For a checked-subject `probability <= 1/2 [eventually holds(m.delivered)]` claim with two admitted initial states, the producer's evidence for one initial state whose replayed path-set mass exceeds `1/2` is reproduced from that initial state and settles `refuted`; the other initial state's paths are not combined into its witness. Evidence whose initial state and complete product key do not match any admitted initial state yields no token. Multiple claim bindings remain unsupported. This follows FR-203's maximum-across-initial-states aggregation for `<=`. | Test (TC-637) |
| FR-202-AC-49 | Two admitted initial states with expected costs 40 and 10, in both orders, under a workload and over every scheduler: `expected total >= 15` is refuted by a witness naming the state of cost 10 and `<= 15` by one naming the state of cost 40, and each replays `refuted` from that state alone. The `<= 15` witness with its initial state and complete product key changed to the state of cost 10 yields no token and settles `inconclusive`. Long-run fractions 1/2 and 3/4 split by `>= 3/5` and `<= 3/5` behave the same way. | Test (TC-637) |
| FR-202-AC-50 | A bounded-profile witness with one truthful path replays with its actual mass when no step carries a resolution marker. Marking its existing post key as `resolved` refuses that unsupported evidence with no reproduced token. Two actual distinct draws ending at the same post keep their disjoint cylinder masses, including total mass 1. The measure profile's independently checked pending PostState route remains admitted. | Test |
| FR-202-AC-51 | Over several admitted initial states, a cyclic unwindowed eventually, until or always subsystem witness replays from its named violating initial, in either initial order. The checker derives its base targets and explicit predicate failures from the positive support of every action reachable from that initial in its independently rebuilt stopped graph, before comparing the offered objective. A positive edge under an unchosen action participates; a zero-probability edge does not. Changing only those objective members to another initial's or the all-initial graph's members refuses `ObjectiveMismatch` before witness-error adaptation and yields no token. A reachable state that is not an admitted initial refuses initial membership and yields no token. When both admitted initials reach the same stopped graph and the certificate and scheduler cover it, changing the witness's native initial and key to the admitted initial that meets the bound rejects `ThresholdMissed` at that key after the certificate conditions pass. Original caller work, storage and cancellation govern the root-membership pass, including exact and one-short bounds and duplicate discovery; no all-initial proof coverage is restricted. | Test (TC-3184) |

## Dependencies

- ADR-028 WS-1 to WS-6, XV-3, XV-5, FS-9; ADR-018 CX-2, CX-3.
- [FR-098](FR-098-execute-a-replay-request.md),
  [FR-128](FR-128-replay-a-model-counterexample.md),
  [FR-200](FR-200-decide-every-scheduler-claims-over-fair-schedulers.md),
  [FR-201](FR-201-check-a-probability-certificate.md).

## References

- FSpec half, which owns the witness wire and its replay rules: FSpec
  FR-413 (Linear STD-137).
- Owning ticket: Linear QSL-371.

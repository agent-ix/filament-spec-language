---
id: FR-1012
title: "Search plans with exact costs, policy monitors and the canonical plan order"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: implements
  - target: ix://agent-ix/filament-specification/FR-800
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-802
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-803
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-804
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-808
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-809
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-755
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-125
    type: depends_on
---
# FR-1012: Search plans with exact costs, policy monitors and the canonical plan order

## Description

FSL's plan search in `fsl-analyze` SHALL implement FSpec FR-800 to FR-804, FR-808 and FR-809: search nodes keyed by the canonical state key, monitor states and accumulators; exact objectives classified as per-step sums or general; safety monitors that prune and non-safety policies evaluated on each completed plan's behaviour; the canonical plan order; delays over the region abstraction; and exact probabilistic outcome distributions.

## Behavior

- The search SHALL be a separate module from `fsl-replay`'s proof-composition planner and from the verification planner.
- The reported plan and semantic search bounds SHALL use FSpec FR-801's canonical exploration order: layers by step count, nodes within a layer by accumulated per-step sum then representative prefix in FSpec FR-804's step order, and successors in step order. A route does not reproduce another route's evaluator charges or dispatch count.
- The selected objective, exact costs, mathematical acceptance rules and canonical plan order are part of the semantic result. Evidence writing, native witness replay and independent certificate checking are separate explicit options and are off when omitted; omission does not weaken those mathematical rules.
- Over a timed grammar the search SHALL implement FSpec FR-808: tick steps of delay 0, dense-time steps of an exact delay then an invocation over FSpec FR-418's region abstraction, concrete delays at the least point or the open-bound midpoint, and an unattained infimum reported `feasible` with its exact `bound`; every `delay` and `elapsed` is written as FSpec FR-181's unit-bearing quantity in the model's time unit.
- Over a probabilistic grammar the search SHALL implement FSpec FR-809: open-loop actions with drawn arguments, adversarial choice, nodes holding the exact state distribution, and `probability` and the expected objective computed as exact rationals.
- The plan search SHALL keep, for each policy clause, one monitor for each admitted key of the clause's `over` type (FR-125 "Instancing").
- A plan keeps a policy only when every one of that policy's monitors accepts it (FSpec FR-803).
- A requested policy over a type SHALL monitor the distinct object keys that the initial snapshot lists for that type, in snapshot list order. A policy with no such admitted instance SHALL settle `inconclusive` with cause `no-instance` before exploration; it SHALL NOT be treated as vacuously satisfied or produce `optimal`, `feasible` or `infeasible`. A non-reference `over` binding that has no instances is not this condition.
- A requested policy for whose `over` type the member records of the overlapping populations give one universe key two types (FR-125 "Instancing") SHALL refuse `invalid_runtime_input`/`conflicting-identity` at `/request/synthesis/initial`, naming the key and both types, exit `20`. It SHALL be decided after the omitted-population refusal and before `no-instance` and before any state is explored; it SHALL NOT monitor either of the two records.
- For each policy clause the search SHALL evaluate its instances in snapshot list order and stop at the first decisive instance.
- Before policy-name and `over` binding refusals, an initial population marked `complete:false` SHALL refuse `incomplete_population` / `incomplete-scope` at `/request/synthesis/initial`. After every policy name and `over` binding resolves, an omitted population required by a policy SHALL refuse `incomplete_population` / `missing-required-artifact` at that pointer. Both refusal rows exit `22`.
- A state at which a model invariant is violated SHALL be inadmissible and never part of a plan. A state at which an invariant cannot be decided SHALL NOT be expanded; if the search excluded any state for that reason, it SHALL settle `incomplete` with cause `invariant-undetermined` naming the invariant, carrying the best plan found that does not pass through such a state, and SHALL NOT settle `optimal` or `infeasible` or write a certificate. A certificate check that re-derives such a state SHALL end with the same cause, not a certificate rejection, and a plan that passes through such a state is not admissible evidence at replay.

An admitted plan policy with `model-steps` SHALL read the plan's final-state
stutter forever, whether the final state is terminal or an operation remains
enabled there. The closed finite boundary for model behaviours (FSpec FR-361)
does not apply to a plan. Search, replay and certificate checking SHALL use
that boundary consistently.

Event-position false-extension policies on `model-steps` SHALL read compound
and nested Boolean formulas and their bounded positional windows. An Origin
policy SHALL bind its original captures at position zero. An Each policy SHALL
read its original guard and fix its capture values at each activating
position. Past operators SHALL retain the original history under those fixed
values. Before the authoritative origin, atomic predicates read false and
Boolean constants retain their value. The certificate checker SHALL derive
these window, activation and negation rules independently, using native
condition reads.

For an admitted timed policy, the search SHALL distinguish the policy's
interval regions and original instance/capture environments as well as the
model's clock regions. The same actual delay applies to every alternative
of a policy automaton; alternatives are a union, not simultaneous guard
requirements. The independent checker SHALL reconstruct every admitted
delay-region successor before accepting a completeness certificate.
Under tick time, every invocation records delay zero, each tick operation
advances its timestamp by the declared period, and stutter advances by one
period per position. Distinct co-stamped positions retain their invocation
order. Under dense time, the policy SHALL hold on every admitted time-divergent
continuation with positive idle delays. Search SHALL decide this symbolically
and exclude a candidate if
any admitted tail violates a policy. The checker SHALL independently derive
the formula, negation, activation and windows over the original native state
and times. A final state that forbids the required tail is inadmissible. A
form outside the independently checked fragment or an exhausted original
allowance SHALL retain its typed outcome.

For plans with no timed temporal policy, native model clocks still constrain
the invocations. Exact delay-independent objectives retain their existing
classification. An elapsed minimum requires an independently checked
extremum of the full admitted region and an exact attaining witness or
unattained bound. Other continuous delay objectives retain an explicit
unsupported result until such a consumer exists.

- A contract conjunction of a reachable state's expansion that has no value, an undefined precondition guard or postcondition included, SHALL stop the search `incomplete` with the cause `contract-undefined` naming the conjunction's clause, and never `optimal`, `feasible` or `infeasible` (ADR-018 UE-6): it is not a disabled invocation. No plan is reported, whether or not it passes through the state, and none is certified: an undefined conjunction on the way means no plan is a claim (UE-6). When a search both prunes a state for an undetermined invariant and meets such a conjunction, `contract-undefined` SHALL be the cause, since the conjunction's refutation (UE-6) outranks an undecided invariant. The certificate check SHALL reject a certificate whose entry's expansion has such a conjunction with the same cause, on the expansion and native routes alike.

## Shared runtime

The migrated public synthesis caller SHALL use the shared C3 stepping
interface for checked invocations and C2 for root and successor admission.
Replace its private node index and admission in the same change. The
planner retains its existing step-count layers and chooses work within each
layer by exact per-step sum and canonical representative prefix where
applicable. Canonical successor and final plan order remain the rules of
FSpec FR-801 and FR-804, including delay, operation order, typed arguments
and outcome ordinal. Physical insertion order and worker completion order
carry no plan preference.

Bind a logical position to its owner-scoped model row or exact distribution
and its complete plan-relevant remainder. Preserve depth, policy monitors
and their observation histories, admitted clock and delay regions, and
prefix identity when the goal, objective or policy can distinguish it.
Keep the exact accumulated value in the key when the existing equivalence
requires it. Where cost dominance applies, the planner compares exact
accumulated values explicitly and may replace the representative of an
already admitted position on strict improvement. Equal-cost hits keep the
canonical representative. A row hit alone establishes neither equivalent
plan positions nor cost dominance.

A full position hit at the novel-position cap retains each ordered incoming
step occurrence, including the checked invocation, delay and outcome
identity. Probe using the borrowed target view. On a miss, check the bounds
and reserve capacity for the position, retained target, predecessor and
frontier before constructing the retained representation. Publish them
together. A failed admission releases its reservations and leaves no visible
target, edge or work item. A representative replacement commits its new cost,
concrete predecessor, prefix and any affected goal value together. A denied
reservation or failed objective read leaves the previous representative and
retained evidence intact. Preserve the defined semantic result and original
source locus when an invocation, policy or objective refuses or is undefined.
Use the retained concrete path for the selected plan under the existing
settlement rules. Independent replay and certificate checking remain
opt-in under FR-755 and FR-1081.

Qualify the cutover with the public `run021` and `run021-refusal` inputs
from FR-350-AC-79. With `NotFour`, synthesis selects the optimal plan
`inc, inc, double, inc, inc` at exact integer cost 5 and concrete values
`1, 2, 3, 6, 7, 8`. The checked run reproduces its potential certificate
and selected path. The missing-policy input retains the typed
`missing-name` refusal at the first policy entry. Record preparation time,
invocation wall time, peak RSS and the actual stepping and admission route
for the successful request. Inspect the live route for deletion of its
displaced admission and index.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1012-AC-1 | The spine plan under the policy `eventually holds(c.versionNumber = 3)` is evaluated, not refused, and every reported plan visits version 3. | Test (TC-2862) |
| FR-1012-AC-2 | Two runs of one plan request give byte-identical outcome documents. | Test (TC-2862) |
| FR-1012-AC-3 | A decimal per-step cost objective is written exactly in FSpec FR-181's typed `decimal` form (`{"type": "decimal", "coefficient": "30", "scale": "2"}` for `0.30`) and certified with a `potential` certificate. | Test (TC-2862) |
| FR-1012-AC-4 | Over FSpec's published `timed-tick` fixture the plan's `elapsed` is `{"type": "rational", "numerator": "30", "denominator": "1", "unit": "min"}` with every `delay` of numerator 0 (FSpec FR-808-AC-1); over `timed-go` with guard `x >= 2` the result is `optimal` with one step of delay `{"type": "rational", "numerator": "2", "denominator": "1", "unit": "s"}` and an accepted `closure` certificate (FR-808-AC-2), and with guard `x > 2` `feasible` with `bound` `{side: lower, value: 2/1, attained: false}` and delay `{"type": "rational", "numerator": "5", "denominator": "2", "unit": "s"}`, byte-identical across two runs (FR-808-AC-3, AC-5). | Test (TC-2862) |
| FR-1012-AC-5 | Over FSpec's published `probabilistic-try` fixture the goal `Reach.final.done` gives `optimal` `retry` (FSpec FR-809-AC-1), and `maximize Reach.probability` over lengths 1 to 2 using only `try` gives `optimal` `try, try` with `objective.value` the Rational `3/4` (FR-809-AC-2). | Test (TC-2862) |
| FR-1012-AC-6 | Over FSpec's published `counter` fixture, `limits` `{"max_states": 2}` gives `incomplete` naming `plan_search.max_states` with `explored.states` 2 and plan `null`, and `{"max_states": 1}` gives `explored.states` 1, each byte-identical across two runs. | Test (TC-2862) |
| FR-1012-AC-7 | Over a model whose invariant is undetermined at every state from some value up, a goal reachable only through such a state gives `incomplete` with cause `invariant-undetermined` naming the invariant, plan `null` and no certificate, never `infeasible`; a goal reached before the first such state gives `incomplete` carrying that plan, never `optimal`; and a plan substituted through such a state is not reported. | Test (TC-2862) |
| FR-1012-AC-8 | Over a `Counter` with the policy `always holds(c.value != 4)`, a goal `true` and the domain `Int[0, 0]`: with the universe `[a, b]`, `a` at 0 and `b` at 0, the result is `optimal` with the empty plan; with `b` at 4 it is `infeasible`, although `a`'s monitor accepts; with the universe `[a, z]`, `a` at 0 and no object under `z`, it is `optimal` with the empty plan. | Test (TC-2862) |
| FR-1012-AC-9 | A contract conjunction with no value at a reachable state, an undefined precondition guard included, is never read as a disabled step (ADR-018 UE-6). Over `counter` with the added precondition `q(2 - self.value) >= 0` of `inc`, `function q using v(x: Integer): Integer pure { 6 mod x }` checked under `CheckMode::Kernel`, whose guard has no value at the reachable value 2, a goal reachable through that value and a goal reachable only past it each give `incomplete` with cause `contract-undefined` naming the clause, never `optimal`, `feasible` or `infeasible`, with no certificate reported as accepted; and a certificate whose entry's expansion has such a conjunction is rejected with that cause. | Test (TC-2862) |
| FR-1012-AC-10 | For a policy over two snapshot instances listed `b` then `a`, when both satisfy the clause the empty plan is `optimal` with `explored.states` 1, and when only the second rejects the result is `infeasible` with states 1. A `limits` of `{"max_steps": 1}` is refused as an unknown member (FR-1011-AC-2). | Test (TC-2862) |
| FR-1012-AC-11 | An empty admitted population for a requested policy yields the no-instance outcome before exploration, while an empty policy list does not trigger that outcome. | Test (TC-2862) |
| FR-1012-AC-12 | A population marked `complete:false` refuses `incomplete_population` / `incomplete-scope` at `/request/synthesis/initial` before an unknown policy name is reported, exit `22`. | Test (TC-2860) |
| FR-1012-AC-13 | An omitted population required by a policy refuses `incomplete_population` / `missing-required-artifact` at `/request/synthesis/initial` after all policy names and `over` bindings resolve, exit `22`. | Test (TC-2860) |
| FR-1012-AC-14 | With two populations overlapping a requested policy's `over` type whose initial records hold the key `c` under two different types, plan synthesis refuses `invalid_runtime_input`/`conflicting-identity` naming `c` and both types, and reports no plan: the command at `/request/synthesis/initial`, exit `20`, and the library from `SourcePlan::new` and `ModelSystem::instances_with_meter`. Where only one of the two records stands in a population that overlaps `over`, both library calls admit the subject. | Test (TC-2860, TC-520) |
| FR-1012-AC-15 | For both infinite-trace and event-position false-extension policies on `model-steps`, a one-step plan with `P` true in its initial and final states keeps `always[0,4] holds(P)`, and with `Q` false in both states does not keep `eventually[0,4] holds(Q)`. Both results hold at a model terminal state and a nonterminal plan cut. Source and strictly read package routes agree. When evidence checking is requested, the independent checker accepts the certificate. | Test |
| FR-1012-AC-16 | Over a dense-time model with `done` false initially and a `go` operation enabled after any nonnegative delay that sets `done` true, an exact-one-step plan with goal `done` under `always[0 s,1 s] holds(not done) and eventually[2 s,2 s] holds(done)` finds delay `2 s`, not `infeasible` from considering delay zero alone. An impossible deadline is `infeasible` only when the exact search establishes no plan; a final state whose time invariant forbids time divergence is not admitted as a timed-policy completion. When evidence is requested, the produced certificate is independently checked. | Test |
| FR-1012-AC-17 | With `done` false initially, true at the final position at time `1 s`, and `on each when done { once[2 s,3 s] holds(done) }`, the first activation violates even though settled tail activations hold; no reported plan skips that activation. The same control with a finite native capture reads the value fixed at each actual activation, and two instances with different captured values preserve their separate environments and pre-activation past history. | Test |
| FR-1012-AC-18 | Two nondeterministic automaton alternatives with disjoint delay guards retain both nonempty delay cells in the joint successor set; their guards are not intersected into an empty plan space. When evidence checking is requested, removing one required region successor through the existing certificate seam rejects `closure`. A substituted plan whose actual delay breaks a policy is rejected by the requested native replay. Source and strictly read package requests give the same semantic statuses and exact delays. | Test |
| FR-1012-AC-19 | The default timed objective minimizes length; an explicit elapsed minimum whose closed reachable region attains `2 s` is `optimal` with a delay-`2 s` witness. With the corresponding strict lower bound, it is `feasible` with the exact unattained infimum and a representative, never `optimal` at that representative. A nonlinear continuous-delay objective or unsupported repeated punctual/capture class is explicitly unsupported before a completeness claim; no translator or evaluation denial becomes policy false or `infeasible`. When selected, evidence is checked independently. | Test |
| FR-1012-AC-20 | With no objective and two one-step timed plans, a later-declared operation at delay `1 s` precedes an earlier-declared operation at delay `2 s`, as FR-804's delay-first step order requires. A disjunction whose earlier operation satisfies only its delay-2 branch and whose later operation satisfies only its delay-1 branch keeps both alternatives in region coverage; source and strictly read package routes select the delay-1 plan. When requested, native replay and independent certificate checking accept it. | Test |
| FR-1012-AC-21 | Source and strictly read package requests explicitly refuse a selected policy whose profile or form has no semantic plan consumer. An evidence-check request for a profile or form with no independent plan consumer is also refused; omission of evidence checking does not require that checker. | Test |
| FR-1012-AC-22 | A counted event-position policy with Origin or Each activation, Boolean connectives and nested bounded past and future windows reads the original captures and final-state stutter. A bounded past read before position zero evaluates the compound operand using false atomic predicates. The source and strict-package routes agree and the independent checker rejects an altered policy answer. | Test |
| FR-1012-AC-23 | In an empty timed tick plan with period 2 and `P` true, an Origin `eventually[2,2] P` and an unguarded Each `eventually(0,2] P` both hold, while Origin `eventually[1,1] P` fails. In a positive-length plan a co-stamped work activation can fail a captured past requirement that every subsequent tick and stutter activation satisfies. Source and strict-package results agree and the independent checker rejects the altered answers. | Test |
| FR-1012-AC-24 | In an empty quiescent dense plan with `P` true, `always[1/2,1/2] not P` and `eventually[2,2] P` fail because some divergent continuations violate each. `always[0,1] P` and `eventually(3,*) P` hold on every divergent continuation, despite a Zeno run below time 3 that would violate the latter. The independent checker rejects each altered certificate answer. | Test |
| FR-1012-AC-25 | For converging plan prefixes with different costs, changing which branch carries the higher cost changes the selected prefix accordingly. The returned plan has the exact minimum objective and an accepted policy result. | Test |
| FR-1012-AC-26 | At the novel-position cap, a full plan-position hit retains every ordered incoming step occurrence and the representative selected by the existing dominance rule, while a denied novel target retains no plan representation, predecessor or queue entry. | Test (pending shared-admission cutover) |
| FR-1012-AC-27 | At a two-position cap, equal one-step counter successors retain both original edges. Lower cost selects the later invocation as representative, and equal costs retain the canonical earlier invocation. A denied replacement leaves the original plan and cost. | Test |
| FR-1012-AC-28 | Over the converging policy diamond, a whole-plan objective that reads the first operation selects either prefix when that operation is rewarded, despite equal final rows. The exact objective, concrete history and independently accepted closure certificate agree. | Test |
| FR-1012-AC-29 | Public `run021` and `run021-refusal` reproduce the recorded synthesis plan and missing-policy refusal. The successful run records shared route use, preparation time, invocation wall time and peak RSS. Inspection confirms retirement of the caller's private index and admission. | Demonstration and inspection |

## Dependencies

- FSpec FR-800, FR-802, FR-803, FR-804, FR-808 and FR-809 (plan search).
- FR-755 (native plan replay) and FR-125 "Instancing" (admitted keys).

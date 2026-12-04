---
id: ADR-038
title: "Timed analysis: one concrete run layer and one route admission table"
type: ADR
relationships:
  - target: ix://agent-ix/filament-spec-language/ADR-026
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-028
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-029
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-416
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-421
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-751
    type: depends_on
---

# ADR-038: Timed analysis: one concrete run layer and one route admission table

Status: Proposed (QSL-3490, step 1 of QSL-3489). This record decides
structure and route admission. FSpec FR-416 owns the meaning of a timed run
and FSpec FR-421 the admission rule for exact probabilistic claims; this record
states the layering and the justification of each route. Code that disagrees
with it is changed by the later steps of QSL-3489.

## Context

The same rules for a timed run were stated, and implemented, in several places
that disagreed: exact checking said a strict constraint or a delay
distribution under every scheduler is `unsupported` in one record and decided
over regions in another; vacuity was stated for every claim over a time-locked
state while probabilistic items count such runs; a requirement said only
probabilistic items use digital clocks while its own behaviour routed a
temporal item there; and EN-5 was required to reuse `model_check`'s product
while its checker is required to share nothing with it. Digital clocks were
admitted for forms that no cited theorem covers.

## Decision

### Layers

| ID | Rule |
| --- | --- |
| RL-1 | **One concrete run layer.** The qualified core (`fsl-eval`) holds the one implementation of the concrete timed run of FSpec FR-416: exact clock values, delay admissibility and strictness, the discrete step, positions and time stamps, the idle tail, the local time-lock test, and the run, position and outcome types. Every producer, sampler, replay and certificate checker uses it. No other crate defines a second position, run or timed outcome type. |
| RL-2 | **Abstractions are written twice.** Zones, integer clocks and regions, their successors, races, claim monitors, progress tests and component decompositions are written separately in the producer and in the checker (FSL FR-921, FSpec FR-751). What RL-1 shares is the concrete run only: a monitor or progression function, such as `advance_nested_timed_deadline`, is not part of it, and neither is a product `TransitionSystem` or an end-component decomposition. |
| RL-3 | **A region MDP is symbolic.** The region route's state is a symbolic region key (each clock's integer part, whether its fraction is zero, and the order of the fractions) and its delay move is the region's time successor. The proved reset-position ratio projection below instead retains total legal operation delays at region endpoints with explicit finite controls. A race of given and free delays is a symbolic multi-successor jump: the free identities' delays are chosen after the given draw, each a region class reached through region time successors (a class delta `{steps, rank}`, FSL FR-204 "Class rows"), a function of the region key and the given vector. A walk over a finer grid is neither construction and settles no exact probabilistic timed claim. While the required region process is not built, the item settles typed `Incomplete`, never a digital-clock value or `unsupported`. |
| RL-4 | **A dense-time falsification oracle, in tests only.** Tests hold an oracle that enumerates rational delay schedules over the RL-1 run layer and compares the probability or verdict each gives with the value a route claims. It can only refute a value. No product path calls it and it emits no certificate. |
| RL-5 | **One type per product state key.** A key of a timed product, the region key included, is one type with one validator and one encoder, used by the certificate writer and the checker. The region time successor, the reading of a guard on a region and the computation of a region's fraction classes are written separately on each side (RL-2). |
| RL-6 | **Witness replay does not sample.** Replay of a sampled witness re-derives the run from the record on the RL-1 layer, checks every recorded draw against its window, its distribution and its recomputation from the seed (FSpec FR-420, FSL FR-254), and evaluates the claim with the shared evaluator. It does not call the sampler. |

RL-2 does not decide one sharing that exists today: the zone producer and the
zone checker both translate a clause with `fsl-eval`'s position automaton and
window claim, a reading of the formula and not of the clocks. The requirement
that declares each certificate checker's trusted base decides it.

**RL-6 wire form.** The record RL-6 replays from is FSpec FR-410 "Sampled
witness": each step's draws in consumption order (every racing identity's
delay draw, the losers included, with its choice index), its rewards, and the
run's end: a crossing step, a time-lock with its state and time stamp, a dense
idle tail, or `complete`. FSL FR-193 and FR-254
"Replay of draws" state how replay checks it.

**Zeno trap.** A Zeno trap with no exit is a time-lock (FSpec FR-416
"Time-locks"; FSpec FR-421 and FR-753 treat an end component with no exit so).
On regions a trap can hold delay moves and still not diverge, so each side
applies the progress condition of FSpec FR-753 and not a zero-delay test
alone.

### What the two sides share as data

The producer and each checker read one declaration of two things, in the
qualified core (RL-7):

| ID | Rule |
| --- | --- |
| RL-7 | **Declared data.** The route admission table (its rows and the names of the conditions each row tests) and the mapping of FSpec FR-416 "How claims read a time-lock" from a claim monitor's kind and reading to a value are declared once and read by EN-5 and its checker. Neither computes a fact about a subject. Every condition a row tests (closedness, delay class, whether a time-lock is reachable, claim form, position read) is established by each side's own code, and end components, their exits and progress, and lock detection are written separately on each side (RL-2). |

This is a decided amendment to what a checker may share (FSL FR-921, FSpec
FR-751). A wrong row or a wrong mapping is a defect both sides carry; the
theorem or argument each row cites, review and the RL-4 oracle are what catch
it. So each side also checks each row and each mapping entry against
expectations written by hand in its tests (FR-921-AC-5). The certificate
checker's trusted base records the table and the mapping as a named exception
to its rule of no other shared semantics; that record is in the requirement
that declares the trusted base.

### Route admission

A route decides a claim only where a row admits it. A subject is **closed**
when every clock constraint, time invariant and claim interval is non-strict;
every constraint is diagonal-free (ADR-026 CK-4). The delay classes `given`
and `free` and the time-lock condition are those of FSpec FR-421 "Closed and
strict conditions". A subject with some delays given and others not is in
neither class.

"Checked" means the author of this record read the cited statement. A row
marked "argument below" rests on an argument written here that no published
theorem states.

| Route | Claim form | Subject class | Justification |
| --- | --- | --- | --- |
| EN-6 zones | Every non-probabilistic timed item: TT-1 to TT-4, deadlock freedom, time-lock freedom, state-graph items | Any timed subject | Region equivalence is a time-abstract bisimulation (Alur and Dill, 1994), with zone extrapolation for diagonal-free automata (Behrmann, Bouyer, Larsen and Pelanek, 2006). Statements not checked; existing route, unchanged |
| EN-1 `digital-clocks` | TT-1 over the discrete state; location reachability (`possible`) | Closed | KNPS 2006 Lemma 17 (checked: `t - t' ~ c` for `~` in `<=`, `=`, `>=` survives rounding with any threshold) and Lemma 20 with the proof of Proposition 23 (a path diverges exactly when its rounding does) |
| EN-1 `digital-clocks` | Deadlock freedom | Closed | Lemma 17, Lemma 20 with Proposition 23's proof, argument D below |
| EN-1 `digital-clocks` | The digitisable claims of FR-243 (a) to (f) | Closed | Lemma 17, Lemma 20 with Proposition 23's proof, argument A below |
| EN-5 digital | Every claim form FSpec FR-421's table admits | Closed, class `given`, no fairness set | Argument G below |
| EN-5 digital | Reachability and until over state predicates; `expected accumulate ... until` | Closed, class `free`, no time-lock, no fairness set | KNPS 2006 Theorem 24 (locations, minimum and maximum) and Theorem 27 (expected cost), both checked, over adversaries that diverge with probability 1 (Definition 8) |
| EN-5 digital | `expected elapsed until holds(B)` | Closed, class `free`, no time-lock, no fairness set | KNPS 2006 Theorem 27 (checked) |
| EN-5 digital | Step-bounded and long-run measures that read only the sequence of discrete steps | Closed, class `free`, no time-lock, no fairness set | Argument S below (argument below) |
| EN-5 digital | Deadline events; `steps` and `accumulate` within a time horizon; a `weighted by R` fraction over `[0, h]`, `R` reading no clock; each `on origin`; `M <= c` of an elapsed measure that starts at position 0 on every run | Closed, class `free`, no time-lock, no fairness set | KNPS 2006 Proposition 23 (checked) with argument B below (argument below) |
| EN-5 digital | The maximum of the probability of a reachability or until event over state predicates, or of a deadline event read `on origin`, which is the minimum of the matching `always` | Closed, class `free`, a time-lock reachable, no fairness set | Argument E below (argument below) |
| EN-5 region | Every exact probabilistic claim that states a fairness set | Any subject, `given` and `free` included | No digital row admits it (the `FairLoop` vector). Region process with enabledness at every instant (FSpec FR-416 "Strong fairness over time"). The bounded U0 argument below covers only independently authenticated, uniformly proper free-delay reset elapsed claims on a selected attained side; the other fairness cases retain their required general route and its explicit unavailable outcome until built |
| EN-5 region | Every exact probabilistic claim over a diagonal-free subject with some delays given and others not | Neither class | Region process with class rows: the free delays are region classes chosen after the given draw (RL-3). Argument M below; the RL-4 vectors `Overtake`, the narrower mixed shape, two free identities in one open cell, an empty conditioned window and a reachable time-lock, several clocks with distinct fractions and strict guards are its falsifiers. FR-204-AC-6 to AC-12, FR-196-AC-14, FR-202-AC-8, FR-202-AC-11, FR-920-AC-4, FSpec FR-421-AC-6 and FSpec FR-413-AC-8 are decided on this route with their stated values; a claim form the route does not build settles `Incomplete` |
| EN-5 region | Every other exact probabilistic timed claim with `discrete` or free delays | Any such subject | Region graph of a probabilistic timed automaton (Kwiatkowska, Norman, Segala and Sproston, 2002). Statement not checked. A claim monitor adds clocks to the region key |
| EN-4 sampler | Statistical items | Every racing delay given | A measurement, not a proof (ADR-026 SS-2, SS-3) |
| Replay | A counterexample or witness of any route | Any | Executes the concrete run (RL-1); no abstraction |
| Certificate checkers | Zone and timed-product certificates | As the route certified | Rebuild their own abstraction (RL-2) |

KNPS 2006 is M. Kwiatkowska, G. Norman, D. Parker and J. Sproston,
"Performance analysis of probabilistic timed automata using digital clocks",
Formal Methods in System Design 29.

**Not on digital clocks.** Everything outside the table: a strict constraint
or interval; any other bounded-window formula; a claim that states a fairness
set; any claim over a subject with
some delays given and others not; in class `free`, a form read from a position
after position 0, a `weighted by delay` fraction or long-run fraction, and,
where a time-lock is reachable, every quantity but the one argument E covers
(the minimum of such an event, the maximum of an `always`, every expectation
and every other measure); an unweighted fraction over a time window in every
class; and, on EN-1, `always possible`, `unique path` and every claim FR-243
declines.

**Workload-resolved infinite mean time.** The `+infinity` result for a timed
workload `MeanTime` lower bound is admitted only when it is delay-independent
and a timed-product certificate lets FR-921 independently re-derive it. The
checker derives the workload product and target nonreachability itself; it
does not trust a producer refusal or a shared derivation routine. This covers
`ClosesBeforeFiring` and `ManyFreeEnabled` when the target is unreachable under
every scheduler-chosen free delay. This is not a digital route-admission
theorem: FSpec FR-421 puts every mixed claim on regions, including an
infinite expected elapsed value. A mixed infinity requires the independent
region construction; while unavailable it stops typed `Incomplete`, never
a verdict borrowed from a digital workload exemption. Legitimately admitted
Free/Given digital infinity cases retain their existing route. Mixed races
whose finite expected elapsed value depends on the chosen delay require an
independently established region
abstraction; this construction does not provide it, so they stop typed
`Incomplete`. FSpec FR-421 admits no blanket `unsupported` exception for a
finite mixed-discrete subject.
FR-203-AC-17 remains a digital-state refusal; it does not establish a mixed
route or excuse a required region verdict. For every-scheduler claims, each
scheduler chooses free delays and EN-5 computes the minimum and maximum.

**One case this table does not decide.** A workload race in which a
scheduler-chosen delay competes with another delay turns on the strict
comparison "this delay less than that one", so it is not a closed automaton
edge and no row above is shown to cover it. Against a given delay the subject
is outside both classes and is read over regions (the `Overtake` vector).

**Region measures with no route.** A `weighted by delay` measure turns on
exact delays that a region key does not hold. Outside class `given` no route
above decides it, and it settles a typed `Incomplete`. For a `weighted by
delay` event over a time window the `Skew` vector shows integer times wrong.
For the mean of a `weighted by delay` fraction and the unrestricted long-run
fraction there is no theorem here: KNPS 2006 Theorem 34 covers expected cost to a target with
location-dependent rates, and was not shown to cover a ratio over a window or a
long-run ratio. The staged reset-position construction below proves a bounded
class only; all other admitted long-run models retain the required general
region route and its explicit unavailable outcome while it is not built.

### Reset-position ratio proof

[FR-204](../functional/FR-204-check-probabilistic-timed-automata-through-digital-clocks.md)
owns the complete class R premise scan; [FR-196](../functional/FR-196-build-the-probabilistic-product.md)
owns its three-stage product. They require a finite complete nonclock root,
all live ages zero initially and after every actual operation, nonclock P,
bounded positive total operation intervals with constant full draw/post law,
and independently classified terminal payoffs. Every operation, including a
query/no-op and one enabled only after waiting, is scanned. This is a staged
increment; no admitted source model or history is removed from the full task.

**Projection.** A free wait reveals no new position or model draw. A source
history scheduler's private wait decisions induce a conditional distribution
over its next identity and total delay, then its current draw and feasible
post choice. Marginalizing the private wait history preserves correlations
through that conditional choice; it does not move a choice before the draw.
Whole-flow admissibility gives the converse execution with the same delay,
draw and post, and complete resets erase the age before the next root.
Thus every finite observable macro cylinder has the same probability in the
source and projection. Actual-prefix numerator and denominator are identical,
including held-position truth. Infinite bounded-time subdivision is not an
additional admitted source behavior. Operation-free terminal choices are
retained; constant idle tails and locks use their existing payoffs.

**Universal bound.** In one interval the full post law is constant, so after
the current draw the optimal continuation bias is h_D=opt_posts h_R, and
h_B=sum_draw p*h_D. At R the centered expression is
`(b-rho)*d+h_B-h_R`, affine in total d. Both closure endpoints therefore bound
every legal delay and every causal post choice. Finite bias rows are uniformly
bounded. With delta=tau/3 and q_R=0, q_B=-2*delta, q_D=-delta, every internal
expanded edge has `d+E[q_next]-q>=delta`; there are exactly three stages per
actual operation, with time charged at R-to-B only.

For a bounded adapted h or q the centered successor increments form a
bounded-increment martingale M_n with M_n/n tending to zero almost surely
(the exponential tail bound is summable). Summing the q drift gives
`T_n>=n*delta-(q_n-q_0)+M_n^q`. Summing the maximum bias inequalities gives
`N_n-rho*T_n<=h_0-h_n+M_n^h`. Hence maximum bounds pathwise limsup by rho;
minimum reverses the inequality and bounds pathwise liminf below by rho.
These bounded pathwise quantities can then be averaged, without exchanging
an expectation and an unproved ordinary limit. Raw arbitrary delay
subdivision has no such stage-count bound and cannot use this proof.

**Sharpness.** A selected stationary closure policy has a finite discrete
chain whose positive elapsed weights give a limiting ratio in every bottom
class. For an open endpoint, choose before the draw the same-interval
interior delay `(1-epsilon_n)*endpoint+epsilon_n*anchor`, with
epsilon_n=1/(n+2) and n advanced only by actual operation completion. Use the
same current draws and post choices on both executions. Their feasible laws
are identical and full resets erase age error, so the coupling is causal and
their discrete histories agree. With maximum interval width W, cumulative
numerator and denominator differences are each at most
`W*sum_(i<n) epsilon_i`; total duration is at least n*tau. Ratio difference
is at most `2W*sum_(i<n) epsilon_i/(n*tau)`, tending to zero. Thus the history
recipe realizes the same bottom-class ratios/probabilities and expected value.
The proper transient continuation reaches a component commit or terminal
payoff almost surely; its finite prefix/counter shift changes no long-run
reading. [FR-920](../functional/FR-920-emit-a-timed-product-probability-certificate.md)
owns the closed recipe bytes and
[FR-921](../functional/FR-921-check-a-timed-product-certificate-without-the-engine.md)
owns their independent premise, arithmetic, feasibility and routing checks.

This proof establishes no general surviving-clock/carry, clock-predicate,
slow-progress, zero-time or fair stochastic ratio abstraction. A corner graph
or expected-target-time theorem is not a substitute for the missing causal
ratio proof. Producer and checker keep independent premise/product/component
and progress code under RL-2; shared data remain RL-1/RL-5/RL-7's declared
concrete run and wire/key types. All stages use existing request limits and
cancellation; no per-construction budget or new source restriction is added.

### Uniformly proper reset elapsed fairness argument

[FR-198](../functional/FR-198-decide-unbounded-reachability-and-expected-rewards.md)
defines U0: an origin expected-elapsed claim under every scheduler with a
nonempty strong fairness set, one actual zero-clock original initial state,
finite complete nonclock roots, fixed live rate-1 clocks, free delays and
full effective zero resets after every actual pretarget operation. The goal
is discrete. Every identity/no-op and positive draw is retained, each draw
has one concrete post, and complete legal delay pieces have constant full
laws within finite bounds `0<L<=d<=U`. No reachable legal pretarget waiting
state permits an ended lock or quiescent idle escape. The independent target
suffix check establishes quiescence and disabledness of every named fair
group over **all** future delays, not only at the goal's zero valuation.
These are source premises, not restrictions inferred from an optimizer's
chosen policy or a supplied component.

**Uniform absorption.** Starting from goals, give a root a rank only when
every macro action has a positive-probability successor of earlier rank.
If the scan covers n pretarget roots, let p be the least positive branch
probability. Every causal policy has conditional probability at least
`eta=p^n` of n successive rank descents, hence of reaching the goal within
`K=n` operations. Thus `Pr(N>m*K)<=(1-eta)^m`, `E[N]<=K/eta` and expected
elapsed is at most `U*K/eta`. An initially true goal is the separate zero
case. If the scan leaves roots outside, each such root has an action whose
whole support stays outside, so a selected proper policy cannot establish
U0. The test quantifies over all actions and all histories, randomized
choices included; it is not an ordinary selected-policy MEC argument.

**Physical fairness.** The source waiting/no-lock premises and finite upper
delay bound exclude an admitted pretarget continuation that diverges without
completing operations. The uniform bound makes the number of pregoal
operations finite almost surely; the positive lower bound also prevents a
closure scheduler from manufacturing zero-time operation cycles. Attach
positive idle delays at the quiescent goal. These create actual public
positions with unbounded timestamps while every named constraint remains
disabled. A finite physical-time prefix cannot violate enabling at
arbitrarily late instants, including instants inside its delays. Therefore
each causal pretarget policy extends to a scheduler fair and progressive
almost surely, with the same elapsed-until value. A probability-zero
infinite failure history need not be pathwise divergent or fair. Conversely
every admitted fair scheduler's prefix is a causal pretarget policy. The
fair and unrestricted proper macro infima/suprema coincide. This argument
does not transport recurring enabledness for FairLoop/Blink or prove a
general fair-region construction.

**Corner correspondence and values.** At every reset root all unsaturated
clocks agree. An applying finite upper-bound clock remains unsaturated while
waiting legally and tracks the total delay. Each side separately derives
the next symbolic region and compatible closure corners; the tracking
coordinate fixes each nonnegative corner difference and those differences
telescope to the total operation delay. Internal cells progress strictly
forward even when the corner reward is zero. All-saturated pretarget
self-successors are blocked by the active bound. Actual operation edges
retain the draw law, carry zero elapsed, and reset the full model/corner to
zero after carries. No internal crossing is a claim observation. Thus each
finite control fragment collapses to the same root/identity/draw law and
closure-endpoint elapsed reward. Saturated representatives do not become
prices, and a singleton's different law does not replace a one-sided law.
[FR-922](../functional/FR-922-certify-strict-clock-verdicts-over-clock-regions.md)
requires each side's independent authentication of this correspondence.

On a constant-law piece the root expression is `d+E[V(next)]`. Endpoint
closure gives its infimum and supremum. The K-step root operator contracts
by at most `1-eta` under the same survival coupling, so it has a unique
bounded value. A stationary closure policy is proper by the uniform bound
and its finite exact rational solve determines that value. For an excluded
endpoint choose a rational same-piece interior delay within delta, before
the draw. Full resets couple the discrete histories exactly; expected
elapsed error is at most `delta*E[N]<=delta*K/eta`. This proves arbitrary
approximation without a waiting cap or changing the probabilities, not
attainment of the excluded delay.

**Selected-side attainment and evidence.** Keep every legal included-endpoint
action tight for the selected exact root vector, then repeatedly remove a
non-goal root with no tight action whose entire positive support remains
retained. The initial root remaining supplies a proper tight policy;
Bellman telescoping attains its value. Conversely an attaining policy has
zero expected cumulative nonnegative Bellman slack (reverse it for maximum),
justified by the uniform geometric tail. Its reachable support supplies a
retained set. On a constant-law interval the elapsed slope is one, so a
tight legal delay is its appropriate included endpoint. Another included
tight action may attain the same value as an excluded endpoint.

Only a selected side proved attained is admitted by this bounded increment,
through the unchanged ordinary
[FR-920](../functional/FR-920-emit-a-timed-product-probability-certificate.md)
document. U0 adds no public field, `attained` member or strict MeanTime
threshold syntax. The selected unattained side keeps the existing unbuilt
Fairness region stop; FR-922's full unattained-bound/strict-comparison
contract remains required and unfinished there. Retx is a U0 instance with
`L=1`, `U=2`, `K=1`, `eta=1/10` (the least positive branch probability, the bound the scan computes), giving attained extrema `10/9` and `20/9`;
those values alone do not authenticate an arbitrary subject. FR-198-AC-6's
two documents must still pass the separate checker before their staged
tests can be activated.

**Dynamic ownership and bounds.** Neither side changes the shared const
`region_built(Fairness)` declaration to true. Its private owner may defer a
syntactic U0 candidate's unavailable route only to authenticate that actual
subject, never directly to solve it. Initial-state/instance precedence stays
unchanged. The checker compares the original fairness objective and
identities before using U0 values, then builds its own source, ranks, future
goal windows, corner correspondence and tight-action scan. Partial Lower
mean-policy/bounds entrypoints do not inherit this exact profile.
[FR-921](../functional/FR-921-check-a-timed-product-certificate-without-the-engine.md)
owns that check. RL-1/RL-5/RL-7 share concrete run, wire/key and declared data
only; RL-2 keeps these abstractions and classifications separate. A failed
semantic premise or selected unattained side retains the unbuilt Fairness
stop; a real admission/work/storage/scalar/state/edge/time/cancel failure
retains its original typed cause, bound and setting. Repeating or retaining
a pass spends the existing cumulative item allowance; no fresh meter,
catch-to-outside conversion or sentinel success establishes U0. The proof
does not admit mixed/given races, other objectives, weak fairness or broader
fairness behavior through this helper, and narrows none of their full
requirements.

### General elapsed-time potential obligation

The following bound does not require R's positive time per operation. It is a
soundness obligation for a future general construction, not a completeness
claim for an ordinary region or corner graph.

Fix a candidate component value rho in [0,1]. Retain the truth bit b read at
the last actual position throughout the departing delay. A state used for
accounting also retains its current scheduler/draw stage and any committed
race; splitting a wait for accounting neither reads P, redraws a delay, nor
introduces a scheduler choice. Let h be a uniformly bounded potential on
these states. For a maximum bound, independently verify:

- For every legal partial wait of duration d, including each prefix of a
  committed wait, `(b-rho)*d + h(after) <= h(before)`.
- For every zero-time actual operation, draw/post choice, or permitted idle
  observation, `E[h(after) | history] <= h(before)`. An actual observation
  updates b by its own predicate reading; an accounting split does not.

The minimum reverses both inequalities. They cover all legal histories and
all post-draw choices, not only a supplied policy. They must be checked over
the entire concrete valuation cell; an endpoint check is sufficient only
after establishing the relevant affine or convex interpolation property.
A saturated clock cannot supply an unbounded potential slope.

Write `C(t)=N(t)-rho*t` for centered residence up to elapsed time t. The two
inequalities make `C+h` a supermartingale along each finite operational
prefix, also when a committed wait is split for accounting. On a history
whose elapsed time diverges, the first exact elapsed-time checkpoint k is
reached after finitely many operational prefixes almost surely. Before
checkpoint k+1, `|C|<=k+1` and h is bounded; dominated optional sampling
therefore preserves the supermartingale inequality between checkpoints.
Between successive checkpoints C changes by at most 1 and h by at most
twice its uniform bound. The sampled supermartingale has bounded
increments. Its Doob martingale part divided by k tends to zero almost
surely, and its compensator is nondecreasing, giving
`limsup C(k)/k<=0`. Since C is 1-Lipschitz in elapsed time and h is bounded,
the same upper bound holds at actual operation prefixes. Reversed
inequalities give the corresponding pathwise liminf lower bound. Bounded
pathwise ratios can then be averaged without exchanging expectation and an
unproved ordinary limit. No bound on operations per elapsed unit is used.

This bound alone does not establish an exact extremum. Sharpness additionally
requires a causal legal policy with cumulative Bellman slack `o(t)` on its
divergent histories, together with independently established divergence and
the authored fairness conditions. Summable per-operation approximation error
is insufficient unless that policy still diverges: a perturbation toward a
zero-duration endpoint can force Zeno. Terminal time-lock and idle-tail
payoffs retain FR-204's separate classifications and must not be inferred
from zero-time equality. A full construction must also establish a finite
representable potential partition, complete source coverage and proper
component/payoff routing. The lemma supplies none of those by itself and
does not enable the currently unavailable general route.

**Fairness on integer times.** No digital row of EN-5 admits a fairness set.
KNPS 2006 states nothing about fairness, argument G says nothing about
enabledness at instants inside a delay, and `FairLoop` is wrong on integer
times. FR-243 (f) keeps EN-1's temporal claims with a fairness constraint to
subjects with no clock constraint.

**Left out although it may hold.** The minimum of an expectation over a free
subject with a reachable time-lock leaves digital clocks. It could return with
a written argument that rounding keeps it.

### Arguments

**A (one reference time, EN-1 temporal claims).** A temporal claim is refuted
by one behaviour, so the rounding threshold may be chosen for that behaviour.
Closed comparisons survive every threshold (Lemma 17); only a strict one, from
a violated interval, can be lost. FR-243 (c) to (e) leave at most one
occurrence whose violation needs strict comparisons, all measured from one
position at time `r`. For a one-sided upper bound `t - r > D` over later
positions, rounding with threshold equal to the fraction of `r` keeps every
such comparison; for the other one-sided cases a threshold just below that
fraction, or equal to it, does the same by symmetry.

**B (origin).** Rounding every time stamp up fixes time 0 and, for a whole
`D`, `t <= D` holds exactly when the rounded `t <= D`. The threshold does not
depend on the run, so Proposition 23 gives one integer-time adversary under
which a deadline event, or a count or sum over the positions stamped at most
`D`, has the probabilities it has densely. A `weighted by R` fraction over
`[0, D]` is the ratio of two such sums, a terminal stutter step weighing 0, so
it is the same value on a run and on its rounding. Rounding down does the same
for `t < D`. A reading from a later position `r` needs a threshold that depends
on `r`, which differs between runs, so no single adversary is given and no row
admits it.

**S (discrete steps).** Rounding keeps the sequence of locations and discrete
events of a run and maps an adversary that diverges with probability 1 to a
randomized integer-time one that does (Proposition 23 and its proof), and every
integer-time adversary is a dense one. So a measure that is a function of that
sequence has the same set of attainable expectations and probabilities, and so
the same minimum and maximum, on both.

**E (maximum with a reachable time-lock).** The event is decided by a finite
prefix. Every integer-time prefix is a dense prefix, and from every state some
admitted continuation exists, one that lets time diverge or one that ends in a
time-lock (FSpec FR-416 "Time divergence"), so the integer maximum is attained
densely. Conversely, round each stamp of a dense prefix with one threshold:
closed guards, invariants and deadlines still hold (Lemma 17, argument B), the
discrete steps are the same, and a dense adversary's finite prefixes give, for
each threshold, a randomized integer-time choice with the probabilities of the
dense prefixes that round to it. So some integer-time adversary meets the event
with at least the dense probability. Nothing here holds for a minimum: an
integer-time adversary can fail to find a dense schedule that runs into a lock
(`Split`, `Pinch`).

**D (deadlock freedom).** A dense deadlock is a quiescent state from which no
step is ever enabled. Delay it past every constant and round: the integer run
reaches the same discrete state with every clock past every constant, where
each closed guard has the same truth, so it is a deadlock there. In the other
direction, a closed guard enabled after some real delay from an integer
valuation is enabled after a whole delay.

**G (given delays).** With every delay drawn from a `discrete` distribution
and constants scaled to integers, every time stamp before an idle tail is a
whole number on every run: the digital process is the dense process. Only the
idle tail's stutter stamps are chosen freely; a form that reads state
predicates, or weights the tail by 0 or by the whole rest of its window, reads
the same on every choice. A count of positions in a time window does not. The
argument says nothing about which constraints are enabled at instants inside a
delay, so it covers no claim with a fairness set.

**M (mixed race).** Statement not checked; the RL-4 vectors in "Hand vectors for the oracle" are its falsifiers. The subject is diagonal-free (the admission row requires it), so a region decides every guard and invariant. Premise P: at every state of the product each given identity's delay is drawn afresh, conditioned on its window at that state (FSL FR-204 Behavior; FR-923), so the state keeps no pending timer and no key names a drawn delay. The one exception is the identities tied at the winning instant: a tie decision state carries them in its `pending` member (FR-204-AC-35, FR-923) and they fire at that instant, in the scheduler's order, with the delay already drawn. The race timer: the race at a state has its own clock `w`, reset at the state, whose constants are the support points of the given identities; the region chain is over the model clocks and `w`, and the region unit is the plain LCD of the clock constants and the supports. A given draw `g` is then a region boundary (`w = g`), where without `w` a class could hold delays on both sides of `g` (a live clock with a nonzero fraction, `g` above every clock cap, a fractional `g`). `w` saturates above the largest support point; a class there holds delays after every given identity has fired. Joint class: a free identity's class is its `steps`, the number of region time successors from the state's region (over the model clocks and `w`) to the region its delay reaches, so it is placed against `g`, every integer crossing and every live clock's nonzero fraction; the joint class of a row is one class per free identity together with, among identities of equal `steps`, the weak order of their delays (their `rank`: equal rank is an exact tie). Free identities in different `steps` are ordered by `steps` alone. In a saturated region, which has no fractions, the `rank` of the identities placed there is their weak order (before, equal, after), so two identities have three joint classes there and `k` have the ordered Bell number (13 for three); an equal pair is the exact tie of FR-204-AC-35. Claim: the outcome of a race (which identities fire, and in what order within a tie) and the region it reaches depend only on the drawn given vector `g` and the joint class. Reason: under P nothing after the draw depends on a free delay except through the region reached at the winning instant and the order in which the winners fire at it. A loser leaves no trace under P: the winner's post region is the region at the winning instant, so the fractional order of a loser's delay against other delays and clocks in other `steps` cannot change any outcome; this is why the order against every live fraction (which would give 33 joint classes for AC-11) is coarsened to rank inside one `steps` (29). Two delays in one joint class reach one region and order every comparison alike. The scheduler's choice of free delays is therefore a choice among finitely many joint classes per row. Were a timer to persist across states, P and the argument would fail. The integer-tick rows of the digital MDP are the classes with whole delays and are no basis for a verdict (`Overtake` under a workload, the narrower mixed shape).

**MQ (mixed elapsed transform).** The elapsed clock joins the model clocks
in M's class chain, with its activation/reset and threshold constants.
Inside each joint class both completed indicators (`e<=c`, `e<c`) and
censoring (`e>W`) are constant. The kernel therefore retains the complete
given and operation support without charging a representative delay as a
reward. Region traversal is not an observation; an actual winning operation
may complete at W, while a jump that first passes W censors before its later
observation. For source continuation remove the objective, retain the
private unit-rate progress controller, and record a crossed unit even when
a multi-successor jump lands above it. Resetting that private clock after a
crossing is unobservable and redraws no race. Each reset counted as progress
accounts for at least one actual time unit, so infinitely many imply
divergence. A zero-time reset below the boundary may seed a fresh private
controller phase but is not progress; repeatedly taking such seeds cannot
establish a divergent stay. Every divergent physical source run has a
controller reading without premature resets, where finitely many crossings
are impossible while its rate-1 clock keeps advancing. Removing
private/objective clocks renumbers the surviving model
fractions. This composes M with L/LC only when each side establishes their
source and progress premises independently. In particular all component and
exit computations use the normalized row evaluator, not raw row kernels of
mass P(g): treating 1-P(g) as an escape would invent a continuation.

Mixed subsystem extraction expands a selected normalized component exit
into proper internal routing toward that exit, then maps private given-row
choices back to one whole `FreeDelays` action at each public state. Reverse
distance routing chooses an internal action with a positive-probability
successor nearer the selected exit, all its successors remaining in the
component. On a finite component this reaches the exit almost surely:
every bounded-length attempt has a fixed positive success probability.
All positive given vectors remain outcomes, not scheduler alternatives.
The existing subsystem wire then carries the selected public-state policy
and exactly its public closure; its checker derives the complete induced
chain and solves it independently. No private row key, extra tag or field is
introduced. An omitted action summarizes zero only for an independently
established inactive divergent stay. Nonmixed LC4 exit recipes retain their
existing interpretation.

**MP (mixed expected-elapsed boundary).** Outside this construction.
M and MQ preserve the unpriced race kernel and quantile terminal transform;
a joint class alone does not price an open interval's elapsed time. The
current mixed MeanTime route remains unbuilt and stops typed
`Incomplete`, including a delay-independent infinity for which no separate
region argument has been established. It does not borrow a digital value.
The existing timed-consolidation ownership retains the expected-time
abstraction, its boundary/ray coverage and concrete policy-lifting proof,
and the independent checker as follow-up work. This mixed-race extension
adds no priced row wire member, priced acceptance vector or checked pricing
theorem.

### Later-activation elapsed quantiles

**L: finite symbolic quotient, both extrema.** This bounded argument for
[FR-877](../functional/FR-877-certify-elapsed-quantile-verdicts.md) establishes
the acyclic case; LC below extends it to the supported cyclic kernels.
It covers strictly later activation on a finite acyclic discrete-state
subject: all delays free, scheduler `every`, no fairness, a fixed clock
universe, all live clocks of rate 1, constant rational resets and
diagonal-free rational comparisons. `A` and `B` read discrete state only;
the finite random outcome distributions depend on discrete state and the
chosen transition, not clock magnitudes. Each side checks these premises
itself. A cycle, a changing clock universe, clock-dependent probability or
predicate, a workload, or a given/mixed delay race is outside this argument.
This slice covers the later-position hand vector below. LC removes its
acyclic, free-delay and every-scheduler restrictions using the existing
workload and given-race kernels; unestablished source premises retain typed
`Incomplete`.
This acyclic argument alone does not establish the cyclic case; LC below
supplies its component, progress and value argument. The whole
[FR-877](../functional/FR-877-certify-elapsed-quantile-verdicts.md) contract
and AC-1–6 apply, including cyclic `Retx`'s required verdicts. Existing
digital or interim-grid answers do not substitute for those arguments.

**Construction.** Scale the model constants, resets, `W` and `c` by their
plain LCD to integers. A state is the discrete state, the monitor phase
(`inactive`, `active`, `complete`, `censored`), and one joint region of the
model clocks and, while active, elapsed clock `e`. Each clock records its
integer part through its largest relevant constant, its zero fraction, and
its nonzero fraction's ordered equivalence class; larger values saturate.
The elapsed cap is the existing `W+1` wire cap. A threshold `0<=c<=W` is among
the scaled comparisons; for `c>W` every finite completed value is already
below `c`, while censoring exceeds every finite threshold. A typed `c<0` makes both completed indicators false because `e>=0`; it introduces no region boundary. Before activation `e` is absent.
At the actual activating observation insert `e=0` into the zero class. While
active it has rate 1. `A` and `B` are read only at actual initial or discrete
step observations, using the current same-observation completion convention;
none of the new hand cases needs that convention. A synthetic region delay
is not an observation. It detects the first `e>W` crossing as censoring;
`e=W` still permits completion at an actual observation. Complete and
censored states are absorbing frozen keys, so no stopped clock is advanced
beside running clocks. This is not a stopwatch construction. Ordinary and
frozen objective keys use `running`. A legal idle-tail or stop-at-lock
summary uses `enter-idle-tail` to an `idle-entry` key that copies the source
model clocks, optional elapsed clock and monitor phase exactly. Its terminal
payoff is derived from the tail/lock, not from a fabricated elapsed-clock
jump or another observation; an inactive entry pays 0 and an active
noncompleting entry pays `-q`.

The deterministic delay move takes the immediate time-successor region when
every traversed invariant holds and urgency permits time to pass. In an open
region the last fraction class reaches its next integer; at a zero boundary
the zero clocks enter the first open class. Saturated clocks stay saturated.
An enabled discrete action keeps its full distribution over outcome/reset
pairs, with equal resulting region keys' masses added. No rational
representative delay is charged as elapsed reward: only the symbolic clock
and the two threshold predicates determine terminal reward. Representatives
may evaluate the concrete run API only after constancy on the region is
established, and may reconstruct a concrete witness; they do not select a
finite grid of possible schedules.

**Why the quotient preserves a choice.** For two valuations in one region,
each integer diagonal-free comparison has the same truth. A constant reset
gives the same new integer and zero class and preserves the order of all
unreset fractions. With time passing, the next boundary is determined by the
largest nonzero fraction, or departure from a zero boundary (a clock leaving
its largest relevant constant saturates immediately). Thus both
valuations can follow the same finite sequence of time-successor regions;
within each open cell a positive delay can be chosen, and at a boundary the
required exact delay can be chosen. Invariant truth on each traversed cell
ensures that the whole delay is legal. Each enabled discrete action therefore
has exactly the same distribution over successor regions from either
valuation. This includes all random outcomes together: the scheduler chooses
the delay and action before their random draw, and cannot choose a different
pre-draw time for different future outcomes. After an observed outcome the
scheduler may adapt to the full history.

**Why this proves MIN and MAX, not just a witness.** Delete same-region
waiting, which changes no future action, reset class or terminal predicate.
Replace forever waiting by its legal idle-tail outcome only where unbounded
waiting is possible. Between two discrete steps, successive region boundaries
are finite until saturation; a bounded invariant stops that sequence, rather
than authorizing a forever-wait choice. Acyclicity bounds the number of
discrete steps on every branch. The remaining objective graph is a finite
DAG. Independently build a **separate, complete model-only source region
graph**: it has no elapsed monitor, no `e`, no `W` crossing, and no absorbing
measure completion/censoring. It continues through every model transition
after the measure would finish. In this acyclic slice a divergent source
continuation exists exactly where a finite source path can reach a legal
unbounded idle region. Reverse reachability in that source graph identifies
the globally time-locked **source** states. Project the joint objective
region onto model clocks (renumber the remaining fraction ranks) to read that
independently established fact; do not infer it from the truncated objective
graph. This includes a terminal `x<1` open source region from which time can
increase but never diverge. At each globally locked source state include its
legal stop-at-lock objective outcome, without inventing another observation;
retain its other finite continuations. This preserves ending at a time-lock
as well as any later completing position of a continued run. In contrast,
later `A`, mandatory `B` exactly 1 ms later, then an unbounded idle source
tail is not locked at `A`; with `W=4`, `c=1`, `q=1/2` its transformed MIN is
`1/2`, not `-1/2`, even though the objective graph absorbs before the idle
tail. This is a required regression for the source/objective separation.
At a terminal its reward is exactly
`r_le = 1_activated * (1_{M<=c} - q)` or
`r_lt = 1_activated * (1_{M<c} - q)`.
An inactive idle end or lock pays 0; an active noncompleting idle end or
finite lock is censored and pays `-q`, by the bound FSpec FR-416 time-lock
rule. Backwards induction defines respectively the least and greatest
action-weighted successor values. The preceding paragraph lifts every
abstract action to a concrete delay/action from *every* valuation of its
source region, with the same branch probabilities. Conversely each concrete
action projects to one of those choices. Induction therefore gives the same
two values densely and in the finite product. Randomized or history-dependent
dense choices give convex combinations of these continuation values and
cannot improve either extremum. An optimizing deterministic region policy
can be lifted branch by branch. Both bounds are attained in this slice.

**Progress and equality.** No infinite discrete Zeno behaviour survives the
acyclic premise. Infinite partial waiting in one bounded open region is not
an admissible divergent run and is not an abstract action. A genuine global
time-lock is retained by the preceding reachability test and its specified
stop payoff, whether or not it is local. An unbounded idle tail has a
divergent realization; with clock-free
predicates it cannot create a new activation or completion truth. Complete
and censored prefixes need an admitted continuation; in this slice every
finite branch has either a divergent idle continuation, a later finite lock,
or further acyclic steps to one of these. No assumption about an unattained
infimum/supremum is needed. Cyclic subjects require a separate checked
progress/end-component argument; positive delay alone is insufficient.

For the strict comparison use the MAX of `r_lt`. Below 0 every activating
scheduler has negative transformed expectation. At maximum 0, equality can
violate the claim only if it activates with positive probability. Search
positive-probability successors of all Bellman-tight actions from the initial
key. A path to activation can be combined with maximizing continuations to
give equality and positive activation. Conversely an equality policy cannot
use a strictly suboptimal action with positive probability in this finite
DAG: its nonnegative Bellman deficits would make its value less than 0.
Thus no tight reachable activation means every equality policy is inactive;
the strict quantile holds for every activating scheduler. This is the
existing tight-action rule, with the region clock included in each key.
At equality the producer must extract an **activating** tight policy: retain
a tight positive-probability path to activation, force its choices, and use
maximizing continuations elsewhere. Selecting the first arbitrary tight
action is insufficient. In a subject choosing between inactive `skip`
(reward 0) and later-activating `go` with fair measures 1 and 2 ms, at
`c=3/2`, `q=1/2` both choices are tight at MAX 0. `skip` is vacuous, while
`go` has rewards `1/2,-1/2` and refutes the strict quantile at equality. The
complete concrete replay must demonstrate `go` and its positive activation
mass. The finite-DAG path can be chosen without repeated keys; a cyclic
extension additionally owes a progress-admissible activating-policy argument.

The argument is self-contained for the premises above. As a primary-source
cross-check, KNSS 2002 sections 6.1–6.2 construct the region graph and impose a
separate divergence condition (Definitions 20–21); their probability choice
has a selected distribution over discrete outcomes and clock resets. That
is compatible with the free-delay slice, but does not prove FSL's
given/mixed conditioned race or its locked-run payoff extension. Their
theorem is not used to admit those cases. Source inspected:
[author-hosted full paper](https://www.prismmodelchecker.org/papers/tcs02.pdf).

**Block design and cost.** Endpoint/corner-only evaluation fails on the
later-position vector: both endpoints give CDF `1/2` at 1 ms while every
interior time gives 0. A finer grid is only a falsifier. General boundary
regions solve a different numerical-time objective and introduce an
unneeded attainment problem here. Choose the symbolic finite-DAG mechanism
above first, with conservative independent premise checks. With `k` clocks
and largest scaled constant `C`, region count is bounded by a constant
multiple of `(C+2)^k * k! * 2^k` per discrete/monitor state; the existing
clock, scale, cap, state, edge, rational-bit, storage and work limits must
stop construction before a verdict. Do not add a ticket-specific budget.

The producer owns its region state, successor, reset, observation monitor,
premise check and terminal folding; the checker owns separate implementations
of all six, using its existing per-clock rank representation rather than the
producer's ordered sets. Neither calls the other's builder or monitor. They
may share RL-1's concrete step operations, RL-7's declared admission/payoff
data, and RL-5's existing key types/encoder only. No second wire format or
certificate-provided transition graph is introduced. The plain LCD and the
joint region fraction order include `e`; the elapsed slot and phase use
FR-920's existing key alternatives. Frozen terminal fractions remain their
recorded fractions and are never renormalized by later time traversal.

The product returns the existing graph/key interface to the quantile solver,
whose MIN/MAX objectives and tight-action check remain explicit. The numeric
writer and independent checker derive `route=region` for this slice,
including `<=`; the stated route is compared before values are read.
The refutation path uses the existing `ProbabilisticCounterexample`,
`ProbabilityWitnessPath` and `ProbabilityWitnessStep`: the last already
carries an exact rational `elapsed`, semantic action/transition/draw and
post-state/key. Unfold the chosen finite policy to a prefix tree; from the
current exact valuation select the next boundary delay, or a rational
interior delay strictly before the next boundary, consistent with the
symbolic edge. Carry the same chosen delay/action at a common prefix before
its draw. Include every positive-probability outcome through a decided leaf,
and charge expansion to the existing witness limits. This tree can be
larger than the region DAG; hitting a limit retains typed `Incomplete`.

The checker independently reconstructs the prefix tree, requires consistent
shared prefixes and complete outcome coverage, calls RL-1's exact delay and
step operations for every edge, independently projects the resulting clocks
and elapsed monitor to the claimed key, and recomputes all probabilities
and the conditional transform. It trusts no stated probability, symbolic
path price, representative elapsed duration or producer monitor. This is the
required concrete replay boundary; changing the proof route alone is
incomplete. No new witness wire type is required.

Tests are FR-877-AC-7–13: closed and strict hand CDF extrema, positive proofs
for both directions, a negative interior witness, both MAX-zero activation cases
and deliberate activating extraction when inactive and active choices tie,
reset/window/equality/censor/freeze, inactive and active tails/locks,
declines outside the contract and at limits, source-only lock classification
past an absorbing measure, and proof/refutation tampering.
The existing rational-delay oracle remains test-only and supplies falsifying
interior schedules, not evidence of completeness. Producer/checker agreement
is checked against those written hand values, not used as their oracle.

### Cyclic elapsed quantiles

**LC: scope and finite graphs.** This extension removes the acyclic premise
of L; a cycle is not a refusal condition. It uses L's exact joint regions,
terminal rewards, observation discipline and constant-reset argument. The
finite kernel at an action must be re-derived from the permitted concrete
dynamics, including every positive-probability outcome before any subsequent
scheduler decision. Under every-scheduler free delays this is the finite
distribution of the selected identity's random outcomes. For a free-delay
workload, the scheduler selects the region/delay and the workload resolves
the enabled identities with its declared weights: guard truth and those
weights fix that distribution throughout the region. All-given discrete
delays have integral reachable timestamps at their plain LCD; enumerate the
actual drawn race and ties, not arbitrary scheduler unit waits. Although
actual given-race observation timestamps are integral at the LCD, censoring
is synthetic: if a selected race fires after `W`, absorb in the first joint
open cell after `e=W`, before applying any later operation/reset or inserting
a tie choice. This terminal cell may have open model-clock fractions; it
has the same fixed `-q` payoff throughout. The source still takes the full
actual race, without measure clipping. A bounded state with no conditioned
given racer is a source lock; legal unbounded waiting is an idle summary,
not a new wait-then-race scheduler choice. These already specified kernels
retain their information order. No argument here
licenses a new conditioned mixed-delay race, a fairness set, clock-dependent
probability or other source dynamics whose finite abstraction has not been
established. Such pre-existing route obligations are not replaced by a cycle
decline. In particular all existing FR-877 AC-1–6 remain required.
For elapsed workloads, derive whether the complete objective graph has
remaining scheduler choices independently on each side. With one kernel
per nonterminal state, FR-920's `workload` spelling and exact signed chain
values apply to either comparison. With residual choices, the transformed
minimum for `<=` uses `workload-minimum`, and the transformed maximum for
`>=` uses `workload-maximum`. This is the quantile transform's direction,
not the direction of a plain probability bound. A refutation retains this
full graph's objective spelling even though its selected recipe is a chain.
The checker establishes the choice fact before using offered value rows,
including value-free documents; it never infers it from offered metadata.
The clock-free `A`/`B` premise is the current checked-claim boundary, not a
new runtime restriction: S3's `clock_reading_predicate` refuses these reads
until they have a package form; the existing `clock_predicate` oracle tests
pin that boundary. This change does not introduce a second predicate gate.

Build two separate finite graphs on each side. The **source graph** has the
complete permitted dynamics, model clocks and no measure monitor, and keeps
all successors beyond a completed/censored measure. The **objective graph**
adds `e` only while active and makes completed/censored keys absorbing.
Source closure facts are attached to objective keys by projecting their model
region; neither `W` nor objective absorption classifies a source lock.

**LC1: exact progress and locks.** For continuation analysis only, refine a
source region with a private clock `z`, initially 0, of rate 1 and invariant
`z<=1`. At `z=1` a forced zero-time administrative tick resets it to 0 before
another positive delay. The tick neither changes model state nor creates a
run observation. It preserves urgent states and all model guards/invariants.
An infinite lifted path has infinitely many ticks exactly when its elapsed
time diverges: each tick accounts for one further unit and no delay can pass
a unit boundary without it. This clock and its controller state never enter
the probability document's key or value rows. They decide continuation facts
only, so a certified value cannot depend on a hidden tick phase.

A **global source time-lock** means no divergent continuation exists, even
one of probability zero. Find accepting strongly connected components with a
tick in the private source graph's **positive-support graph**, then reverse
reachability to them. A source model region is globally locked exactly when
its fresh `z=0` refinement cannot reach one. This is existential graph
reachability, not an almost-sure winning test or an end-component test. For
example, a source retries after one time unit, continuing with probability
`1/2` or entering a finite lock with `1/2`. Its all-continue path diverges
but has probability zero. The initial state is not globally locked; adding
an immediate stop there would change an active measure incorrectly.
Later actual locks are still retained with their probability.

Separately, a chosen probabilistic continuation is admissible when, almost
surely, it either ticks forever or ends at a genuine global lock. These are
different questions. A canonical admissible source suffix can be constructed
by giving every available abstract source action positive probability and
realizing its delay in the private joint regions. Each bottom class of that
finite chain either contains a tick and visits it infinitely often almost
surely, or has no reachable tick and is a genuine source lock, where the run
ends. Thus a frozen objective prefix is not required to reach an objective
idle node to have an admitted source continuation. The source graph uses the
same permitted dynamics/weights/draw phases as the subject, not an enlarged
set of transitions unavailable to that subject.

For an **inactive** objective component, staying forever can legitimately
pay 0 even when infinitely many model operations occur. Decide that capability
on a private tick refinement restricted to the component's fully internal
actions. Its accepting maximal end components contain ticks; within one,
positive-probability selection of its internal actions visits ticks almost
surely. A finite almost-sure reachability/controller computation identifies
the entries from which such a class can be reached and maintained: start
with all private states, retain only states that can reach the accepting
component union using actions whose entire support stays in the retained
set, and iterate to a fixed point. A rank-decreasing positive successor
selects a canonical reach action; every bottom class under those actions
meets the target. Once an accepting component is entered, its canonical
positive mixture of internal actions visits a tick infinitely often. The
clock reference may be initialized afresh when this stay protocol is entered;
this reset is bookkeeping, never a counted tick. If needed during the finite
reach phase it may be restarted, which cannot invent elapsed time. The
controller must still establish infinitely many full-unit ticks. If a
divergent stay is possible from one member of a maximal component, internal
almost-sure navigation first reaches a suitable member and enters that
controller with a fresh clock reference; every member then has that zero
option. The private construction checks the resulting entry/controller
condition, not a flag inferred from one positive delay. No provided
component, tick successor or progress flag is trusted.

For an **active undecided** objective component, admissible staying is
impossible. `e` is never reset there, is at most `W`, and its integer part
cannot decrease. An integer crossing cannot lie on a returning cycle and
saturation would leave the component for a censored terminal. Hence infinitely
many ticks cannot occur while it stays active. Positive delay edges alone
give no contrary evidence: decreasing delays can total a finite amount.
An infinite zero-time geometric retry of probability zero need not be
divergent; admissibility is almost sure, not sure on every path.

The finite-region step argument in L applies also to the private clock:
from every valuation of a joint region each chosen successor/reset has the
same kernel and a rational boundary/interior realization. Ticks force one
unit between resets, so an accepting infinite private path has a consistent
divergent concrete lift; it is not an arbitrary midpoint lift that may be
Zeno. As a primary-source cross-check, Sproston's
[2026 paper, Propositions 1–2 and section 5](https://arxiv.org/html/2611.29365v1)
gives region preservation and the unit-tick/Büchi reduction. Its premises
include finitely many rate-1 clocks, integer diagonal-free constraints,
zero resets and valid finite probabilistic edges. LCD scaling and L's
constant-reset lemma discharge the different reset syntax here. Its
nonblocking premise does not cover FSL's locks: those are handled explicitly
above, not attributed to that theorem. The signed terminal/MEC argument below
is likewise additional reasoning.

**LC2: quotient every nonterminal maximal end component.** A component `C`
has strongly connected support and a nonempty set of actions at each member
whose **entire** positive support stays in `C`. Monitor phase is monotone, so
such a component cannot mix inactive and active phases. For any chosen exit
action `a` at member `s`, let `p_C` be its probability of returning to `C`.
It is an exit only when `p_C<1`. Replace it at the quotient node by the
outside distribution `P(s,a,t)/(1-p_C)`, summing equal outside targets. Each
source-lock stop is also a legal exit with its derived payoff, never a
producer-stated terminal label.

The normalized exit is attained from every member. Select fully internal
actions with positive probability until the exit owner is reached; finite
strong connectivity makes the hitting probability 1. Attempt the exit and
repeat that navigation after every return to `C`. Each attempt leaves with
probability `1-p_C>0`; after finitely many attempts almost surely it leaves,
with exactly the normalized outside distribution. No claim reward accrues
internally. Every finite navigation history has a concrete rational lift;
the event of navigating forever has probability zero, so even a Zeno
infinite navigation path does not invalidate this strategy.

At an inactive component with the independently established divergent-stay
capability, add an optional terminal outcome 0. A nonprogressive component
must exit or end at a genuine source lock. A nonprogressive component with
no exit and no derived source-lock outcome would contradict completeness of
the permitted source/objective construction, not justify a numeric guess.
Each component's members therefore have one optimal value for each extremum:
the best of its normalized exit expectations and the legal zero stay, if any.

The quotient has no nonterminal end component. If it did, replace its nodes
by the original components and its normalized exit choices by the original
exit choices plus fully internal navigation. Their positive supports stay
in that union and connect it strongly, giving a larger original end component
and contradicting maximality. A quotient end component containing no
collapsed node would already have been an original one. Optional zero stays
are terminal outcomes, not new nonterminal loops. Consequently **every**
policy on the finite quotient reaches a terminal almost surely. Each side
also runs an independent all-choice terminal-attraction check on its actual
quotient; it does not merely change `Topological` to `Absorbing` on the
original graph.

**LC3: exact dense MIN and MAX.** The quotient is a finite stochastic
shortest-path problem with no intermediate reward and bounded signed terminal
rewards in `[-q,1-q]`. All-choice absorption gives a uniform geometric bound
on avoiding terminals: if no finite horizon had a uniformly positive chance
to reach one, the finite state/action graph would contain a nonterminal end
component. Thus expected absorption time is finite uniformly over policies.
The Bellman operator's sufficiently high iterate is a contraction; its fixed
point is unique. For MIN take the least action expectation, and for MAX the
greatest. A deterministic maximizing/minimizing quotient action at each node
achieves that fixed point. Choose exact policy iteration: start with any
quotient policy (all are proper), solve `(I-P)V=b` in exact rationals, and
switch only actions with a strictly better expectation. Retain the current
action at a tie. The inverse `(I-P_new)^-1 = sum_n P_new^n` is nonnegative
and finite, so a strict improvement gives a componentwise improvement with
at least one strict entry. No policy repeats; finitely many policies imply
termination at the unique Bellman solution. The checker verifies its own
quotient equations/absorption and solves each counterexample chain and its
activation/violating masses independently. Worst-case policy count is
exponential; all graph, iteration and rational growth work is charged to
existing limits. A plain exact induced-chain enumeration is a complete but
more expensive reference, not another default gate.
No floating tolerance, finite iteration horizon or grid establishes equality.

Every quotient action has the dense realization just proved; zero stays have
their private divergent controller and decided prefixes have admitted source
suffixes. Conversely any admitted dense strategy has, almost surely, either
a terminal or an end component as its infinite recurring support. A forever
active component is excluded by `e<=W`; an inactive divergent one pays 0;
a nonprogressive recurring component must be left or ended at a genuine
source lock. Inside any component its optimal exit/stay bounds apply to
every randomized, history-dependent continuation. The recurring-support
fact is elementary here: there are finitely many region actions and a least
positive kernel probability. If an action occurs infinitely often, the
chance to avoid any one of its positive successors for its next `n`
occurrences is at most `(1-p_min)^n`, tending to 0. Almost surely, the states
and actions occurring infinitely often therefore have closed support;
the suffix paths connect their recurring states strongly. They form an end
component. For a history-dependent sequence of exit attempts, the eventual
outside distribution is a convex mixture of the normalized exit kernels:
an attempt's contribution is weighted by its probability of leaving, and
those weights sum to the probability of eventual exit. Any remaining
admissible stay has the independently established inactive zero payoff.
Equivalently the lifted
bounded Bellman values form a supermartingale for MAX and a submartingale
for MIN, with component navigation carrying no reward; absorption or an
inactive zero stay supplies the terminal value. Bounded convergence gives
the matching inequalities for every admitted dense strategy. The attained
quotient strategies give equality. This establishes **both dense extrema**,
including cyclic support, and their attainment for this terminal objective.
It says nothing about attainment of an expected elapsed-cost or ratio bound.

The proof document still lists original reachable keys. Each side checks
their terminal rewards, equality of all values within each component, the
normalized quotient Bellman equalities (`exact`), or upper inequalities
(`upper`), and the proved all-choice absorption. An arbitrary constant on an
original zero-time loop cannot pass by satisfying its self-loop equation.
There is no component graph or producer progress annotation on the wire.

**LC4: strict MAX-zero and a finite cyclic refutation.** Tight actions are
computed after the component equations, not selected from an unconstrained
cyclic fixed point. At maximum 0 retain a positive-probability tight route
to activation, choose its exits deliberately, and complete the strategy with
proper tight quotient actions; internal navigation is tight because every
component member has the same value. All quotient policies are absorbing,
so this completion is admissible and maximizing. An optimal equality strategy
cannot use a positive Bellman deficit with positive probability: bounded
optional stopping would make its value negative. Therefore absence of tight
reachable activation excludes activating equality, while presence constructs
a refuting equality strategy. The existence test and extracted policy must
agree; an arbitrary inactive tight stay is not that policy.

A finite complete tree is not sufficient evidence for cyclic equality. After
activation let a retry pay `1/2` with probability `1/4`, pay `-1/2` with
probability `1/4`, or return with probability `1/2`; a fallback crosses `W`
and pays `-1/2`. Retrying until a terminal is almost surely finite and has
exact expectation 0, so it refutes the strict form. Truncating after `N`
retries and falling back has expectation `-2^(-N-1)` for every finite `N`.
No tolerance or larger finite tree proves the equality counterexample.

Use the existing `ProbabilisticCounterexample` with empty `paths`, its
`subsystem` containing a canonical `timed-product/v1` `elapsed-quantile`
`exact` document, and its existing scheduler rows as a **quotient strategy
recipe**. This is a new expressly checked counterexample-role interpretation
of existing fields, not a new payload or `TimedChain` reinterpretation:

- At each reached nonterminal state outside a maximal component, one row
  selects one original action.
- In each reached component, exactly one row at an original exit owner
  selects its external action. The checker derives the component and
  normalized distribution and constructs its own canonical almost-sure
  internal navigation; internal navigation rows are neither required nor
  accepted in this role.
- Zero rows for a whole reached inactive component mean commitment to its
  independently derived divergent zero stay, permitted only after its private
  Büchi controller has been constructed. Partial/multiple component rows,
  a non-exit action, or an omitted noncomponent choice refuse the recipe.

Offered rows are strictly ordered by complete key and deterministic in this
role; a `Randomized` offered row is refused, never silently reinterpreted.
Action lookup at its owner must select exactly one full kernel; an ambiguous
alias is refused unless the independently rebuilt kernels have been proved
identical. At an exit owner attempt that exit immediately, before choosing
an internal action. On return inside the component, navigate using only
fully internal actions and retry at the owner. The synthesized navigation
may randomize internally; it is not an offered randomized scheduler row.
No navigation draw can leak outside or anticipate the chosen exit's draw.

The chosen quotient recipe induces a finite absorbing chain. The checker
rebuilds **all** positive-probability successors of each selected action,
checks the exact cyclic signed terminal values independently, and separately
solves activation mass. `<=` is refuted only at a negative transformed value;
`>=` only at a nonnegative transformed value **and positive activation mass**.
The required key set is the selected quotient's reachable states expanded
to every member of each reached original component (including members the
chosen navigation might bypass). Each such member carries its common chain
value; missing/extra rows or a row outside that derived closure reject.
Metadata is derived from
the checked claim; `optimization` retains the claim's declared objective,
but this counterexample entry checks its selected chain rather than claiming
to certify the global optimum. Claim-role checking remains separate.

The recipe denotes a concrete history-dependent scheduler for its unbounded
support. Each side independently defines canonical ordering of its derived
region/action choices, finite internal navigation to the selected exit,
and exact rational boundary/interior delay realization from the actual
threaded valuation. A common history chooses its delay and action once,
before the next random draw, and every draw then has its recomputed kernel
probability. In a zero-stay branch the checker constructs the private
tick/Büchi controller; its ticks constrain actual delays and are not
observations. Thus no unbounded concrete tree is enumerated and no region
midpoint is claimed to repeat as a literal concrete Markov-chain state.
The finite recipe, independently rebuilt kernels and canonical lifting rule
cover every finite history; the chain's absorption/progress argument covers
its infinite paths. Actual graph, storage, work, scalar or document limits
retain typed `Incomplete(LimitReached)` naming the exhausted setting; cyclic
support alone does not.

**Implementation boundary.** Producer and checker separately own source
tick graphs, existential source-lock SCCs, objective regions/monitors,
maximal end components, normalized exits, inactive Büchi stay controllers,
all-choice absorption and signed solves. No shared `timed_axes` classifier
that ignores elapsed clocks is a substitute. Reuse shared keys, concrete-run
operations, admission/payoff data and existing document/witness types only.
The checker counterpart hook is `replay_elapsed_subsystem(system, claim,
witness, limits, cancel, work)` under its existing timed document module;
the witness dispatcher selects it before the generic untimed subsystem
checker. PR-4308's concrete-path replay remains for finite displayed paths;
it does not establish a cyclic recipe's complete outcome coverage or monitor.
FR-877's additional cyclic acceptance cases below and AC-1–13 all belong to
this same Block/PR, before enabling the full elapsed route.

### Hand vectors for the oracle

Each has a closed, diagonal-free subject.

- **Positive lower bound** (FR-204 `Gap`): `always[1 ms, 2 ms] holds(false)`
  has dense maximum 1, integer maximum 0.
- **Reading from a later position:** `first` at `t` in `[0, 1]` ms resets `x`
  and draws `lost` with 1/2. A lost run starts a measure at `t` and ends it at
  `y = 2`, so `M = 2 - t`; otherwise it starts at `y = 1` and ends at `x = 2`,
  so `M = t + 1`. The dense minimum of `Pr(M <= 1 ms)` is 0, the integer one
  1/2. This applies to an elapsed quantile, and equally to a deadline, `steps`
  or `accumulate` horizon read from the position that starts `M`.
- **Given against free** (FSpec TC-374 `Overtake`): operations `a` and `b` at
  `Init`, `c` and `d` after `b`, all of weight 1; `a` and `c` take exactly 1 ms,
  `b` is free, and `d` is free with guard `z >= 1 ms`, `z` never reset. `d` is
  reached with probability 1 densely (`b` at 1/2 ms). Under a workload `W`
  the integer maximum is 1/2 (`b` at 0 leaves `d` to tie with `c`; `b` at 1 ties
  with `a`, the weights deciding each tie); under `every scheduler` the tie is
  the scheduler's and the integer maximum is 1, so the integer rows refute the
  dense value only under `W`.
- **Time-lock, minimum** (FSpec TC-374 `Split`): the dense minimum of reaching
  `Done` is 0, the integer one 1/2.
- **Time-lock, maximum of an expectation** (FSpec TC-374 `Pinch`): `first` at
  `t` in `[0, 1]` ms resets `z`, under `z <= 0` only `x <= 0` or `x >= 1` leads
  on, so every `t` strictly between time-locks. The dense maximum of the
  expected elapsed time to `Done` is infinite, the integer one 1 ms.
- **`weighted by delay` event** (FSpec TC-374 `Skew`): a fair branch after a
  free time `t` in `[0, 1]` spends `1 - t` or `t` in the counted states within
  `[0, 2]` ms. Densely both reach 1/4 of the window at `t = 1/2`, probability 1;
  at integer times exactly one does, probability 1/2.
- **Strong fairness** (FSpec TC-374 `FairLoop`): `loop`, guarded `x <= 1` ms,
  resets `x`; `t`, guarded `x >= 1` ms, sets `done`; `x <= 1` ms while not
  `done`. Under `fair strong t` the dense minimum of reaching `done` is 0
  (`loop` every 1/2 ms never enables `t`), the integer one 1 (time passes only
  by reaching `x = 1`, where `t` is enabled).
- **Narrower mixed shape.** `b`, free, at `Init` under `x <= 1` ms, `x` never
  reset, leads to `S`; `c` at `S` has guard `x >= 1` ms and
  `delay ~ discrete { 0 ms: 1, 1 ms: 1 }`, and no free identity competes with
  it. Densely `b` at `t` strictly between 0 and 1 conditions `c` onto delay 1,
  so `c` fires after 1 ms and `eventually[0 ms, 1 ms]` of its effect has
  minimum 0; at integer times `t = 0` gives 1 and `t = 1` gives 1/2, minimum
  1/2.
- **Count over an idle tail** (FSpec TC-374 `Burst`):
  `fraction holds(phase = 1) over [0, 1 ms]` is `(1 + m)/(2 + m)` for every
  `m >= 0`, supremum 1; whole-unit stutters give at most 2/3.

## Passages replaced

This record replaces the statements below; each now points here.

| Passage | Was | Is |
| --- | --- | --- |
| ADR-026 SS-7, §9, EZ-10 | Exact claims need closed constraints; strict ones and distributions under every scheduler are `unsupported`; only probabilistic claims use digital clocks | The route admission table; regions decide the rest; EN-1 also takes temporal claims on request |
| ADR-026 TD-1, TD-6 | Every claim over a time-locked state is vacuous | Temporal claims only; probabilistic items count the run (FSpec FR-416) |
| ADR-028 TA-1, TA-3, TA-4 | A timed claim is read on the digital route when closed | The route admission table |
| ADR-028 CE-7 | The product construction is shared with EN-1 | RL-1 and RL-2 |
| ADR-028 SP-2 | EN-5 reuses `model_check`'s product, monitor translations and decomposition for every subject | For a timed subject, RL-1 and RL-2 |
| ADR-026 SD-4 | A bounded-delay state where no identity races is `NotStochastic` | A time-lock |
| FSL FR-921 | The checker shares the concrete run and the key type only | RL-7 |
| ADR-028 FS-1 to FS-9 and §13a, over a timed subject | Fairness sets decided on the integer-time product | The region route |
| FSL FR-196 Description | EN-5 reuses `model_check`'s product, monitors and decompositions | The concrete run is shared; EN-5's abstraction and products are its own |
| FSL FR-243 Description | Only a probabilistic claim takes the digital-clock route | A temporal claim takes it on request |
| FSL FR-204, FR-877, FR-924, FR-254 | Their own route and time-lock statements | FSpec FR-416, FSpec FR-421 and this table |

## Consequences

- Items move from a digital-clock verdict to the region route, and settle
  `Incomplete` until RL-3 is built: claims over subjects with some delays given
  and others not under a claim form the route does not build, forms read from a later position, unweighted fractions over a
  time window, and, in class `free`, claims over subjects with a time-lock
  other than the maximum argument E covers.
- Capability change: a mixed subject, and any claim with a fairness set over a
  timed subject, no longer takes a digital-clock verdict. The criteria stated
  over mixed races are decided on the region route by class rows (Argument M);
  a mixed claim with a fairness set stays `Incomplete`.
- Digital admission in class `free` needs a test over the dense runs that no
  reachable state is time-locked, except for the maximum argument E covers.
  Where none is, a scheduler that diverges with probability 1 exists from every
  reachable state: over the finitely many regions each state has a finite path
  that lets a unit of time pass, taken with probability bounded below, and
  following such paths does so infinitely often almost surely (argument below).
- The sampler reads a time-locked sample (FSL FR-254).

## References

- ADR-026, ADR-028, ADR-029.
- T. A. Henzinger, Z. Manna and A. Pnueli, "What good are digital clocks?",
  1992. Its statements were not available to check; no row rests on it.
- R. Alur and D. Dill, "A theory of timed automata", 1994.
- M. Kwiatkowska, G. Norman, R. Segala and J. Sproston, "Automatic
  verification of real-time systems with discrete probability distributions",
  Theoretical Computer Science 282, 2002.

---
id: ADR-028
title: "Exact probabilistic checking: the native engine EN-5"
type: ADR
relationships:
  - target: ix://agent-ix/filament-spec-language/ADR-038
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-014
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-016
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-024
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-101
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: relates_to
  - target: ix://agent-ix/filament-specification/FR-090
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-142
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-181
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-241
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-243
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-290
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-331
    type: depends_on
---
# ADR-028: Exact probabilistic checking: the native engine EN-5

## Context

ADR-024 makes a model probabilistic with random parameters (PM-1) and a
workload (PM-2). Under a workload `W` the model is a discrete-time Markov
chain (DTMC); with the workload left out it is a Markov decision process
(MDP) whose scheduler picks the scheduled identity at each step. ADR-024's
statistical engine EN-4 samples the chain and settles `measured` (SV-1),
never a proof. ADR-024 leaves three things to an exact backend:

- **`under every scheduler`** (PM-8), which sampling cannot settle: scheduler
  sampling gives lower bounds on the maximum only (Legay and Sedwards).
- **The `exact` evidence kind** (SV-9). A request item names `statistical` or
  `exact` evidence; an exact backend settles `proved` or `refuted`,
  `closed-scope`, under a `ProofBasis` member its own record defines, and
  negotiation never substitutes one kind for the other.
- **Forms with weak sampling guarantees.** Thresholds close to the true value
  settle "measured: undecided"; rare-event targets near `10⁻⁹` need on the
  order of `10⁹` samples under SPRT and `10¹⁸` under Okamoto; long-run
  fractions carry `Asymptotic` coverage only (ST-7).

ADR-026 adds timed subjects. Its RU-5 and SS-7 route `exact` evidence over a
timed subject to EN-5, which reads it as a probabilistic timed automaton (PTA),
through digital clocks where ADR-038's route admission table admits the claim
and through clock regions otherwise. An operation with no `delay` declaration
has a free, nondeterministic delay (ADR-026 SD-1), which the claim's scheduler
resolves (§13). A `uniform`, `uniform[a, b]` or `exponential` delay settles
`unsupported` and is measured by EN-4.

What EN-5 builds on:

- **EN-1's product.** ADR-018 EN-1 explores the product of the subject's
  state graph with a deterministic monitor for every bounded and safety form
  (SM-6), retains every product edge, and decomposes the retained graph into
  strongly connected components.
- **Step probabilities.** ADR-024 PM-3 gives every transition its exact
  rational step probability under a workload, and PM-6 states that the
  support graph of the chain is ADR-018's state graph.
- **The verdict vocabulary.** ADR-018 V-1 to V-8, `ProofBasis` on
  `TerminalValue::Proved`, and the FR-331 values `proved` and `refuted` with
  the FR-243 bases `closed-scope` and `decisive-counterexample`.
- **Certified proofs.** ADR-026 CF-1 to CF-6 give EN-6 zone certificates that
  leave S6c over E11 and settle only after a layer-6 checker accepts them;
  EN-5 follows the same path.

"FSpec FR-nnn" names a filament-specification requirement; a bare FR id is an FSL
requirement. Item ids `SP-`, `PR-`, `SCH-`, `XF-`, `AR-`, `FH-`, `UR-`, `LR-`,
`FS-`, `XV-`, `WS-`, `CE-`, `LM-`, `TA-`, `RX-`, `DS-`, `QS-` and `RU-` are local to this
record. Other artifacts cite them as `ADR-028 CE-3`. Items of other records
are cited as `ADR-024 PM-8`.

## Decision

### 1. Scope, placement and evidence

| ID | Rule |
| --- | --- |
| SP-1 | **Engine EN-5.** EN-5 computes, over the full finite subject, the exact value or a sound interval of a probabilistic claim's quantity: a probability, a conditional probability, the expectation of a fraction, a long-run fraction or an expected reward. It decides the claim from that value, under a workload or over every scheduler, and every verdict carries evidence a checker verifies in exact rationals with no engine present: a certificate for a proof (§11), a witness for a refutation (§10). |
| SP-2 | **Placement.** EN-5 lives in FSL layer A, crate `fsl-analyze`, module `exact_probabilistic`, beside `model_check` and `statistical`, above the qualified core (ADR-029 CB-3), and runs in ADR-018's stage S6c over E10. For an untimed subject it reuses `model_check`'s product `TransitionSystem`, its monitor translations, its edge retention and its SCC decomposition; for a timed subject it shares the concrete run only and builds its own abstraction, monitors, product and decompositions (ADR-038 RL-1, RL-2). It reads FR-120's `ModelSystem` from layer 5, `fsl-eval`. It reads enabledness, and for an untimed subject the monitor translation, from `fsl-eval` (ADR-018 LA-5), so its checker rebuilds the product with no `fsl-analyze` code. Its verdict types (`ExactOutcome`, `ProductKey`, the certificate and witness types), its witness replay arm, its certificate checker and its settlement map live in layer 6, `fsl-replay`, beside `replay_model_trace` (§10, §11), as does every type CG reads. CG keeps the Kani C-09 map (ADR-013 C-09, ADR-011 T-13). FSL owns settlement only for its native engines, and that settlement lives in `fsl-replay`. Every EN-5 proof carries a certificate that the in-core checker checks (CE-4), so the rule that a proof whose engine has no core certificate checker settles `proved` labelled `uncertified` does not arise for EN-5. |
| SP-3 | **Evidence kind `exact`.** EN-5's provider manifest advertises (`probabilistic-satisfaction`, evidence `exact`) (ADR-024 SV-9). Routing by evidence kind is FSpec FR-290's negotiation rule, which FSL does not restate. One claim may be requested with either kind; the two results are separate items with separate terminal records. |
| SP-4 | **Confidence parameters.** ADR-024 PF-10's `α`, `β` and `ι` are for statistical evidence only (ADR-024 RU-6, RU-2 here). When a claim states them they stay part of its obligation identity; EN-5 decides the claim's bound itself, which entails every stated confidence, so it reads none of them. A claim that states none is exact-only: statistical checking refuses it at negotiation (`MissingConfidence`, ADR-024 SV-5), and EN-5 checks it. |
| SP-5 | **Proof from the engine's evidence.** An EN-5 `proved` leaves S6c with its certificate over ADR-018's E11, as a refutation leaves with its counterexample, and settles only after the layer-6 checker accepts the certificate (CE-5), as ADR-026 CF-4 states for EN-6. An EN-5 `refuted` settles only after its witness replays (WS-5). |
| SP-6 | **Arithmetic.** Every number on the verdict path is an exact rational or a dyadic interval held in integer arithmetic (§5). A result that has no certificate the checker accepts is never admitted. |

### 2. The probabilistic product

| ID | Rule |
| --- | --- |
| PR-1 | **Actions.** At a model state `s`, the actions are the enabled scheduled identities (ADR-024 PM-2): (operation, receiver, non-random argument vector) whose effective precondition holds at `s` and that have at least one post-state for some drawn random vector. An action `a` has the **draw distribution** `D(s, a)`: each random argument vector `r` in the product of its parameters' supports with probability the product of their PM-1 probabilities. Preconditions read no random parameter (PM-1), so the action set is decided before any draw. |
| PR-2 | **The MDP.** A drawn vector `r` of action `a` at `s` leads to the post-states FR-120 gives for `(a, r)`. When there is exactly one, the edge `s → s'` carries probability `D(s, a)(r)`, summed over the vectors that lead to `s'`. When there are several, the choice among them is part of the scheduler's choice (SCH-2). When there are none, the draw loses mass, and the subject settles `unsupported`, `NotMarkov{state, transition, post_states}` (ADR-024 PM-3). The MDP's support graph is ADR-018's state graph (ADR-024 PM-6). |
| PR-3 | **The DTMC under a workload.** Under `W`, each action is chosen with ADR-024 PM-2's probability, so each edge carries PM-3's step probability. Several post-states for one drawn vector settle `NotMarkov` under a workload, as PM-3 states. |
| PR-4 | **The product with a monitor.** For a form whose event is a bounded formula or a comparison of a bounded measure (ADR-024 PF-1, PF-2), EN-5 forms the product of the MDP or DTMC with ADR-018 SM-6's deterministic finite monitor for the formula, read at each model position (ADR-018 SM-3), with EN-1's closure for bounded formulas and FR-407's bounded measure stutter semantics at terminal states. A bounded measure retains its activation, complete horizon/control phase and steps or exact reward accumulated since activation. FR-196's closed canonical representation uses one tagged above-bound amount for every finite amount above c, retains exact equality for strict/non-strict comparisons, and distinguishes censoring from finite overflow. Weighted fractions retain both exact sums through completion; finite horizon and finite supports make their state space finite without truncation. For this bounded, non-reset product, the canonical key has the original eight members: the claim's `over` binding, the `on each` instance and its `"waiting"`/`"active"` activation phase, model, monitor, accumulator and the actual SCH-2 pending scheduled identity/drawn vector, each with real absence when absent (FR-196). Only a reset process over multiple canonical initial roots appends the ninth `root` member; single-root and no-reset keys keep the original eight-member bytes. Local monitor indices are storage only; formula identity uses FR-338's canonical structural AutomatonStateKey. The product edge carries the model edge's action, draw and probability. |
| PR-5 | **Decided states.** The monitor of a bounded formula counts positions to its horizon `h` (ADR-014 TR-4), so every product path reaches an accepting or a rejecting monitor state within `h + 1` positions, which EN-5 keeps as absorbing **decided** states. The product restricted to undecided states is acyclic. |
| PR-6 | **Products for unbounded forms.** An unbounded form (XF-4, XF-5, XF-6) needs no monitor: its state predicates label model states and its reward labels edges. Its product is the MDP or DTMC itself, once per `over` binding, with the target or the long-run predicate as labels. |

### 3. Every scheduler

| ID | Rule |
| --- | --- |
| SCH-1 | **Meaning.** `under every scheduler` (ADR-024 PM-8) quantifies over every scheduler of PR-2's MDP: any function from the finite history of states and actions to a distribution over the enabled actions, history-dependent and randomized. `probability >= θ [E]` holds when the **minimum** over schedulers of `Pr[s0, σ](E)` is at least `θ`, and `probability <= θ [E]` when the **maximum** is at most `θ`, for every initial state `s0` and every `over` binding (ADR-024 PM-4). Each other form reads its quantity's minimum or maximum the same way. The workload plays no part, and a scheduler may schedule any enabled action, including one a workload would weight low. |
| SCH-2 | **Residual nondeterminism.** When one drawn vector of an action has several post-states, the scheduler picks one after the draw, knowing the drawn vector, as in a standard MDP (RU-4). The MDP models this choice as an intermediate state `(s, a, r)` with one action per post-state, each with probability 1. Intermediate states are not positions: a monitor reads only model states (ADR-018 SM-3). |
| SCH-3 | **Memoryless deterministic schedulers suffice on the product.** On a finite MDP, the minimum and the maximum of a reachability probability, of a finite-horizon expected reward, of an expected reward to a target, and of a long-run average reward are attained by a scheduler that picks one action per state, ignoring history (Puterman; Baier and Katoen). Every form of §4 reduces to one of these on PR-4's product, whose monitor state and accumulator are exactly the finite memory the form needs on the model. EN-5 therefore computes over memoryless deterministic schedulers on an unrestricted product. **Amended for TS-5 observation admissibility:** §13a defines infimum/supremum and finite-wait components; an extremum need not be attained, and an exact-rational randomized admissible witness may be required even without an authored fairness set. |
| SCH-4 | **Fairness.** An every-scheduler claim with no fairness set ranges over every scheduler, including one that starves an enabled action. One that states a fairness set ranges over the fair schedulers of §3a (RU-3). A claim under a workload carries no fairness set: the workload is fair with probability 1 (ADR-024 PM-7). |
| SCH-5 | **Under a workload.** Where no free delay/TS-5 observation choices remain (TA-1a and §13a otherwise apply), under `W` the scheduler is PM-2's memoryless randomized scheduler, the product is a DTMC, and its value is one number per initial state and binding. |

### 3a. Fair schedulers

A randomized protocol terminates only against an adversary that eventually
lets every process move; against every scheduler, one that starves a process
forever makes termination fail for a reason the environment excludes. A
fairness set states that premise, and the claim is decided over the
schedulers that meet it with probability 1 (Baier and Kwiatkowska).

| ID | Rule |
| --- | --- |
| FS-1 | **Fairness set.** A claim `under every scheduler` may state a fairness set of ADR-018 weak and ADR-019 strong constraints, `whole` or `each`, over the model's operations, with ADR-018 FA-1's granularity. The set is part of the claim and of its obligation identity (ADR-013 O-09). A constraint is enabled at a model state when one of its scheduled identities is an action there (PR-1), and taken by a step whose scheduled identity belongs to it. Intermediate states (SCH-2), the terminal stutter step and, over a timed subject, delay moves (§13) belong to no constraint and enable none. |
| FS-2 | **Fair schedulers.** A scheduler `σ` is fair for the set `F` from `s0` when the behaviours that satisfy every constraint of `F` have probability 1 under `Pr[s0, σ]`. With a fairness set, SCH-1's minimum and maximum read as the infimum and supremum over fair schedulers, for every initial state and binding. A fair scheduler always exists: the uniform scheduler over the enabled actions is fair with probability 1 (ADR-024 PM-7). |
| FS-3 | **Fair end components.** An end component `(C, A)` of the product, a strongly connected set of states `C` with actions `A` that never leave it, is **fair** for `F` when, for each strong constraint enabled at some state of `C`, `A` holds an action of it, and for each weak constraint enabled at every state of `C`, `A` holds an action of it. A scheduler that stays in a fair end component and takes every action of `A` with positive probability is fair with probability 1; and under a fair scheduler, the states and actions a behaviour takes infinitely often form a fair end component with probability 1 (de Alfaro; Baier and Kwiatkowska). |
| FS-4 | **Computing them.** EN-5 computes the maximal fair end components by refinement: decompose the product into MECs (UR-2); in each, drop the component when a weak constraint is enabled at every state and no action of it is in `A`, and remove the states where a strong constraint is enabled when no action of it is in `A`; decompose what remains into MECs again; repeat until no component changes. Each round removes at least one state or ends, so the cost is `O(|F| · |S| · |E|)` beside MEC decomposition. |
| FS-5 | **Bounded forms.** For XF-1 to XF-3, the infimum and supremum over fair schedulers equal the minimum and maximum over every scheduler: a scheduler's choices up to the horizon extend past it by the uniform scheduler, which is fair (FS-2), and a bounded event reads nothing past its horizon. EN-5 decides them by §6 and records the fairness set in the result. |
| FS-6 | **Reachability.** The supremum over fair schedulers of `Pr(eventually holds(B))` equals the maximum over every scheduler; it is attained by UR-7's scheduler at states of positive value and the uniform choice at every other state. For the infimum, let `U` be the union of the fair end components of the product restricted to states where `B` does not hold; then the infimum is `1 − max Pr(not B until U)`, the maximum over every scheduler (Baier and Kwiatkowska), which §7 computes. It is attained by UR-7's scheduler for that maximum at states of positive value, the uniform choice over each fair end component's actions in `U`, and the uniform choice at every other state. `holds(A) until holds(B)` reads `U` over states where `A` holds and `B` does not, and counts reaching a state where neither holds as missing `B`. `always holds(P)` reads as `1 − Pr(eventually holds(not P))`, minimum and maximum exchanged (XF-4). A fair reachability result is exact when every value fits `max_rational_bits`; when an exact fair value exceeds it, EN-5 rounds the exact values outward to dyadic bounds at `max_precision_bits` (FSL FR-1041), so UR-4's rule that a solve past the budget keeps none of its values applies only with no fairness set. The exact fair values decide the verdict. When they meet the bound and those bounds at the initial state lie on the claim's side of the threshold, an end point equal to it included, EN-5 settles `ValueBounds` with a `Lower` and an `Upper` certificate (a rejected document and a partial product's `Lower` proof settle as FSL FR-1042 states). When they meet the bound but those bounds do not lie on the claim's side, it settles `Incomplete(PrecisionBudget{lower, upper})` with those bounds and no certificate; `max_precision_bits` is already their precision. A bound they fail settles `refuted` with FS-9's fair witness, which replays under the request's limits; a witness or document whose rationals exceed those limits settles `Incomplete(LimitReached{…})`. On a partial product the solved values are a lower completion, not the fair value: they settle only FSL FR-1042's partial `Lower` proof and otherwise stop at the exploration limit. |
| FS-7 | **Expected rewards.** For XF-5's minimum, fairness changes no value: a scheduler that reaches `B` with probability 1 reaches it in finite time and continues fairly after it. For the maximum, the value is `+∞` at a state where the infimum over fair schedulers of reaching `B` is below 1 (FS-6), and at a state that reaches, among states where that infimum is 1, an end component holding an action of positive reward, since a fair scheduler may stay in it for any finite time; elsewhere EN-5 collapses the zero-reward end components and runs UR-5. |
| FS-8 | **Long-run fractions.** Under a fair scheduler a behaviour ends in a fair end component with probability 1 (FS-3). EN-5 decomposes the product into maximal fair end components and gives each component `C` LR-2's optimum over its actions: a fair scheduler approaches it by taking the actions the optimum leaves out with vanishing frequency, so the value is an infimum or supremum that need not be attained. LR-3 combines the component values with every end component that holds no fair end component collapsed as in UR-2, so no scheduler in the range stays outside the fair end components. |
| FS-9 | **Evidence.** A certificate's objective names the fairness set, and the checker recomputes the maximal fair end components by FS-4's refinement with its own graph code, as it recomputes `Prob0` and `Prob1` (CE-2); a certificate carries no qualitative sets. A witness scheduler for a claim with a fairness set is memoryless and randomized on the product: each entry may give a distribution over identities with exact rational probabilities (WS-1). Replay checks that the witness is fair: every bottom strongly connected component of the chain it induces on the evidence's states meets FS-3's condition. For a long-run refutation, where the infimum need not be attained, EN-5 mixes the actions the optimum leaves out with probability `2^-k`, raising `k` until the induced chain's exact value is past the threshold, and the evidence is that chain's `LongRun` certificate (CE-3). |

The first closed bounded-fair proof document is FR-201's
`bounded-fair-eventual/v1`: origin-activated event-position eventual state
predicates, finite horizon, Every minimum/AtLeast or maximum/AtMost and a
nonempty checked operation-fairness set. FS-5 justifies reusing the ordinary
bounded operator and remaining-horizon ranking; FS-9's fair-end-component
reconstruction applies to forms whose value needs it, not this finite-prefix
proof. No witness policy or new no-fair-continuation verdict is needed.
The certificate retains exact weak/strong whole/each constraints through
FSpec FR-322-AC-293's closed structural operation target. They remain part
of checked claim identity and objective, not an added product-key component.
The existing checked monitor-context constructor remains authoritative.
Unfair documents and their bytes are unchanged. TC-1406 specifies the
independent reconstruction, mutation and bounded resource checks.

### 4. The forms EN-5 decides

EN-5 decides every ADR-024 form with exact evidence, under a workload and
over every scheduler, and three unbounded forms that exact evidence alone
checks.

| ID | Rule |
| --- | --- |
| XF-1 | **Probability bounds and quantiles (ADR-024 PF-3, PF-4).** The event is decided on a finite window, so the value is a finite-horizon reachability probability of the rejecting or accepting decided states on PR-4's product (§6). |
| XF-2 | **Quantile thresholds over every scheduler.** A quantile claim reads a probability conditioned on activation (PF-4). `quantile q of M <= c` holds over every scheduler exactly when `min over σ of E[σ](X) >= 0`, with `X = [activated] · ([M <= c] − q)`, a finite-horizon terminal reward: for a scheduler with `Pr(activated) > 0`, `E(X) >= 0` is `Pr(M <= c | activated) >= q`, and a scheduler that never activates contributes 0. `quantile q of M >= c` holds exactly when `Pr(M < c | activated) < q` under every scheduler with `Pr(activated) > 0`, a strict bound (ADR-024 PF-4). EN-5 computes `v = max over σ of E[σ](Y)`, `Y = [activated] · ([M < c] − q)`: the claim fails when `v > 0` and holds when `v < 0`; when `v = 0`, EN-5 keeps at each product state only the actions that attain `v` and computes the maximum probability of activation, and the claim fails when it is positive, since a scheduler then meets equality while activating, and holds when it is 0. With `M` equal to 1 or 3 with probability 1/2 each, `q = 1/2` and `c = 3`, `v = 0` is attained with activation probability 1, so the false claim is refuted. Under a workload EN-5 computes the conditional probability directly as the ratio of two finite-horizon probabilities. |
| XF-3 | **Mean of a fraction (PF-5).** Unweighted, the expectation of `fraction holds(P) over [0, h]` is `1/(h + 1)` times the expected number of positions in `[0, h]` where `P` holds, a finite-horizon expected reward with reward 1 at each such position. Weighted by `R`, the fraction is a ratio of two sums, so the product accumulates both sums (PR-4) and the value is a finite-horizon expected terminal reward. |
| XF-4 | **Unbounded reachability.** Under the infinite-trace profile, `probability >= θ` or `<= θ` over `[eventually holds(P)]`, `[holds(A) until holds(B)]` or `[always holds(P)]`, with `P`, `A` and `B` state predicates and `0 < θ < 1`. `always holds(P)` reads as `1 − Pr(eventually holds(not P))`, with minimum and maximum exchanged. The form is decided by §7. |
| XF-5 | **Expected reward to a target.** `expected accumulate R until holds(B) <= c` or `>= c`, for a reward `R` (ADR-024 PM-5) and a threshold `c` of the expectation's type, from position 0: an exact rational for an integer reward, a quantity of `R`'s dimension for a quantity reward. On a behaviour that reaches `B`, the value is `R` summed over the steps up to the first position where `B` holds; under a scheduler whose probability of reaching `B` is below 1, the expectation is `+∞`, so a `<= c` bound fails and a `>= c` bound holds there. Over a timed subject, `expected elapsed until holds(B)` reads the time stamp of that position (ADR-026 SS-1). The form is decided by §7, with exact evidence only (XF-7, RU-1): only the exact engine detects the `+∞` cases. |
| XF-6 | **Long-run fractions (PF-6).** `long-run fraction holds(P)`, unweighted or weighted by `R`, decided by bottom components (§8). With exact evidence the result is a proof or a refutation, not ADR-024 ST-7's `Asymptotic` measurement. |
| XF-7 | **Exact evidence only.** XF-4 and XF-5, and every form `under every scheduler`, have no finite-window sample or no sampling route, so they are checked with exact evidence; an item that names `statistical` evidence for one settles `unsupported`, `ExactOnlyForm` (or `EveryScheduler`), at negotiation (ADR-024 SV-5). |
| XF-8 | **Thresholds and units.** Thresholds stay strictly between 0 and 1 for probabilities and fractions, and qualitative claims stay ADR-018 claims (ADR-024 PF-8). A threshold of a reward or time has the reward's dimension and converts by FSpec FR-142 (ADR-024 PF-7). For a `>= θ` bound the value meets the claim when it is at least `θ`, and for `<= θ` when it is at most `θ`: equality meets a non-strict bound. The `>=` quantile form reduces to a strict bound (XF-2), which equality does not meet. |

### 5. Exact arithmetic

| ID | Rule |
| --- | --- |
| AR-1 | **Exact rationals.** Probabilities, weights, rewards, thresholds and values are rationals held as pairs of arbitrary-precision integers in lowest terms. ADR-024's PM-1 and PM-2 probabilities are exact rationals by construction. |
| AR-2 | **Dyadic intervals.** Iterative methods hold each value as an interval `[l, u]` of dyadic rationals `m · 2^-p`, `m` an arbitrary-precision integer and `p` the working precision. Every operation rounds `l` down and `u` up by integer floor and ceiling division, so the interval always contains the true value of the operation on its inputs. This bounds the bit length of every value by `p` and contains the growth of exact rationals, whose denominators grow with every step. |
| AR-3 | **No floating point.** No IEEE-754 value and no hardware rounding mode enters the verdict path. Results are identical on every platform and every build, and the decision is a function of the subject, the claim and the limits alone, as ADR-018 §3 states for EN-1. |
| AR-4 | **Certified output.** EN-5 emits a value only with a certificate that it has first checked with the checker of §11. A candidate the check rejects is not emitted; EN-5 raises precision or moves to its exact method, and a run that runs out of budget settles V-7 (LM-2). |

### 6. Finite-horizon forms: exact backward induction

| ID | Rule |
| --- | --- |
| FH-1 | **Method.** On PR-4's product, undecided states form a DAG layered by position (PR-5). EN-5 computes each state's value in reverse topological order: a decided state has its terminal value (1 or 0 for an event, the terminal reward of XF-2 or XF-3); an undecided state's value is the probability-weighted sum over its successors, under a workload, or the minimum or maximum over its actions of that sum, over every scheduler. The value at the initial product state is exact. There is no convergence question and no iteration count. |
| FH-2 | **Order of precision.** EN-5 first runs FH-1 in exact rationals. When a value's bit length passes `max_rational_bits` (LM-1), it reruns FH-1 over dyadic intervals at `precision_bits`; each layer adds at most one rounding unit to each end, so after `h + 1` layers the interval width is at most `2 (h + 1) · 2^-p`. When the interval still contains the threshold, EN-5 doubles `p` up to `max_precision_bits`. An interval that straddles the threshold at the budget settles V-7, `PrecisionBudget{lower, upper}`. |
| FH-3 | **Cost.** One pass visits each product edge once: `O(|E|)` arithmetic operations, `|E|` the product's edges, which grows with the horizon because the monitor counts positions. In exact rationals the bit length of a value grows linearly in the depth; over dyadic intervals each operation costs `O(p)`-bit integer arithmetic. |
| FH-4 | **Witness scheduler.** Over every scheduler, the action attaining the minimum or maximum at each product state, ties broken by canonical transition order (ADR-018 §3, Determinism), is the memoryless deterministic witness scheduler of §10. |

### 7. Unbounded reachability and expected rewards

| ID | Rule |
| --- | --- |
| UR-1 | **Qualitative precomputation.** EN-5 first computes, by graph algorithms alone, the states whose value is 0 or 1: `Prob0` and `Prob1` under a workload; `Prob0A`, `Prob0E`, `Prob1A` and `Prob1E` over every scheduler (de Alfaro; Baier and Katoen §10.6). Values at these states are exact without arithmetic, and the remaining states have values strictly between 0 and 1. |
| UR-2 | **End components.** Over every scheduler, EN-5 decomposes the MDP into maximal end components (MECs). For a maximum it collapses each MEC with no target state into one state, keeping the actions that leave it; for a minimum, `Prob0E` already holds the states that can stay away from the target forever. On the resulting MDP the reachability operator has a unique fixed point, so iteration from both ends converges to the value (Haddad and Monmege; Baier, Klein, Leuschner, Parker and Wunderlich). |
| UR-3 | **Interval iteration.** EN-5 iterates the Bellman operator from 0 and from 1 at once, over dyadic intervals with outward rounding (AR-2): the lower sequence rises and the upper sequence falls, and each iterate of each is a valid lower or upper certificate (CE-3). With no fairness set, it runs only after UR-4's exact solve passes `max_rational_bits` (LM-1), starting at `precision_bits`, and stops when the interval at every initial product state lies on one side of the threshold. Plain value iteration with a convergence threshold has no stopping guarantee and is never run. |
| UR-4 | **Exact policy iteration.** On unrestricted products (the derived timed case uses §13a), after UR-1 and UR-2, EN-5 first runs policy iteration in exact rationals: it fixes a memoryless deterministic scheduler, evaluates it by an exact sparse linear solve (fraction-free elimination, Bareiss), improves it action by action, and stops at a scheduler no action improves. The value is exact, so a value equal to the threshold is decided, which no interval method decides. Under a workload it is one exact linear solve. A solve whose values all stay within `max_rational_bits` (LM-1) decides the claim. With no fairness set, a solve that computes a value past `max_rational_bits` keeps none: UR-3's iteration runs at `precision_bits` and, while the interval after `max_iterations` sweeps still contains the threshold, reruns at doubled precision up to `max_precision_bits`; a `ValueBounds` proof comes only from its iterates, and an interval that still contains the threshold there settles V-7, `PrecisionBudget` (LM-2). An objective with no interval certificate settles as FR-201 states. |
| UR-5 | **Expected rewards.** On unrestricted products (TS-5 observation-admissible timed objectives instead use §13a), for XF-5, the qualitative step finds the states that reach `B` with probability 1 under every scheduler (for a maximum) or under some scheduler (for a minimum); elsewhere the value is `+∞`, decided by the graph alone. On the rest, end components of zero reward are collapsed as in UR-2 and exact policy iteration runs first, as in UR-4. When that solve passes `max_rational_bits`, interval iteration runs as in UR-3 from an upper starting vector that EN-5 obtains as in sound value iteration (Quatmann and Katoen). |
| UR-6 | **Cost.** Qualitative precomputation is linear in the product for a DTMC and `O(|S| · |E|)` for an MDP; MEC decomposition is `O(|S| · |E|)`. Each interval sweep costs `O(|E|)` operations at `p` bits; the number of sweeps depends on how fast the model mixes, and `max_iterations` bounds it. Each policy evaluation costs a sparse elimination whose integers stay within the Hadamard bound, polynomial in the states and the bit length of the step probabilities; policy iteration ends after finitely many improvements, exponentially many in the worst case (Fearnley) and few in practice, and `max_policy_iterations` bounds them. |
| UR-7 | **Canonical result.** On unrestricted products (the admissible threshold witnesses of §13a are checked instead for TS-5), the witness scheduler is the final policy of UR-4 or, from interval iteration, the action that attains the bound at each state in the final upper (for a maximum) or lower (for a minimum) iterate, ties broken by canonical transition order. For a maximum, the policy is chosen on UR-2's collapsed MDP and expanded on the product: at each collapsed MEC, the chosen leaving action at the MEC state that owns it, and at every other state of the MEC the first action, in canonical order, on a shortest path inside the MEC to that state. An action that stays inside a MEC attains the same iterate value as the leaving action, so choosing per state would let the induced chain stay in the MEC forever; the expansion leaves it and attains the maximum. |

### 8. Long-run fractions

| ID | Rule |
| --- | --- |
| LR-1 | **Directional quantity and components.** FSpec FR-407 defines lower bounds by expected pathwise liminf and upper bounds by expected pathwise limsup; over every admitted history-dependent randomized scheduler the extrema are infimum and supremum, respectively. No history is discarded for nonconvergence. Under a workload EN-5 decomposes the finite chain into BSCCs; over every scheduler it decomposes the finite admitted product into MECs. An optimizing stationary chain has a constant limiting ratio in each bottom component. This does not assert that every history-dependent scheduler has a convergent ratio. |
| LR-2 | **Value per component.** In a BSCC `C`, the long-run fraction is `π_C(R · [P]) / π_C(R)`, `π_C` the unique stationary distribution of `C`, found by an exact linear solve; unweighted, `R = 1`. The weighted form is kept over every scheduler (RU-5): time-weighted availability over a timed subject weights by delay (ADR-026 SS-1). In a MEC `C`, the optimal fraction over schedulers that stay in `C` is a ratio of mean payoffs; EN-5 finds it by Dinkelbach's parametric method, each round solving a mean-payoff problem for the reward `R · ([P] − ρ)` by exact policy iteration, and stopping at the `ρ` where the optimal gain is 0. |
| LR-3 | **Combination.** The claim's value is the expected component value reached: under a workload, `Σ_C Pr(reach C) · ρ_C`; over every scheduler, the minimum or maximum over schedulers of that sum, an expected terminal reward on the MDP with `ρ_C` at each component (de Alfaro). Both are §7 problems. |
| LR-4 | **Zero weight.** A bottom component in which every weight under `R` is 0 has no weighted ratio, because its stationary weight is 0. It takes its unweighted fraction, the stationary mass of the states where `P` holds, and is certified by the unweighted gain–bias pair; the checker derives that the component has zero weight from the checked rewards and verifies the unweighted equations (FR-199, FR-201). No item settles `unsupported` for it. |
| LR-5 | **Relation to EN-4.** ADR-024 ST-7 measures the same quantity by regeneration with `Asymptotic` coverage. With exact evidence the item settles `proved` or `refuted`, and `coverage` does not apply. |

For a free-delay timed long-run fraction, the finite numerical method above
requires a proved duration-preserving projection; digital edge count or an
arbitrary region representative is not elapsed time. The staged reset-position
construction is defined by
[FR-204](../functional/FR-204-check-probabilistic-timed-automata-through-digital-clocks.md)
and [FR-196](../functional/FR-196-build-the-probabilistic-product.md), with its
bound and causal history-realization proof in
[ADR-038](ADR-038-one-timed-run-layer-and-route-admission.md). Its transported
gain remains the dimensionless ratio; the centered gain of the actual elapsed
reward is zero, as
[FR-920](../functional/FR-920-emit-a-timed-product-probability-certificate.md)
states. Its checker is independent, and its transient quotient is ranked
separately from its recurrent ratio components. SCH-3's stationary policy is
the finite closure-product policy here; the feasible dense realization may
be history dependent when its selected endpoint is open. This construction does not
prove the unrestricted dense stochastic ratio reduction or narrow SCH-1.

### 9. Verdicts

An exact result is a proof or a refutation. It settles with ADR-018's verdict
kinds and its own `ProofBasis` members, never with ADR-024's `measured`.

| ID | Rule |
| --- | --- |
| XV-1 | **`ProofBasis` members.** `ExactValue{value, reductions}` for a value computed exactly (FH-1 in exact rationals, UR-4, LR-2), and `ValueBounds{lower, upper, method, reductions}` for a sound interval that lies on the claim's side of the threshold (FH-2, UR-3), with `method` one of `BackwardInduction{precision_bits}` and `IntervalIteration{precision_bits, sweeps}`. `reductions` is ADR-021 RV-1's list of applied reductions, empty when none applies. The basis states the least favourable (initial state, binding) pair; the result keeps one entry per pair with its value or interval and, over every scheduler, whether it is a minimum or a maximum. `TerminalValue::category` maps both members to success, and both count as proof evidence. |
| XV-2 | **Distinct from `measured`.** An EN-5 result carries FR-242 truth and an FR-243 basis, as every proof and refutation does, and no ADR-024 SV-10 `measured` value. An EN-4 result carries `measured` and no truth. The evidence kind the request named decides which record an item gets, and no reader can take one for the other. |
| XV-3 | **Refutation.** A refutation carries a `ProbabilisticCounterexample` (§10) that replays before the item settles: `refuted`, `decisive-counterexample`, `TerminalValue::Refuted`. |
| XV-4 | **New causes.** `IncompleteCause::PrecisionBudget{lower, upper}`, the interval at the budget (V-7). `InconclusiveCause::CertificateRejected`, ADR-026 CF-4's cause, for a proof certificate the checker rejects (V-6). V-8 `Unsupported` causes: `DelayDistribution` for a continuous delay (§13). ADR-024's `NotMarkov` (PR-2, PR-3) and ADR-018's `UndecidedSuccessor`, `NoInitialState`, `ReplayParity` and `ReplayRefused` keep their meaning. |
| XV-5 | **Evidence on a partial product.** A lower certificate (CE-3) and a path set (WS-3) read only the states they name and those states' successors, and an unexplored successor counts as value 0, which keeps a lower bound sound. So evidence of that kind found before a limit stops exploration settles the item: a refutation of a `<= θ` bound or a proof of a `>= θ` bound, as ADR-022 GV-1 lets a witness settle a run that a limit later stopped. Every other verdict needs the complete product. |

**XV-6 Verdict table.**

| Outcome | ADR-018 kind | FR-331 value | FR-243 basis | `TerminalValue` | O-16 category | What the checker reads |
| --- | --- | --- | --- | --- | --- | --- |
| Exact value on the claim's side of the threshold, equality counting for a non-strict bound | V-1 style | `proved` | `closed-scope` | `Proved{basis: ExactValue{…}, certification: Certified}` | success | An exact certificate (CE-3) over the re-enumerated product |
| Sound interval on the claim's side | V-1 style | `proved` | `closed-scope` | `Proved{basis: ValueBounds{…}, certification: Certified}` | success | A lower or upper certificate (CE-3) |
| Bound fails over every scheduler | V-4 | `refuted` | `decisive-counterexample` | `Refuted` | violation | Witness scheduler and its path set or subsystem certificate (WS-3, WS-4) |
| Bound fails under a workload | V-4 | `refuted` | `decisive-counterexample` | `Refuted` | violation | Path set or subsystem certificate |
| Interval straddles the threshold at the budget | V-7 | `incomplete`, execution `resource-incomplete` | `unavailable` | `Incomplete(PrecisionBudget{lower, upper})` | incomplete | Nothing; the caller raises the budget and reruns |
| A run limit reached first | V-7 | as above | `unavailable` | `Incomplete(LimitReached{limit, value, setting})` naming the `ExactProbLimits` member | incomplete | Nothing |
| Certificate rejected; witness replay disagrees | V-6 | `inconclusive` | `unsettled` | `Inconclusive(CertificateRejected)`; `Inconclusive(ReplayParity)` | inconclusive | — |
| Continuous delay distribution with exact evidence, `NotMarkov` | V-8 | `unsupported` | `unavailable` | `Unsupported(cause)` | unsupported | Nothing |

| ID | Rule |
| --- | --- |
| XV-7 | **Scope.** A verdict holds for its subject (ADR-018 §1 Scope), its claim, the claim's workload or `every scheduler`, and every initial state and binding. The obligation identity binds all of them (ADR-013 O-09) and the confidence parameters the claim states (SP-4); the evidence kind is a request member and enters the item's request, not the claim. |
| XV-8 | **Undefined evaluation.** ADR-018 UE-1 to UE-6 apply. When an atom, a state predicate, a measure or a reward the claim reads evaluates undefined at a product state reached with positive probability (under the workload, or under some scheduler over every scheduler), the item settles `refuted`, XV-3, with cause `UndefinedEvaluation{where, cause}`, `where` the position of that state on the evidence path. A claim undefined on a behaviour of positive probability does not hold whatever its threshold, so no probability sum applies. The evidence is an `Undefined` path (WS-3): the canonical breadth-first path to the first such product state, every step of positive probability, with the witness scheduler's choices along it over every scheduler. An undefined position ranks like any other violation (ADR-018 UE-4). |

### 10. Counterexamples and the witness scheduler

| ID | Rule |
| --- | --- |
| WS-1 | **Witness scheduler.** `WitnessScheduler{entries}`: for each product state the evidence names, its key (PR-4) and its choice: a scheduled identity; after a draw with several post-states, the complete PostState ProductKey choice for the actual pending drawn vector (SCH-2), retaining CX-2 model-content binding; over a timed subject, FR-196's closed UnitDelay/EnterIdleDelay/IdleDelay/IdleObserve choices or actual identity/post-state choices (§13), and under a workload its WorkloadResolve or post-draw FreeDelays race choice (FR-204). It is memoryless and deterministic on an unrestricted product (SCH-3), or memoryless and randomized for a claim with a fairness set (FS-9) or TS-5 observation admissibility (§13a), and is defined on the evidence's states, including its checked admissibility continuation support. |
| WS-2 | **`ProbabilisticCounterexample`.** `{initial_state, binding, bound, scheduler, evidence}`: the index of the initial state in the subject and the `over` binding (ADR-018 CX-2), the claim's bound with its threshold, the witness scheduler (absent under a workload with no free delay), and the evidence. It travels in `WitnessEnvelope<ProbabilisticCounterexample>` with a new `ReplaySource::ProbabilisticWitness` arm, and the envelope's obligation identity binds the subject and claim. |
| WS-3 | **Path-set evidence.** A finite list of finite product paths from the initial state, each as ADR-018 CX-2's step content plus each step's drawn random vector, on which the event is false (for a `>= θ` bound) or true (for a `<= θ` bound), pairwise prefix-free so their cylinders are disjoint, whose exact path probabilities sum past the bound: above `1 − θ` for `>= θ`, above `θ` for `<= θ`. A path's probability is the product of its step probabilities under the workload (ADR-024 PM-3), or of its draw probabilities and the witness scheduler's choice probabilities. For a quantile claim the paths read FSpec FR-413's two masses: `V`, the violating paths' probability, and `N`, the not-activated paths' probability; the evidence refutes `quantile q of M <= c` when `V > (1 − q) · (1 − N)` and `quantile q of M >= c` when `V > 0` and `V >= q · (1 − N)`, since `1 − N` bounds the activation probability from above. EN-5 emits a path set when at most `max_witness_paths` paths reach the bound, most probable first. An undefined evaluation (XV-8) is one path ending at the undefined state, with its `UndefinedEvaluation`, and carries no bound sum. |
| WS-4 | **Subsystem evidence.** Otherwise the evidence is a lower certificate (CE-3), on the chain the witness scheduler induces or under the workload, for the violating quantity (`Pr(not E)` for `>= θ`, `Pr(E)` for `<= θ`) with value past the bound. The certificate's support is a critical subsystem (Funke, Jantsch and Baier): the checker explores only its states and their successors. Long-run and expected-reward refutations use the same shape with their own certificate kinds (CE-3). |
| WS-5 | **Replay.** `fsl_replay::replay_probabilistic_witness`, a layer-6 facade entry beside `replay_model_trace`, recompiles the package (FR-098) and re-admits the subject's initial state and universes from the byte provision, as ADR-018 CX-3 does. For a path set it re-executes each path through `ModelSystem` with FR-101 `replay`, selects each step's successor by its post-state key, checks that each drawn value lies in its support (ADR-024 SV-8) and, over every scheduler, that each step takes a choice the witness scheduler gives positive probability at its product state and, with a fairness set, that the witness is fair (FS-9); it recomputes each path probability exactly, evaluates the event with SM-1 (ADR-018 SM-1), checks prefix-freeness and checks the sum against the bound. For a subsystem it applies the witness scheduler to rebuild the induced chain over the support and runs the certificate checker (CE-5). An `Undefined` path replays as a path of a path set, checking each step's positive probability, and then by ADR-018 UE-5 in place of the event and the sum. Agreement settles `reproduced-with-evaluated-witness` and the item `refuted`; disagreement settles `inconclusive`, `ReplayParity`. It refuses as CX-3 refuses: `invalid_runtime_input`/`invalid-value` for a step that is not enabled, a value outside its support or a choice that is not the scheduler's. |
| WS-6 | **What the witness scheduler gives a user.** It is an adversary that meets the violation: replaying it through `ModelSystem` with ADR-024's sampler draws behaviours of the violating chain, and any one of its paths on which the event is false is an ADR-018 CX-1 counterexample for the qualitative claim (ADR-024 SV-7). |

### 11. Certificates and the checker

| ID | Rule |
| --- | --- |
| CE-1 | **`ProbabilityCertificate`.** `{identity, objective, kind, values, ranking, policy, components}`: the item's obligation identity (ADR-013 O-09, as ADR-026 CF-5); the objective (the target or decided states, the reward, minimum, maximum or workload, and the fairness set, FS-9); the kind `Lower`, `Upper`, `Exact` or `LongRun`; a value per product state, each an exact rational (a dyadic value from interval iteration is an exact rational); for `Lower` and `Exact`, a natural-number ranking per state; for a lower bound on a maximum, or an upper bound on a minimum, a closed FR-202 WitnessEntry policy, deterministic or exact-rational randomized when actual fairness/TS-5 admissibility requires it; and for `LongRun`, per component its value and a gain–bias pair. States are named by product state key (PR-4). The certificate names its states; it carries no qualitative sets, which the checker recomputes. |
| CE-2 | **The checker re-enumerates.** `fsl_replay::check_probability_certificate`, a layer-6 facade entry, recompiles the package, re-admits the subject and re-enumerates the product through `ModelSystem` and the monitor: every reachable product state for an `Upper`, `Exact` or `LongRun` certificate, the support and its successors for a `Lower` one. It recomputes the decided states, the `Prob0`/`Prob1` sets, the components and, with a fairness set, the maximal fair end components (FS-4) by graph algorithms, and checks the conditions of CE-3 in exact rationals. It solves no equation and runs no iteration. |
| CE-3 | **Conditions.** With `F` the one-step operator of the objective (the workload's average, the minimum or maximum over actions, or the policy's action) and values fixed at decided, target and `Prob0` states: **Upper**: `F(y) <= y` at every state, so the least fixed point, which is the value, is at most `y` (Knaster–Tarski). **Lower**: `x <= F(x)` at every state of the support, and every non-target state with `x > 0` has, under the workload, under the policy, or for a minimum under every action, a successor with positive probability, `x > 0` and a smaller rank; then no end component inside the support avoids the target, and `x` is at most the value. **Exact**: both, with equality, so `x` is the value. On a finite-horizon product the ranking is the remaining horizon, which the checker reads from the monitor state. **Expected reward**: the same conditions with the reward added to `F`, and the `+∞` states recomputed by the graph check. For TS-5 elapsed-until, §13a supplies observation-edge goals, goal-edge terminal rank0, admissible continuation and positive finite-wait component checks; a goal-edge successor need not have positive value. **LongRun**: per component, the gain–bias pair satisfies Puterman's multichain optimality equations for the reward `R · ([P] − ρ_C)` with gain 0, as equalities under the component's policy (a value attained) and as inequalities over every action (a value no scheduler exceeds), plus an `Exact`, `Lower` or `Upper` certificate for LR-3's expected component value. |
| CE-4 | **The bound follows.** The checker accepts a certificate that meets its conditions and puts the initial state's value on the claim's side of the threshold: `Lower` for a proof of `>= θ` or a refutation of `<= θ`; `Upper` for a proof of `<= θ`, or for a refutation of `>= θ` by an upper bound on `Pr(E)` below `θ`; `Exact` for either. For the `>=` quantile form (XF-2) the side is strict: an `Upper` certificate `y` for `max E[Y]` proves it when `y(s0) < 0`. When `y(s0) = 0`, the checker takes the actions tight under `y`, those with `Q_y(s, a) = y(s)`, `Q_y(s, a)` the one-step value of action `a` under `y`, and checks by graph search that no activated product state is reachable from the initial state using tight actions alone. A scheduler with `E[Y] = 0` has zero slack at every state it reaches, so it uses only tight actions; when activation is unreachable under them, no scheduler meets equality while activating, and the strict bound holds. Otherwise the certificate is rejected. A dyadic interval from interval iteration yields a `Lower` and an `Upper` certificate at once (UR-3). |
| CE-5 | **Verdict path.** EN-5 checks its own certificate before emitting it (AR-4). FSL's settlement map in `fsl-replay` runs `check_probability_certificate` on the certificate that left S6c over E11 and settles `proved` only when it accepts; a rejection settles `inconclusive`, `CertificateRejected`; a checker stopped by a budget settles V-7. The checker refuses a certificate whose identity differs from the item's (ADR-026 CF-5). |
| CE-6 | **Size and cost.** A certificate holds one value per state it names, plus a rank and a policy choice where CE-3 needs them. The checker's arithmetic pass is linear in the enumerated edges in exact rationals; qualitative component/refinement/admissibility work (§13a where applicable) is additional checker-owned graph work, charged to the same budgets. It runs under the request's B-5 budgets. |
| CE-7 | **A small trusted base.** The checker lives in the qualified core, as the owner ruled for certificate checkers (ADR-029, References). The checker's arithmetic and its graph algorithms are separate code from EN-5's iterative and linear-algebra methods and are kept small. What the checker shares is the concrete run alone; over a timed subject every abstraction and product it builds is its own (ADR-038 RL-1, RL-2). |

#### Closed cyclic DTMC expected-reward proof profile

FR-201's separate `filament.probability-objective/dtmc-expected-reward/v1`
keeps the existing exact reward objective and values/ranking transport,
while replacing the acyclic profile's original-DAG and height restrictions
with a checked finite-DTMC properness witness. Every non-target state,
including a zero-value/zero-cost one, has a positive-probability edge to a
strictly lower rank; targets have rank zero. A finite closed non-target
class would contradict its minimum rank, so the stopped chain reaches B
almost surely. Finite admitted costs and Bellman equality then determine
the unique finite first-hit reward without a checker linear solve.

This is distinct from probability progress: zero values are not exempt,
and the lower-rank successor need not have positive value. Zero-cost
nontermination retains FR-198's positive infinity, not a spurious finite
zero. The claim stops at first B, charging the entering edge once; an
original cycle solely after B neither adds cost nor requires certificate
rows. Original-subject admission and its budgets still apply. Actual
checked reward/unit evaluation and cumulative caller controls remain the
acyclic profile's; no policy/action wire or new reward semantics is added.
The old acyclic profile remains preferred where eligible and unchanged in
bytes and verdicts. This proof-only slice does not admit MDP choices,
fairness, timed, multi-post, infinity documents or refutations, nor claim
whole-expansion allocation qualification.

#### Closed cyclic MDP expected-reward proof profile

FR-201's distinct `filament.probability-objective/cyclic-mdp-expected-reward/v1`
reuses exact reward values/ranks with source Every AtLeast selecting minimum
and Every AtMost selecting maximum. Checked reward/comparison-unit identity,
actual per-action draw costs and full original admission remain authoritative.
The query stops at first B; only B has the boundary value/rank zero.

Bellman equality alone is insufficient: WAIT at zero cost versus GO to B
at cost 1 has bogus minimum fixed points below 1 and a bogus finite maximum
fixed point at 1. Minimum therefore requires a TIGHT minimizing action
with positive-probability lower-rank progress at every non-B state;
maximum requires progress for EVERY actual action. Both require a nonempty
action set, positive ranks even at value zero, and no positive-value
successor restriction. These conditions select a proper tight minimum
policy or establish all-policy properness for maximum. Finite-state
properness and Bellman equalities certify the optimal finite first-hit
reward without a checker solve or new scheduler semantics. Improper
policies retain FR-198 infinity even with zero accumulated cost.

The finite body requires finite selected values at every all-action
first-B-stopped reachable state. Initial minimum 1 via a safe exit does
not suffice if another action enters an infinite-minimum trap. Native
mixed-infinite coverage remains unsupported with no finite document;
fraudulent finite rows still reject by coverage/properness. No omitted
infinite rows, infinity-as-zero, internal-fault substitution or infinity
wire is introduced. Existing acyclic/DTMC profiles remain preferred where
eligible and retain their bytes. This adds no fairness, workload,
multi-post, timed, refutation or FR-413 policy transport, and claims no
whole-expansion allocation qualification.

#### Closed unweighted DTMC long-run proof profile

FR-201's `filament.probability-objective/dtmc-long-run/v1` closes the
unweighted untimed workload case only. It retains FSpec's existing
`long-run` document and `{value,gain,bias}` component transport. FR-199's
original indicator-reward gain is rho; subtracting the component's rho
gives CE-3's zero gain for the centered reward `[P]-rho`. The checker
therefore checks `gain=rho` and `h=[P]-rho+Ph`. The zero gain in §15.3
describes this centered equation, not a requirement to overwrite the
transported original-reward gain in FR-199/FSpec FR-412's example.

The checker independently rebuilds the complete original graph, including
terminal infinite stutter, derives every BSCC, and matches each exactly to
its complete bias-key rows. Component values fix all recurrent states;
exact harmonic equalities on the remaining transient states uniquely
extend those values. This is CE-3's exact expected-component-value check
without a nested document, a solver or reachability ranks. Bias zero at
the first complete key makes each component's additive normalization
canonical. Predicate-true states never become absorbing targets.

The profile introduces no general MDP, weighted, fairness, timed or
refutation support. Source/key budget ownership and shared FR-413 wire
remain separate dependencies; specification does not qualify their
implementation. FR-201 defines exact decoding, objective/identity checks,
component coverage, failure loci, threshold, limits and cancellation.

#### Closed weighted DTMC long-run proof profile

FR-201's separate `filament.probability-objective/dtmc-weighted-long-run/v1`
retains the finite untimed workload boundary and existing component wire
shape, adding only the checked weight/unit objective identity. LR-2 and
FR-199-AC-3 weight CURRENT positions by outgoing draws. Thus each BSCC
checks `h=w*([P]-rho)+Ph` and transported `gain=rho`, with the same canonical
zero-bias normalization. The selected weight unit applies to w and h;
rho and its threshold are dimensionless. Complete positive-support BSCC
coverage and at least one positive w in each component establish a
positive stationary denominator without solving for a stationary vector.
An all-zero component, including terminal stutter, retains LR-4's
unsupported result. Transient values remain the expected reached
component fraction, not a pooled ratio. The profile adds no MDP, fairness,
timed or refutation contract and makes no implementation qualification
claim. Existing profiles keep their bytes and meanings.

#### Closed cyclic DTMC eventual proof profile

FR-201's `filament.probability-objective/cyclic-dtmc-eventual/v1` is a separate
closed exact proof profile for untimed infinite-trace `eventually holds(P)`.
The finite original graph may cycle; it has one initial, at most one actual
binding, no fairness/rewards/clocks and only current FR-196 single-post Markov
successors. Every original live state must have one semantic distribution,
or an authored workload must fully resolve its choices with no residual
scheduler/post-state choice. General cyclic MDP certification remains outside
this profile even when a candidate policy or equal action values are supplied.

The document retains the existing exact values/ranking body and complete
binding-bearing model-key ownership with null absent controls. The checker
rederives targets and stops their expansion; targets have value 1 and
non-target terminal stutter has value 0. On this stopped positive-support
graph it independently computes SCCs/closed bottom components and Prob0
(no support path to a target), requiring their non-target values to be 0.
It checks exact harmonic equalities elsewhere. Every remaining recurrent
class has a boundary, so all remaining states are transient before boundary
absorption; the finite transient matrix has spectral radius below 1 and
the equations have a unique solution. This is graph analysis plus equation
checking, not a trusted producer partition or a checker linear solve.

Ranks are canonically 0 at targets and Prob0, and shortest support-path
distance to a target elsewhere, derived independently after stopping targets.
Such a shortest path stays outside Prob0 and supplies CE-3's positive-valued
lower-rank successor at every positive non-target state. This is existential
progress, not decrease on all cyclic edges; SCC condensation height cannot
replace it. The profile neither weakens CE-3 nor reinterprets any older
profile's ranks, admission or canonical bytes. FR-201 defines strict decoding,
threshold/identity/objective checks, first-failure loci and bounded work,
storage, representation, scalar and cancellation obligations; FR-282 requires
fresh-process qualified checking. Raw-model-key owner budget admission remains
open, as does shared FR-413 wire. No FR-202 cyclic native refutation, reward,
long-run, timed or fairness coverage follows from this proof increment.

#### Closed cyclic MDP eventual proof profile

FR-201's separate `filament.probability-objective/cyclic-mdp-eventual/v1`
admits finite untimed every-scheduler eventual proofs using existing exact
values/ranking transport. The checker independently reconstructs ALL
semantic actions. Existing S3 selects minimum for AtLeast and maximum for
AtMost; no new comparison modes or source endpoint policy are introduced.
Neither a producer policy nor shared FR-413 action transport is required.

Bellman equality alone admits spurious cyclic fixed points. The progress
boundary is targets together with zero-valued states. For minimum, every
action outside that boundary has a positive-probability lower-rank
successor, and each live zero state has a zero-support action. Every
policy almost surely reaches the boundary; tight minimizing choices then
realize the vector. For maximum, a tight maximizing action at each
positive non-target state must progress in rank; arbitrary nontight
progress is insufficient. Those choices form a proper policy realizing
the vector, while all-action Bellman inequalities bound every other
policy from above. Finite MDP optimal vectors admit these progress rankings.

Ranks may descend to probability-zero VALUE states, unlike the old
positive-successor-value rule, but never through probability-zero EDGES.
Targets and zeros have rank zero. Values and ranks cover the initial
first-target stopped graph; original-subject identity, action/Markov
admission and budgets remain authoritative beyond an early target.
FR-201 defines strict transport, failure loci, typed limits/cancellation
and earlier profile preservation. No fairness, reward, timed, refutation,
implementation qualification or new shared-wire contract follows.

### 12. Limits

| ID | Rule |
| --- | --- |
| LM-1 | **`ExactProbLimits`.** EN-5's budgets are ADR-014 B-5 budgets of FSL's own provider: an embedded `ModelCheckLimits` (ADR-018), with its members, setting names and defaults unchanged (`max_states`, `max_transitions`, `max_automaton_states`) for the product; `max_iterations`, the interval-iteration sweeps; `precision_bits`, the starting dyadic precision, and `max_precision_bits`, the most it doubles to; `max_rational_bits`, the longest exact rational FH-1 and UR-4 keep, a bound on the magnitude bit length of the reduced numerator and, separately, of the denominator; `max_policy_iterations`; and `max_witness_paths` (WS-3); plus the finite default deadline, caller value/storage bounds and cancellation. Each is set by the request, with a published default. No budget is a modelling limit, and the language fixes no cap on states, horizon, precision or iterations. An evaluator-bound stop carries the common `StopRecord`. |
| LM-2 | **Reaching a budget.** A budget reached before the method completes settles V-7: `Incomplete(PrecisionBudget{lower, upper})` when the interval still straddles the threshold, `Incomplete(LimitReached{limit, value, setting})` otherwise (ADR-018 V-7), unless XV-5's partial evidence already settles the item. The caller raises the budget and reruns. |
| LM-3 | **Identity.** Budgets and the method choices they drive are request settings recorded in the result; none enters the obligation identity. |

### 13. Probabilistic timed automata through digital clocks

ADR-026 RU-5 and SS-7 route `exact` evidence over a timed subject to EN-5.
EN-5 reads it through digital clocks where ADR-038 admits the claim; the
claim's scheduler resolves each delay (RU-6).

| ID | Rule |
| --- | --- |
| TA-1 | **The PTA reading.** A probabilistic claim over a timed subject (ADR-026 TS-1) is read as a probabilistic timed automaton, through digital clocks (TA-3) where ADR-038's route admission table admits it and through clock regions otherwise, and the claim's scheduler resolves each delay. **Under every scheduler** the scheduler chooses each delay and each scheduled identity, and random arguments are drawn by ADR-024 PM-1; a `discrete` delay distribution (ADR-026 SD-1) applies as under a workload, the scheduler choosing every free delay and every tie winner after the draw (FR-923). **Under a workload `W`**, `W` resolves the scheduled identity (ADR-024 PM-2) and, through ADR-026 SD-3's race, every delay a `discrete` distribution gives: when every racing identity's delay is so resolved, the subject is a DTMC over digital timed states, checked exactly by §6 to §8. A delay no distribution gives stays the scheduler's choice, and EN-5 decides the claim over every resolution of those delays, the bound read on their minimum or maximum as SCH-1 reads it. A `uniform`, `uniform[a, b]` or `exponential` distribution has no exact digital reading and settles `unsupported`, `DelayDistribution{operation}`; EN-4 measures it (ADR-026 SS-7). |
| TA-1a | **Discrete delays on the grid.** A `discrete` distribution's delays scale to integers with the model's constants (TA-3). Under `W`, the race of ADR-026 SD-3 at a digital timed state draws each racing identity's delay from its distribution conditioned on its window, takes the smallest with ties ordered by `W`'s weights, and each such outcome is one probabilistic edge whose probability is an exact rational. A digital timed state with no racing identity and a bounded delay is a time-lock, a terminal state (FR-204, FR-924). |
| TA-2 | **The closed condition.** Every atomic clock constraint in a guard, every time invariant and every timed interval of the claim is non-strict, and no constraint compares two clocks (ADR-026 CK-4). Closedness is necessary and not sufficient: ADR-038's route admission table states the claim forms and subject classes. Everything else, a strict constraint included, is decided over the region MDP and certified with region keys (FR-922). |
| TA-3 | **Digital clocks.** EN-5 scales every constant to an integer by the common denominator of the model's and the claim's constants, as ADR-026 EZ-10 does, and explores the digital MDP of Kwiatkowska, Norman, Parker and Sproston: a timed state is the discrete state with an integer value per clock, capped at the clock's largest compared constant plus one; a delay move adds one unit to every clock below its cap and is admissible when the time invariants hold after it and the state is not urgent (ADR-026 CK-7); a discrete move is ADR-026 TS-2's step with integer clocks. For a closed, diagonal-free PTA the minimum and maximum of a reachability probability and of an expected time to a target are equal on the digital and the dense semantics, so the verdict is a verdict on the dense model, and every delay a witness takes is a valid dense delay. That theorem is over adversaries that diverge with probability 1 and covers no other form or subject; ADR-038 states what is admitted. |
| TA-4 | **Admitted forms.** XF-4 reachability and until over state predicates; deadline events under the timed profile, `eventually[0, D] holds(P)` and `holds(A) until[0, D] holds(B)` with `D` closed, by one extra digital clock that no step resets, capped at `D + 1`; and XF-5's `expected elapsed until holds(B)`, with each delay move carrying one unit of time as its reward. `always[0, D]` is the complement of `eventually[0, D]`, every other TT-2 shape is decided over the region MDP (FR-922) with its monitor, read pointwise at positions, even when every constraint is closed (QSL-3324: TA-3 covers reachability and expected time only, and a window can be decided by a position being absent, which integer time stamps cannot always arrange; FR-204 Admission "Route"), and elapsed quantiles over the elapsed clock (FR-204, FR-877). Which of these digital clocks decide, and from which positions, is ADR-038's route admission table; the rest take the region MDP. |
| TA-5 | **Time divergence.** On the digital MDP every infinite path diverges exactly when no reachable cycle consists of discrete moves alone, which EN-5 checks by an SCC decomposition of the discrete-move subgraph. A scheduler that follows a zero-time end component forever is Zeno and lies outside ADR-026 TS-4's admitted behaviours, so EN-5 decides over the product in which each such component is one state with only its exits, and the checker recomputes the components (FR-924). Time-locks are reported by ADR-026 TD-2's item, as for every timed subject, and a probabilistic item reads a run that ends in one as FSpec FR-416 "How claims read a time-lock" states. |
| TA-6 | **Evidence.** A witness scheduler names FR-196's distinct ordinary delay, enter-idle delay, idle delay and idle observation choices, or an actual identity/post-state at each applicable digital state (WS-1); under `W` it chooses only the delays no distribution gives, after the given delays are drawn (ADR-026 SD-3), as FR-196's `FreeDelays` action at a mixed race. A timed path in a path set carries ADR-026 CT-1 delays and replays by CT-3; its last timed state has no admissible discrete step before the event's time horizon passes, which replay checks from the guards and time invariants. A certificate is FR-920's `timed-product/v1` document, keyed by digital, region or boundary-region states, and the checker rebuilds the product itself (FR-921). |
| TA-7 | **Size.** The digital MDP has the discrete states times the product over clocks of (cap + 1) values. Its cost grows with the scaled constants, and `max_states` bounds it (LM-1). |
| TA-8 | **The timed-product certificate.** A timed proof is certified by a document that states values, ranks and a policy over complete timed product keys, plus the route, unit, scale and form it claims, and nothing else. The checker derives the route, scale, caps, moves, races, zero-time components, time-locks and the elapsed measure from the checked package and claim, compares the stated members, and applies CE-3 on its own product (FR-920, FR-921; FSpec FR-725, FR-751). A statement of any of these in the certificate would be an unchecked second copy of what the checker must compute. |

### 13a. TS-5 observation admissibility, extrema and evidence

This is an explicit new optimization/evidence amendment for TA-3/TA-4,
SCH-1/SCH-3, UR-5/UR-7 and WS-1/CE-1. It supplies the contract that the
closed idle-tail state/action representation requires. It preserves the
TS-5 behavior set and arbitrary finite waits; it introduces no observation
period, cap on waiting, authored fairness constraint or Unsupported cause.

Every-scheduler timed quantities SHALL be the infimum/supremum over
schedulers whose induced behaviors satisfy TS-4/TS-5 with probability1,
conjoined with the claim's **actual** authored fairness set if present.
Without an authored set, TS-5 still applies as derived behavior admissibility.
A claim under a workload keeps its fixed action/draw distributions; any free
delay/tail observation choices retain their actual scheduler quantification.
No invented workload weight selects an observation instant. Unqualified
attainment by deterministic memoryless policies does not apply here.

The core/engine SHALL rederive observation edges: initial/resolved discrete
steps and IdleObserve supply predicate letters, while UnitDelay/EnterIdleDelay/
IdleDelay supply elapsed reward but no predicate letter. Reach/elapsed target
B is checked only on those observations. Successful edges terminate the
quantity in an internal target sink, not a fabricated public monitor/key.
This distinction is needed even though exact-only keys have actual None
monitor/accumulator/deadline.

R and its components SHALL be computed on the **original** digital subject
continuation graph, before objective target absorption. An internal goal sink
or monitor's completed objective is never an observation-progress self-loop.
Continuations retain actual clocks, tail modes and enabled choices after the
quantity stops; a successful observation must have an admissible continuation.

For exact-only Reach/elapsed objectives, values describe an as-yet-unhit
quantity at a public ProductKey. A goal is an observation **edge**, even when
its post-key is also reachable by a pure delay. In the one-step operator,
`Q(s,a) = reward(s,a) + sum_e p(e) * continuation(e)`, where continuation is
0 for a goal edge of elapsed until (1 for Reach), and V(post-key) otherwise.
The initial observed predicate is checked separately before any reward.
Value/rank rows cover the reachable as-yet-unhit objective graph: after a
goal edge, no post-goal value row is required solely for that terminated
visit. The separately checked original-continuation graph/policy still
covers those post-goal states for behavior admissibility; this is not a
missing-value default on any non-goal edge.
The internal terminal value is not a fabricated public key or a Rational
value row that forces every visit to that same post-key to be a goal.
Expected-reward properness ranks may decrease through a positive-probability
goal observation edge to terminal rank0, even though its terminal value is0;
otherwise the successor must have smaller rank. This rule replaces the
`x>0` successor proviso of CE-3 for this expected-reward use. Each reachable
non-goal recurrent component under a finite expected-reward evidence policy
must have an exit towards a lower rank or a goal. Reach Lower certificates
retain their existing positive-value proviso. All rank/goal tests are checked
from actual edges, independently of certificate assertions.

An observation-admissible end component is an actual closed strongly
connected state/action support satisfying the existing weak/strong fair
end-component conditions where applicable and containing an observation
edge. A full-support recurrent policy in it emits observations infinitely
often almost surely; TA-5's actual zero-delay-cycle check and positive tail
delays retain time divergence. Recompute maximal such components by the
existing FS-4 refinement, additionally removing components without any
observation edge; an ordinary zero-delay cycle still triggers TA-5 rather
than gaining admission. Let R be the almost-sure winning region for reaching
the union of those components and the time-locks, obtained by the usual exact
qualitative reachability graph check. Only choices whose positive-probability
successors all stay in R may appear on a finite prefix of an admitted
scheduler, and reaching a time-lock ends such a prefix (FSpec FR-416 "Time
divergence", ADR-038). These choices retain every arbitrary finite wait;
they are not required to stay in an accepting component at every instant.

For reachability, the supremum is the ordinary maximum over those choices
in R: finite choices before success can be followed by an admissible policy.
For the infimum, use FS-6's complement construction with the union of
observation-admissible target-avoiding end components and of the time-locks
reached with the target unmet, including the actual fairness refinements.
Until failure is checked at its observation letter.
For elapsed rewards, the minimum uses the target-reaching stochastic shortest
path on R; a scheduler that does not reach the target has +infinity by the
existing expected-until meaning. For the maximum, first apply that same
non-reachability +infinity condition **over admitted schedulers**, then apply
the following finite-wait condition even where target reachability is1.

A pre-target waiting end component may be nonaccepting, provided its states
are in R and it has an exit strategy to an admissible continuation. If such
a component containing an actual positive-reward action is reachable with
positive probability by choices in R, the elapsed-reward supremum SHALL be
+infinity. A full-support recurrent waiting policy earns a positive mean
reward; remaining for longer finite time and then leaving gives arbitrarily
large expectation without an inadmissible infinite wait. This is FS-7's
finite-wait argument applied to TS-5's actual condition, not a statement that
a nonaccepting component is an admitted recurrent behavior. Where no such
component or admitted non-target recurrence is reachable, collapse zero-reward
waiting components and use the existing finite exact methods. A resource stop
is never evidence that only deterministic policies suffice.

The certificate objective's checked claim/profile already selects TS-5:
the checker SHALL rederive the observation condition from it, independently
of the authored fairness vector. Removing the actual empty/nonempty fairness
set cannot remove that condition. Recompute R, admissible target-avoiding
components and positive-reward waiting components with checker-owned graph
code. Existing CE-3 +infinity values are qualitative and rederived; their
states need no fabricated finite Rational row. A proof of a finite upper
maximum bound cannot omit the positive-wait condition. A finite threshold
refutation SHALL carry an actual admitted policy whose exact induced-chain
value crosses the bound, not a delay-forever policy asserted to attain a
supremum. Randomized FR-202 entries with reduced positive exact probabilities
are permitted for TS-5 even with no authored fairness set. Replay/checking
SHALL verify all reachable recurrent induced-chain components contain
observation edges and satisfy the actual fairness constraints; target sinks
represent quantity termination and require a checked admissible continuation
on the original subject. This verifies almost-sure admissibility, not that
every probability-zero infinite draw sequence progresses.

To obtain finite threshold evidence for a positive waiting component, mix
its recurrent waiting choices with an admissible exit/progress policy using
positive rational epsilon, decreasing epsilon until exact chain evaluation
crosses the finite threshold. There is no fixed semantic lower bound on
epsilon or wait length; existing rational/iteration budgets may stop the
construction explicitly. This permits arbitrarily long finite waits and
almost-sure progress, and supersedes WS-1's authored-fairness-only restriction
on randomized evidence for this derived condition. CE-1 policy entries use
the same closed WitnessEntry action distributions, so induced-chain replay
and proof checking cannot silently project Observe to Delay/Identity.

Prospective adverse oracle: cap2 x>=1 quiescent target has infimum elapsed1
and supremum +infinity; every admitted finite wait N has elapsed N. At c3,
initial EnterIdleDelay, one IdleDelay at x1, then capped x2 Delay3/4 versus
Observe1/4 gives exact value5 and almost-sure observation. A maximum3 claimed
from deterministic memoryless policies fails; a delay-only recurrent witness
fails admissibility; the exact geometric chain reproduces the refutation.
No positive wait bound, synthetic clock threshold or model-state counter is
inserted into ProductKey to conceal this counterexample.

### 14. Reductions

| ID | Rule |
| --- | --- |
| RX-1 | **Symmetry.** Under an admitted symmetry declaration (ADR-021 SYM-5), when every random parameter's distribution and, under a workload, the workload are invariant under the group `G` (ADR-024 RX-1), and the claim's event is invariant under the binding's stabiliser, the quotient MDP has the same minimum and maximum, and the quotient chain the same value, as the original (Kwiatkowska, Norman and Parker). EN-5 then computes on the quotient, and the checker re-enumerates the quotient with the same canonicalisation; `ProofBasis` records the reduction (XV-1). A witness path on the quotient maps to a concrete path as ADR-021 states for counterexamples. Over a timed subject, a permutation moves objects with their clocks (ADR-026 §15). |

**RX-2 Proposed PT-2 row.** ADR-021 PT-2 gains:

| Form | Symmetry (admitted, SYM-5) | POR (C0–C3, POR-6) | State constraint |
| --- | --- | --- | --- |
| Probabilistic claim, exact (ADR-028 EN-5), under a workload or every scheduler | yes, when every random-parameter distribution and the workload are invariant under `G` and the event is invariant under the binding stabiliser (RX-1); certificates and witnesses over the quotient | no: a bounded event counts positions; under a workload a reduced successor set changes step probabilities; over every scheduler it removes schedulers from the range | no: a cut changes the measure |

### 15. Worked examples

ADR-024 §7's examples are finite-state, so EN-5 recomputes them exactly.
Spellings are illustrative, as in ADR-024. Each subject has one initial state
and no `over` parameter. Values are exact; decimals are rounded for reading.

#### 15.1 Probability bound: no fault in 1,000 steps (ADR-024 §7.1)

The product has the health flag at positions 0 to 1,000 and the two decided
states, about 1,003 product states. The exact value is
`(9,999,999 / 10,000,000)^1000 ≈ 0.99990000499483`, a rational whose
denominator is `10^7000`, 23,254 bits. One operation is enabled at every
state, so the value under the workload `Steady` and the minimum and maximum
over every scheduler coincide.

- With `max_rational_bits` at or above 23,254, FH-1 computes the exact value:
  `proved`, `ExactValue`. Below it, FH-2 reruns over dyadic intervals; at 64
  bits the interval width is at most `2 · 1001 · 2^-64 ≈ 1.1 · 10^-16`, the
  interval lies above 0.999, and the item settles `proved`,
  `ValueBounds{…, BackwardInduction{64}}`. The certificate is the dyadic lower
  vector, whose ranking is the remaining horizon.
- One pass over about 2,000 product edges replaces ADR-024's 9,210,341
  Okamoto samples or about 5,168 SPRT samples of 1,001 positions each, and
  the claim's `α`, `β` and `ι` are not read (SP-4).

#### 15.2 Quantile: p95 latency under 5 ms (ADR-024 §7.2)

Activation is at position 1 on every behaviour, so `Pr(activated) = 1` and
the conditional probability is the unconditional one. The product
accumulates `duration` from 0, saturating above the threshold.

- **At 5 ms.** `Pr(M <= 5 ms) = 24,233/25,000 = 0.96932`, at least 0.95:
  `proved`, `ExactValue{24233/25000}`, from FH-1 in exact rationals.
- **At 2 ms.** `Pr(M <= 2 ms) = 4,491/5,000 = 0.8982`, below 0.95: `refuted`.
  The evidence is a path set of one path: `request`, then `attempt` with
  `d = 3 ms` and `outcome = Ok`, probability `7/100 · 98/100 = 343/5,000 =
  0.0686`, on which `M = 3 ms > 2 ms`. Its probability exceeds
  `1 − 0.95 = 0.05`, so replay (WS-5) re-executes the two steps, checks both
  drawn values against their supports, recomputes `343/5000` and evaluates
  the event false. ADR-024 settles the same claim "measured: rejected"; EN-5
  settles it `refuted`.

#### 15.3 Availability: long-run and per window (ADR-024 §7.3)

- **Long-run.** The chain has one BSCC, `{up, down}`. Its stationary
  distribution is `π = (1,800/1,801, 1/1,801)`: `π_up · 1,999/2,000 + π_down ·
  9/10 = π_up`. The long-run availability is `1,800/1,801 ≈ 0.99944475`, at
  least 0.999: `proved`, `ExactValue{1800/1801}`. The `LongRun` certificate is in CE-3's form: component value
  `ρ_C = 1,800/1,801`, the reward `[up] − ρ_C` (`1/1,801` at `up`,
  `−1,800/1,801` at `down`), gain 0, bias 0 at `up` and `−2,000/1,801` at
  `down`; the checker verifies `b(up) = 1/1,801 + (1,999/2,000) · b(up) +
  (1/2,000) · b(down)` and `b(down) = −1,800/1,801 + (9/10) · b(up) +
  (1/10) · b(down)` exactly. ADR-024 measured this
  with `Asymptotic` coverage after about 93,080 regeneration cycles.
- **Per window.** The product carries the position and the count of down
  positions, saturating at 11, so at most 240,024 product states. The event
  "at most 10 of 10,001 positions down" has probability `≈ 0.95898`, below
  0.99: `refuted`. The violating mass, `≈ 0.04102`, is spread over very many
  paths, so the evidence is a subsystem certificate: a dyadic lower vector
  for `Pr(not E)` with value above 0.01, which the checker verifies over its
  support.

#### 15.4 A claim over every scheduler

```text
model Link = "example/link" …;   // object m: Msg { delivered: Boolean, attempts: Int[0, 2] }

operation Msg::send_a(lost: Boolean)
  pre  not self.delivered and self.attempts < 2
  post self.attempts = pre(self.attempts) + 1 and self.delivered = not lost;
operation Msg::send_b(lost: Boolean)
  pre  not self.delivered and self.attempts < 2
  post self.attempts = pre(self.attempts) + 1 and self.delivered = not lost;
random Msg::send_a(lost) ~ { true: 1, false: 9 };
random Msg::send_b(lost) ~ { true: 1, false: 4 };
terminal Done using ev on Link when { self.delivered or self.attempts = 2 };

workload Even on Link { weight Msg::send_a = 1; weight Msg::send_b = 1; }

probabilistic Deliver using ev on Link under every scheduler on origin {
  probability >= 0.97 [ eventually[0,2] holds(m.delivered) ]
}
```

At the state after one lost message, `send_a` delivers with `9/10` and
`send_b` with `4/5`. Backward induction gives a minimum of `4/5` there and
`min(9/10 + 1/10 · 4/5, 4/5 + 1/5 · 4/5) = min(49/50, 24/25) = 24/25` at the
start; the maximum is `99/100`. Under `Even` the value is `17/20` after one
loss and `391/400 = 0.9775` at the start.

- `Deliver` settles `refuted`. The witness scheduler takes `send_b` at both
  live states; under it, the path `send_b` (lost), `send_b` (lost) has
  probability `1/25 = 0.04 > 1 − 0.97`, so a path set of one path suffices.
  Replay checks that each step takes the scheduler's choice and recomputes
  `1/25`.
- With threshold 0.95 it settles `proved`, `ExactValue{24/25}`, with an
  `Exact` certificate: values `24/25`, `4/5`, 1 at delivered states and 0 at
  the two-loss state; the checker verifies the minimum over both actions at
  each live state.
- The same claim `under Even` settles `proved`, `ExactValue{391/400}`. The
  claim over every scheduler fails where the workload's claim holds, because
  an adversary may always choose the worse link.

#### 15.5 A closed probabilistic timed automaton

```text
model Retx = "example/retx" …;   // object m: Msg { delivered: Boolean, x: Clock }
time t dense unit ms;

operation Msg::send(lost: Boolean)
  pre  not self.delivered and self.x >= 1 ms
  post self.delivered = not lost and self.x = 0;
random Msg::send(lost) ~ { true: 1, false: 9 };
time invariant Deadline when { not self.delivered } { self.x <= 2 ms }
terminal Done using timed on Retx when { self.delivered };

probabilistic Deadline using timed on Retx under every scheduler on origin {
  probability >= 0.99 [ eventually[0 ms, 4 ms] holds(m.delivered) ]
}
probabilistic MeanTime using timed on Retx under every scheduler on origin {
  expected elapsed until holds(m.delivered) <= 3 ms
}
```

Every constraint is closed and no operation declares a delay distribution,
so EN-5 takes the digital route (TA-1 to TA-3): `x` takes values 0 to 2, the
deadline clock 0 to 5, and `send` needs one delay unit after each reset, so
no zero-delay cycle exists (TA-5). The scheduler chooses when to send in
`[1, 2]` ms after each reset.

- **`Deadline`.** The minimum waits until `x = 2` each time, so two attempts
  fit by 4 ms: `1 − (1/10)² = 99/100`. The maximum sends at `x = 1`, four
  attempts: `9,999/10,000`. The minimum equals the threshold, which an
  interval method never decides; FH-1 in exact rationals settles `proved`,
  `ExactValue{99/100}`. At threshold 0.995 the item settles `refuted`: the
  witness scheduler delays to `x = 2` and sends, and the path with two losses
  at 2 ms and 4 ms has probability `1/100 > 1 − 0.995`; at its last state the
  next `send` needs `x >= 1`, after 4 ms, which replay checks (TA-6).
- **`MeanTime`.** Every attempt succeeds with probability `9/10`, and the
  time invariant forces an attempt by `x = 2`, so the target is reached with
  probability 1 under every scheduler. The maximum expected time is
  `2 ms · 10/9 = 20/9 ms ≈ 2.22 ms` and the minimum `10/9 ms`: `proved`,
  `ExactValue{20/9 ms}`.
- **A strict variant.** With `self.x > 1 ms` in the guard the item is decided
  over the region MDP (TA-2, FR-922): maximum `20/9 ms`, minimum the
  infimum `10/9 ms`. ADR-026 §11's
  `RareLate` states `under Even` with `exponential` delays, which have no
  exact digital reading, so on EN-5 it settles `unsupported`,
  `DelayDistribution`, and stays EN-4's. With every delay `discrete` on the
  grid it would be a DTMC under `Even` and exact on EN-5 (TA-1a).

#### 15.6 Termination against a fair adversary

```text
model Coin = "example/coin" …;   // object p: Proc { done: Boolean }, initially not done

operation Proc::flip(heads: Boolean)
  pre  not self.done
  post self.done = heads;
random Proc::flip(heads) ~ { true: 1, false: 1 };
operation Proc::wait
  pre  not self.done
  post self.done = pre(self.done);
terminal Done using inf on Coin when { self.done };

probabilistic Terminates using inf on Coin under every scheduler on origin {
  probability >= 0.99 [ eventually holds(p.done) ]
}
probabilistic FairTerminates using inf on Coin under every scheduler
    fair strong Proc::flip on origin {
  probability >= 0.99 [ eventually holds(p.done) ]
}
```

- **`Terminates`.** The scheduler that always takes `wait` never reaches
  `done`: the minimum is 0 and the item settles `refuted`. The witness
  scheduler takes `wait` at the one live state, and the evidence is an
  `Upper` certificate with value 0 on the chain it induces.
- **`FairTerminates`.** The live state with action `wait` is an end
  component, but `flip` is enabled there and not in it, so FS-4 removes the
  state and no fair end component remains: `U` is empty and the infimum is
  `1 − 0 = 1` (FS-6). The item settles `proved`, `ExactValue{1}`, with an
  `Exact` certificate whose objective names the fairness set; the checker
  recomputes that no fair end component exists. `fair weak Proc::flip` gives
  the same value, since `flip` is enabled at every state of that component.
- The same reading decides termination of a randomized consensus protocol
  against a fair adversary: the adversary schedules processes as it likes,
  but cannot starve one forever.

### 16. Downstream impact and sequencing

| ID | Repository | Change |
| --- | --- | --- |
| DS-1 | FSL | S3: the forms XF-4 and XF-5 with their classification, fairness sets on every-scheduler claims (FS-1), claims without confidence parameters (SP-4), the exact-only rule (XF-7), the timed route's closed-condition and shape checks (TA-2, TA-4). Layer A, `fsl-analyze`, `exact_probabilistic`: the probabilistic product (§2), backward induction, qualitative precomputation, MEC and BSCC decomposition, maximal fair end components and fair schedulers (§3a), interval iteration, exact policy iteration and linear solves, long-run values, the digital MDP, dyadic and exact arithmetic, `ExactProbLimits`, witness schedulers, path sets and certificates. `fsl-replay`: `ProofBasis::ExactValue` and `ValueBounds`, `PrecisionBudget`, `CertificateRejected`, the unsupported causes, `ProbabilisticCounterexample`, `ReplaySource::ProbabilisticWitness`, `replay_probabilistic_witness` and `check_probability_certificate`. The EN-5 provider manifest with evidence kind `exact`. |
| DS-2 | CG | Routes `exact` items by FSpec FR-290 (SP-3). It reads EN-5's settled `TerminalValue` from `fsl-replay`, which owns the map. |
| DS-3 | Driver | Calls EN-5's entry and records the result that `fsl-replay` settles after the certificate check or witness replay (SP-5, CE-5). |
| DS-4 | FSpec | §17. |

**Sequencing.** EN-5 is built after EN-1 and EN-4. It needs EN-1's product,
monitors, edge retention and SCC decomposition (ADR-018 §7 step 3), and the
S3 and FR-120 work EN-4 brings: random parameters, workloads, rewards, the
probabilistic forms and the step probability (ADR-024 DS-1). The timed route
needs ADR-026's timed subjects and its digitization (EZ-10). Exact checking
follows v1.

### 16a. Exact-probability performance qualification

EN-5 performance measurements keep the probability contract and the admitted
source fixed. The comparable rows are `Deliver` and `DeliverEven` from §15.4,
and `NoFault-1000`, the `NoFault` source from ADR-024 §7.1 with its 1,000-step
horizon. Each row records its distribution, scheduler, horizon, reward
definition and exact expected result with the measurement. A large sparse
control is measured separately. A row is comparable only when each engine
receives the same admitted model and claim, initial distribution, horizon,
scheduler and reward interpretation.

For each EN-5 benchmark row, report end-to-end wall time and non-overlapping
elapsed times for product construction/materialization, sparse repeated-matrix
work, exact rational solve, proof or witness evidence production, and the
independent source-backed evidence check. Identify any phase that is not
applicable to a row; do not fold it into a different phase or infer it from
the total. Reuse comparisons apply only to repeated model rows whose product
representation and semantics are identical. Instrumentation is opt-in and
observational: it changes neither budgets nor cancellation, route selection,
settled results, evidence, or normal output.

The QSL-5088 field inputs live in
`fsl-analyze/tests/fixtures/qsl-5088/`. `Deliver` is the two-send MDP with
minimum `24/25` and maximum `99/100`; `DeliverEven` uses the equal-weight
workload and has value `391/400`; `NoFault-1000` has value
`(9,999,999/10,000,000)^1000`. The large sparse control is a 10,001-state,
10,001-transition chain with reachability value 1. Its supported claim is
`P >= 9/10 [ G healthy ]` over the finite 10,000-step horizon. In the bounded
backward-induction route, sparse repeated-matrix work is the measured time for
the transition-row weighted sums against the current value vector. That
interval is excluded from the rational-solve observation. A row with no such
operation records the phase as not applicable.

Exact parity is a precondition for performance claims. EN-5 and Storm must
agree exactly on the answer for each comparable row. PRISM is compared using
the tolerance recorded with that run. Also retain the existing parity checks
for the first witness, resource stops, and proof strength; an omitted result,
timeout, fallback, or weaker proof is not a speedup. The target is an EN-5
end-to-end wall time no greater than three times Storm's on each comparable
row. Report phase timings independently even when the target is missed, so a
later optimization can be assigned to an evidenced cost.

### 17. What FSpec must specify

| ID | Item | Where |
| --- | --- | --- |
| QS-1 | The evidence kind `exact` for `probabilistic-satisfaction`, its advertisement and the no-substitution rule (ADR-024 QS-6), and claims without confidence parameters as exact-only (SP-4, XF-7) | FSpec FR-290, FR-331, FR-407, FR-408 |
| QS-2 | `under every scheduler`: minimum and maximum over every history-dependent randomized scheduler, the scheduler's choice after a draw with several post-states, and unrestricted-product memoryless deterministic attainment (SCH-1 to SCH-3), qualified by §13a derived TS-5 infimum/supremum and randomized threshold evidence | FSpec FR-406 |
| QS-3 | The forms with exact evidence: the probabilistic product with a bounded monitor and accumulators (PR-4, PR-5), the quantile threshold transform (XF-2), the mean of a fraction (XF-3), unbounded reachability, until and always over state predicates (XF-4), expected reward to a target with `+∞` (XF-5), long-run fractions by bottom components, a zero-weight component taking its unweighted fraction (§8, LR-4) | FSpec FR-411, FR-407, FR-090 |
| QS-4 | Result content: `ExactValue` and `ValueBounds` onto FR-331 `proved` with FR-243 `closed-scope`, one entry per initial state and binding with minimum or maximum, `PrecisionBudget`, `CertificateRejected` and the unsupported causes (XV-1 to XV-6) | FSpec FR-411, FR-331, FR-243 |
| QS-5 | The witness wire: `WitnessScheduler`, `ProbabilisticCounterexample` with path-set and subsystem evidence, and the replay rules of WS-5 | FSpec FR-413 |
| QS-6 | The certificate wire: `ProbabilityCertificate`, its kinds and the checker's conditions (CE-1 to CE-4), including what the checker recomputes | FSpec FR-412 |
| QS-7 | `ExactProbLimits` in the request (LM-1) | FSpec FR-411 |
| QS-8 | The digital route over timed subjects: the closed condition, the digital MDP, delays resolved by the claim's scheduler with `discrete` delays under a workload as a DTMC (TA-1, TA-1a), the admitted forms and the zero-delay-cycle check (TA-2 to TA-5), in step with ADR-026's overlap items | FSpec FR-421, FR-420, FR-161, FR-181 |
| QS-9 | Conformance vectors, each with its exact value, verdict and evidence that must check (the exact witness is not compared, since engines may return different valid ones): (a) §15.1, the exact rational and a dyadic `ValueBounds` proof; (b) §15.2, `24233/25000` proved at 5 ms and `4491/5000` refuted at 2 ms with a one-path set; (c) §15.3, `1800/1801` proved with its gain–bias certificate, and the per-window claim refuted with a subsystem certificate; (d) §15.4, minimum `24/25`, maximum `99/100`, workload `391/400`, the refutation with its witness scheduler, and the proof with its `Exact` certificate; (e) §15.5, `99/100` proved at equality, `20/9 ms`, the refutation at 0.995, and the strict variant decided over the region MDP (maximum `20/9 ms`, minimum the infimum `10/9 ms`) with a region certificate; (f) checker refusals: a certificate that violates one inequality (`CertificateRejected`), a missing rank on a lower certificate, a path set that is not prefix-free, a witness step that departs from its scheduler, a drawn value outside its support; (g) `NotMarkov` under a workload and a continuous delay distribution with exact evidence on the timed route `unsupported`, and a `discrete` delay under every scheduler and a zero-time cycle on the timed route decided with an accepted timed-product certificate; (h) a `PrecisionBudget` stop | FSpec TC-360 to TC-365 and TC-374, beside TC-200 and TC-210 |
| QS-10 | Fair schedulers: the fairness set on every-scheduler claims, fair schedulers as probability-1 fairness, fair end components, the infimum and supremum per form, the randomized witness scheduler and its fairness check, and a vector for §15.6 (FS-1 to FS-9) | FSpec FR-406, FR-411, FR-413 |

### 18. Rulings on the draft's questions

Ruled on 2026-10-01: RU-2 and RU-3 by the owner, the others by the plan
lead, consistent with the owner's earlier rulings.

| ID | Question | Ruling | Rationale | Where it lands |
| --- | --- | --- | --- | --- |
| RU-1 | Whether expected reward and expected time to a target have a statistical route | **Exact-only.** | The exact engine detects an infinite expectation from the graph; a sample of finite behaviours cannot | XF-5, XF-7 |
| RU-2 | Whether a claim may omit its confidence parameters | **Confidence parameters are for statistical evidence only.** When present they stay in the claim and its obligation identity; a claim without them is exact-only, and statistical checking refuses it (ADR-024 PF-10, RU-6) | An exact verdict decides the bound and reads no confidence | SP-4; ADR-024 PF-10, SV-5 |
| RU-3 | Whether every-scheduler claims may assume fairness | **Specified now,** over fair schedulers by Baier and Kwiatkowska's fair end components | Termination of a randomized protocol holds only against a fair adversary | SCH-4, §3a, FS-1 to FS-9, §15.6 |
| RU-4 | When the scheduler resolves residual nondeterminism | **After the draw,** as in a standard MDP | The scheduler sees the drawn vector, as the model's nondeterminism follows the draw | SCH-2 |
| RU-5 | Whether the weighted long-run fraction is kept over every scheduler | **Kept.** | Time-weighted availability needs it | XF-6, LR-2 |
| RU-6 | Who resolves delays over a timed subject under a workload | **The workload resolves both the action and the delay choice** when it gives the delays: the subject is then a DTMC, checked exactly on EN-5. Delay nondeterminism left over is decided by its minimum and maximum | One claim under one workload has one measure; the exact engine computes it when it is rational | TA-1, TA-1a; ADR-026 SS-7 and RU-5 on acceptance |

### Canonical product representation amendment

The representation selected in
[FR-196](../functional/FR-196-build-the-probabilistic-product.md) is an
explicit new normative choice for PR-4, SCH-2 and CE-1. Its complete JCS
octets retain the existing typed model and Value identities and actual
optional state; no new key, default accumulator or monitor index is
introduced as semantic authority. Certificate values, ranking, policy,
component bias and rejection loci use that identical full representation.
FR-331's consumer transport remains independently owned.

PR-4's former permission to retain any value above c does not select a
unique representation and is superseded by the single above-bound tag.
XF-3's exact weighted sums are retained separately: pairs (1,2) and (2,4)
cannot coalesce before a later weighted contribution, despite equal
current ratios. Censoring, activation and horizon/phase remain explicit.
TA-3/TA-4 and SCH-2 additionally use FR-196's explicit new closed
digital-model array: complete non-clock state, actual time unit, least
common-denominator scale, object/field clock identities and checked
values/caps, plus the actual optional non-resetting deadline and irreversible
TS-5 idle observation control. Timed
deadline control reads initial/discrete letters and advances elapsed time
on delay edges, preserving same-timestamp steps and the inclusive bound.
TS-5 tails retain repeated positive-delay terminal-stutter letters with
current clock atoms; delay alone adds no ordinary predicate position. Tail
control preserves positive delay before each stutter and excludes resumed
operations, without fixing observation instants. Infinite observation
stutters are TS-5 behavior admissibility, not new authored fairness.
A timed residual discrete choice uses ordinary drawn at the already-delayed
source state and resolves the discrete update once. No drawn-timed positive
is admitted: workload multi-post-state races remain NotMarkov, and declared
delay distributions under every scheduler remain DelayDistribution. Decided formula
monitors have no fabricated remaining horizon; undecided event-position
monitors retain it. This specifies representation absent from the former
TA-3/TA-4 prose, without changing their admitted timed forms.
The change authors identity and prospective vectors; it claims no
translator, exact provider or strict-reader qualification.

## Consequences

FR-201's closed reachability document profile owns the FSL specialization
inside FSpec FR-412's existing open `objective` object. Its versioned
`profile` selects extensional complete target keys, independently checked
against the claim, the existing minimum/maximum/workload optimization and
an explicitly empty fairness array. Extensional targets avoid inventing a
second semantic expression language. The discriminator versions this closed
member contract without adding a top-level certificate field. FR-196's
complete binding- and instance-bearing key basis is authoritative, and FSpec
FR-412 states the same eight members for single-root/no-reset keys and the
conditional ninth `root` member for multi-root reset keys. Required exact ranks and Bellman
equalities both remain CE-3 obligations. The codec admits untimed acyclic
unbounded eventual reachability and origin-activated event-position
`eventually[0,h] holds(P)`, each with one initial state and at most one
binding. Bounded checking extends the same reachability/v1 capability:
the closed member contract and extensional objective meaning are unchanged,
and existing unbounded documents retain their meaning. FR-196 already owns
the complete formula-monitor identity; FR-197 already owns bounded induction.
The qualified checker independently builds the bounded monitor product using
fsl-eval-owned canonical key and terminal false-extension operations, with
ranks matching real monitor horizon/debts rather than unbounded model height.
A cyclic model is admitted when its bounded undecided product terminates.
FR-202 separately extends native checked-subject path-set replay to this same
bounded eventually subset, using independently replayed rejecting mass R to
establish event probability at most 1-R for a failed minimum AtLeast, or
accepting mass A to establish event probability at least A for a failed maximum
AtMost; a workload uses the same strict comparisons. It reuses qualified
formula keys, actual S3 binding context and terminal false-extension closure,
with finite remaining debts rather than raw unbounded graph height. This is
exact-only native behavior, not FSpec FR-413 wire completion: closed bound,
scheduler-choice and semantic step action/key transport remain shared-owner
blockers. Dyadic lower/upper codec support remains outstanding; no interval
becomes an exact document. Unsupported forms retain
all broader CE obligations and are not coerced into this profile.
FR-282 defines the independent checked-source
S1 to S3 facade so S4's emission refusal cannot prevent fresh checking.

FR-201 additionally defines the narrow closed
`filament.probability-objective/state-predicate/v1` objective for untimed,
infinite-trace acyclic state-predicate until and always proofs. Reusing
reachability/v1 unchanged would lose until's absorbing failure boundary or
incorrectly make a currently true P an always success. The separate objective
therefore carries independently derived `event`, `targets` and `failures`,
alongside the existing optimization and empty fairness. Until accepts B
before considering A and rejects neither-A-nor-B permanently; always rejects
not-P permanently and accepts terminal P under infinite terminal stutter.
The checker verifies direct-event Bellman equations on its own stopped graph;
EN-5's complement implementation of always must exchange extrema first.
PR-6's real binding-bearing model keys suffice without a synthetic monitor.
Original-graph acyclicity, one initial state, at most one binding and existing
Markov restrictions remain admission limits. No bounded false-extension
semantics, cyclic/fair/reward expansion, new FR-202 refutation or FSpec FR-413
wire is authorized by this proof-only profile. FR-282's existing qualified
S1 to S3 source facade independently checks these exact document bytes too.

FR-201 additionally specializes FSpec FR-412's existing open objective with
`filament.probability-objective/expected-reward/v1` for finite untimed acyclic
infinite-trace expected named-reward proofs. The checked source owns the
model-scoped reward identifier, expression, declaring model and exact unit
normalization; the objective carries FR-196's actual model/reward identity,
unit descriptor and extensional stopped targets without transporting a second reward expression or action wire.
The independent checker derives actual transition/draw costs and verifies
reward Bellman equalities with terminal-target zero, including entry cost
and values greater than one. Original acyclicity and all original terminals
being targets conservatively exclude FR-198's positive-infinity cases,
including zero-cost nonreachability. Actual finite nonnegative integer or
quantity rewards are admitted; steps/time enums and expected elapsed are
not invented. Full key identity and actual semantic action/draw grouping
remain authoritative. Exact stopped-height ranks also constrain zero-cost
states. FR-282 extends its independent source S1 to S3 fresh-process facade
to these documents, preserving caller bounds/cancellation and no analyzer
linkage. Existing profiles retain their bytes. Reward refutations, cyclic,
fair, long-run, timed and multi-post extensions and FR-413 wire stay outside
this proof-only slice.

- Claims over every scheduler, rare-event bounds, thresholds close to the
  true value and long-run availability get proofs and refutations, not
  measurements.
- Every EN-5 proof carries a certificate and every refutation a witness, and
  a small checker verifies either in exact rationals with no engine present.
  A proof settles only after its certificate is accepted.
- Exact and statistical results for one claim are separate items with
  separate records: `proved` or `refuted` with a `ProofBasis`, or `measured`
  with its method and coverage.
- No floating point enters a verdict; results are identical on every
  platform.
- A value equal to its threshold is decided, by exact backward induction or
  exact policy iteration.
- Closed probabilistic timed automata get exact deadline probabilities and
  expected times over every scheduler; strict constraints and delay
  distributions stay statistical.
- EN-5's cost is the reachable product, which it retains, plus exact or
  dyadic arithmetic over it; every limit is a caller-set budget.

## Amendments made with this record

Each amended text carries an "Amended by ADR-028" note.

- ADR-024 PM-3: under every scheduler, several post-states for one draw are a
  scheduler choice (SCH-2). PM-8: EN-5 settles `under every scheduler`.
  PF-8: the unbounded forms XF-4 and XF-5 with exact evidence. PM-7: a
  claim `under every scheduler` may state a fairness set (FS-1).
  SV-5: exact-only forms under `statistical` evidence. SV-9: EN-5 is the
  exact backend, with `ExactValue` and `ValueBounds`. §8 sequencing: EN-5
  after EN-1 and EN-4.
- ADR-018 §1 `ProofBasis` paragraph: `ExactValue`, `ValueBounds`,
  `PrecisionBudget` and `CertificateRejected` (XV-1, XV-4). §5 CX-4: EN-5's
  witness and certificate replay with no engine present.
- ADR-014 §1 B-5: EN-5's budget type is `ExactProbLimits` (LM-1, LM-2).
- ADR-013 O-16 proof column: the EN-5 verdicts and causes. O-24 public type:
  the `ProofBasis` members and causes.
- `spec/spec.md`: the index row for this record.

## Amendments to make on acceptance

- ADR-021 PT-2: RX-2's row.
- ADR-011 §1 and §6.1: S6c runs EN-5; layer A, crate `fsl-analyze`, gains
  `exact_probabilistic` (ADR-029 CB-3); E11 carries EN-5 certificates and
  probabilistic witnesses; layer 6 `replay` gains
  `replay_probabilistic_witness` and `check_probability_certificate`.
- ADR-026 SS-7, RU-5 and §15: the digital and region routes as TA-1 to TA-8 state them.
  Under a workload that gives the delays, the workload resolves the action
  and the delay choice, so the subject is a DTMC checked exactly on EN-5;
  delay nondeterminism left over is decided by its minimum and maximum; a
  `uniform`, `uniform[a, b]` or `exponential` delay stays EN-4's. The cause
  `DelayDistribution`, for continuous delays only.
- ADR-026 SD-1: an operation that declares no `delay` declaration has a free,
  nondeterministic delay, never an implied distribution, so the leftover
  delay nondeterminism of TA-1 is defined in one place (team-leader
  decision; see References).

## Alternatives Considered

- **Lowering to PRISM or Storm.** Not adopted. Their default results are
  floating point with no certificate, and their exact and sound modes give a
  correct number FSL cannot check without the tool. FSL needs its own witness
  replay and certificate checker in either case, and that checker is about
  half of a native engine. The Modest Toolset's PTA engine is closed source,
  so it cannot be a product dependency. PRISM or Storm are used as test
  oracles only (FR-1051 "Agreement evidence from external tools"), never in a
  verdict path.
- **Plain value iteration with a convergence threshold.** Rejected. It
  stops with no bound on its error and can stop far from the value
  (Haddad and Monmege); interval iteration gives both bounds at every sweep.
- **Floating point with directed rounding.** Rejected. It depends on the
  platform's rounding modes and needs care in every operation (Hartmanns);
  dyadic intervals in integer arithmetic give the same soundness with
  results identical everywhere.
- **Exact rationals only.** Rejected. Denominators grow with every step
  (§15.1's value has 23,254 bits), so dyadic intervals decide most claims at
  a fixed width and exact arithmetic is kept for the cases that need it.
- **A linear-programming solver in exact rationals.** Not adopted as the
  primary method. Policy iteration needs only linear solves, which the
  fraction-free elimination provides; an exact simplex adds a component and
  gives the same values.
- **Zone-based PTA analysis.** Not adopted for EN-5. Forward zone
  reachability bounds only the maximum from above; backward reachability
  needs non-convex zone sets; game-based abstraction refinement needs a
  stochastic-game solver. A strict constraint is decided over regions, and
  ADR-026's EN-6 owns the zone code.
- **Exact checking of real-valued delay distributions.** Not adopted. Under
  exponential or general delays, time-bounded probabilities are not rational,
  and only bounds are available; those claims stay statistical (ADR-026
  SS-7).
- **No fairness on every-scheduler claims.** Rejected (RU-3). An adversary
  that starves an enabled action forever refutes the termination of every
  randomized protocol, for a reason the protocol's environment excludes.
- **Fairness as a restriction to memoryless schedulers.** Rejected. A
  memoryless deterministic scheduler can starve an action, and restricting
  to memoryless randomized schedulers with full support removes adversaries
  a fair environment allows; probability-1 fairness (FS-2) is the standard
  reading.
- **Counterexamples as the full induced chain recomputed by replay.**
  Rejected. Replay would solve the chain again; a path set or a subsystem
  certificate is checked in one pass.
- **`ProofBasis` members named after probabilities.** Not taken. The same
  members carry expected rewards and expected times, so they are named after
  what they state: an exact value or sound bounds.

## References

- Owning ticket: Linear QSL-371, which records the rulings of §18. FSpec
  half: Linear STD-137 (FSpec FR-405 to FR-414) and, for the digital
  route, Linear STD-139 (FSpec FR-421). Research and the owner's ruling that EN-5
  is a native engine specified now: Linear RES-53. Zone-based timed analysis: Linear RES-54.
- ADR-029, the qualified core, its certificate checkers and the crate
  layout (RU-2, CB-2, CB-3), with the uncertified-proof rule the owner
  ruled: Linear QSL-390, on its own draft branch.
- Team-leader decision of 2026-10-01 on ADR-026 SD-1: an operation with no
  `delay` declaration has a nondeterministic delay, resolved by its minimum or
  maximum under a workload (RU-6), never an implied distribution.
- Sibling records: ADR-018 (QSL-366), ADR-021 (QSL-368, state-space
  reduction), ADR-022 (QSL-369, possible properties), ADR-024 (QSL-371,
  statistical and probabilistic properties), ADR-026 (QSL-373, dense time;
  its RU-5 and SS-7 route exact claims over timed models here).
- M. L. Puterman, *Markov Decision Processes*, Wiley, 1994 (memoryless
  deterministic optimality; multichain optimality equations, chapter 9).
- C. Baier and J.-P. Katoen, *Principles of Model Checking*, MIT Press, 2008
  (chapter 10: DTMCs, MDPs, `Prob0`/`Prob1`, end components).
- L. de Alfaro, *Formal Verification of Probabilistic Systems*, PhD thesis,
  Stanford, 1997 (end components; long-run averages in MDPs).
- S. Haddad and B. Monmege, "Interval iteration algorithm for MDPs and IMDPs",
  *Theoretical Computer Science*, 2018.
- C. Baier, J. Klein, L. Leuschner, D. Parker and S. Wunderlich, "Ensuring the
  reliability of your model checker: interval iteration for Markov decision
  processes", CAV 2017.
- T. Quatmann and J.-P. Katoen, "Sound value iteration", CAV 2018.
- A. Hartmanns, "Correct probabilistic model checking with floating-point
  arithmetic", TACAS 2022.
- K. Chatterjee, T. Quatmann et al., fixed-point certificates for MDP model
  checking with a verified checker, TACAS 2025.
- F. Funke, S. Jantsch and C. Baier, "Farkas certificates and minimal
  witnesses for probabilistic reachability constraints", TACAS 2020.
- E. H. Bareiss, "Sylvester's identity and multistep integer-preserving
  Gaussian elimination", *Mathematics of Computation*, 1968.
- J. Fearnley, "Exponential lower bounds for policy iteration", ICALP 2010.
- W. Dinkelbach, "On nonlinear fractional programming", *Management Science*,
  1967.
- C. Baier and M. Kwiatkowska, "Model checking for a probabilistic branching
  time logic with fairness", *Distributed Computing*, 1998 (fair
  adversaries; fair end components).
- M. Kwiatkowska, G. Norman, D. Parker and J. Sproston, "Performance analysis
  of probabilistic timed automata using digital clocks", *Formal Methods in
  System Design*, 2006.
- M. Kwiatkowska, G. Norman and D. Parker, "Symmetry reduction for
  probabilistic model checking", CAV 2006.
- M. Kwiatkowska, G. Norman and D. Parker, "Probabilistic model checking and
  autonomy", *Annual Review of Control, Robotics, and Autonomous Systems*,
  2022 (arXiv 2111.10630).
- A. Legay and S. Sedwards, "Lightweight Monte Carlo algorithm for Markov
  decision processes", 2014.

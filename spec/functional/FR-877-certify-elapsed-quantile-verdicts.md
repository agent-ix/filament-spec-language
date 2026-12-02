---
id: FR-877
title: "Certify elapsed-quantile verdicts over timed subjects"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-023
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-204
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-186
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-920
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-921
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-028
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-753
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-038
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-421
    type: depends_on
---
# FR-877: Certify elapsed-quantile verdicts over timed subjects

## Description

EN-5 SHALL decide `quantile q of (elapsed from holds(A) until holds(B) within
W) <= c` and `>= c` over a timed subject by ADR-028 XF-2's transform over the
product with the measure's elapsed clock (FR-920), certify it in
`timed-product/v1` with `form: "elapsed-quantile"`, and the checker SHALL
rebuild the elapsed clock, activation, completion, censoring and the
transform's terminal reward itself.

## Use case

Over `Retx` the first `send` comes by 2 ms and succeeds with `9/10`, so
every scheduler delivers within 2 ms with probability at least `9/10`:
`quantile 0.5 of M <= 2 ms` holds, the transform's minimum being
`9/10 − 1/2 = 2/5`. A scheduler may delay the first send to 2 ms, so
`quantile 0.5 of M <= 1 ms` fails.

## Inputs

- A quantile claim over an elapsed measure of a timed subject.

## Outputs

- A `timed-product/v1` document; FR-921's check result.

## Behavior

- When the complete timed product has no reachable activated state, EN-5 SHALL
  settle the elapsed quantile `proved`, `Exhaustive`, and `Certified` only
  after FR-921 independently accepts a value-free `timed-product/v1`
  certificate with `kind: "conditional"`, `conditional: {"mode":
  "vacuous"}`, and empty `targets`, `values`, and `ranking`. The checker SHALL
  independently establish that activation is unreachable. Settlement SHALL
  carry the accepted certificate and no numeric value. FR-921's checker SHALL
  reject an offered numeric certificate for such a claim as `InequalityFails`
  at the initial product key, and SHALL reject a `vacuous` certificate for a
  claim with reachable activation as `InequalityFails`.
- Before an elapsed `<=` claim is refused because its ordinary route does not
  admit a digital product, EN-5 SHALL use the region product to check activation
  reachability. If activation is unreachable, EN-5 SHALL emit the value-free
  vacuous certificate with route `region`; otherwise it SHALL retain the
  ordinary route-admission result. The checker SHALL independently make this
  region-product check for a `region` vacuous certificate on an elapsed `<=`
  claim.
- The measure SHALL activate at the first observation where `A` holds,
  complete at the first observation at or after activation where `B`
  holds, with `M = 0` when `B` holds at the activating observation (FR-196,
  FSpec FR-407), and be censored when the elapsed clock passes `W` first;
  the elapsed clock SHALL be reset at activation, advance with every
  delay while active, freeze at completion or censoring, and be capped at
  `W + 1`.
- A censored measure SHALL exceed every finite threshold, so its terminal
  reward SHALL be `−q` for both `[M <= c]` and `[M < c]`.
- EN-5 SHALL decide `<= c` as `min E[[activated] · ([M <= c] − q)] >= 0`
  and certify that minimum with an `exact` or `lower` document.
- EN-5 SHALL decide `>= c` as `max E[[activated] · ([M < c] − q)] < 0`
  and certify it with an `upper` document (or the single-choice workload's
  `exact` document below) whose initial value is below 0.
- When the reported maximum is 0, the checker SHALL search the tight actions
  from the initial state (FR-201). When that search first reaches an
  activated state, the checker SHALL reject `InequalityFails` at that state.
  When that search reaches no activated state, the checker SHALL accept,
  since no scheduler then meets equality while activating (ADR-028 CE-4,
  FR-201).
- For a workload, EN-5 and the checker SHALL derive the remaining choices
  from their complete objective products before reading certificate values.
  A product with at most one choice at every nonterminal state SHALL retain
  `optimization: "workload"`; its numeric certificates SHALL retain exact
  signed transform values (FR-920). AC-6's value-free rule still applies
  when no activation is reachable.
  Otherwise the elapsed transform SHALL retain `workload-minimum` for
  `<= c` and `workload-maximum` for `>= c`: these spellings name the
  transformed objective, whose direction is opposite to the surface
  quantile comparison. Counterexample metadata SHALL use the same full
  product's choice fact, not its selected strategy's single chain. An
  objective with a different spelling SHALL refuse `OptimizationMismatch`
  before using its value rows, including a value-free document.
- The comparison `M < c` is strict, so a `>=` claim takes the region route
  (FR-922). `M <= c` takes the route FR-204 Admission "Route" gives it, which
  is digital only over a closed subject that FSpec FR-421 admits: from a
  measure that starts at position 0 on every run, or with every delay given
  (ADR-038).
- For a strictly later activation, EN-5 and the checker SHALL each build the
  symbolic region product described by [ADR-038 argument L](../decisions/ADR-038-one-timed-run-layer-and-route-admission.md#later-activation-elapsed-quantiles)
  and its cyclic extension before issuing numeric region evidence.
  EN-5 and the checker SHALL each establish the finite region-faithful kernels, unit-rate clock/reset
  premises, observations, and progress facts independently. A cycle SHALL
  NOT be a refusal condition: cyclic products SHALL use the independently
  derived component/normalized-exit mechanism of ADR-038 LC. A construction
  stopped at an actual limit SHALL leave the item typed `Incomplete` naming
  that limit, without replacing any required verdict with a cycle decline.
- The later-activation product SHALL evaluate `A` and `B` at actual run
  observations only. Region traversal SHALL advance the active clock and
  detect censoring without creating an observation. Completion at elapsed
  `W` SHALL remain in-window; the first crossing to elapsed greater than
  `W` SHALL censor before a later observation can complete the measure.
  When a measure completes or is censored, the product SHALL retain a decided frozen key
  and SHALL perform no further clock traversal from that key.
- For a mixed given/free subject, each side SHALL use FR-204's post-draw
  class-row kernel, including the active elapsed clock in its joint region
  with the model clocks and race timer. It SHALL detect the first crossing
  of `e > W` before a later operation observation can complete the measure;
  an observation at `e = W` remains in-window. No representative delay SHALL
  be used as an expected elapsed reward: this transform has only its
  independently derived signed terminal rewards.
- EN-5 and the checker SHALL each derive global time-lock facts on a
  separate model-only source region graph that continues beyond measure
  completion and censoring, and SHALL project those facts into the elapsed
  objective product. Neither side SHALL treat measure absorption or passage
  of `W` as evidence that the source has no time-divergent continuation.
- A mixed race jump in that source graph SHALL retain crossings of its
  private unit-rate progress clock even when it skips the exact unit
  endpoint. A reset recorded as progress SHALL follow an actual unit
  crossing. A private zero-time reset below the unit boundary may seed a
  fresh controller phase but SHALL NOT count as a crossing. Neither reset
  SHALL produce an observation or a new race draw. Infinitely many recorded
  crossings SHALL imply unbounded elapsed time, and every time-divergent
  source continuation SHALL admit a controller reading with infinitely many
  such crossings, without premature phase-seeding resets.
  Removing objective/private clocks SHALL renumber surviving model
  fractions densely. No private progress clock SHALL enter certificate keys.
- Source continuation, signed Bellman solving and component/normalized-exit
  analysis SHALL use the same row-factored operator as the objective's
  mixed race. A raw row-choice kernel of mass `P(g) < 1` SHALL NOT be read
  as a normalized choice whose missing mass is an escape. Private evaluator
  row nodes SHALL remain private; emitted policies and subsystem recipes
  SHALL map their selected row alternatives back to complete `FreeDelays`
  actions over every positive given vector.
- An elapsed idle-tail or stop-at-lock summary SHALL use an `idle-entry`
  key copying the source model clocks, optional elapsed clock and monitor
  phase; its independently derived terminal reward SHALL be 0 when inactive
  and `-q` when active without a completing observation.
- For a cyclic product, EN-5 and the checker SHALL each quotient all
  nonterminal maximal end components, derive normalized exits and legal
  inactive divergent zero stays, and establish all-choice terminal attraction
  before using cyclic signed Bellman equations. Each document SHALL retain
  the original reachable keys with equal values within a component; a
  self-loop equation alone SHALL NOT establish a component's value.
- When a strict-transform maximum is 0 with tight reachable activation,
  EN-5 SHALL extract a proper activating tight strategy.
  The checker SHALL independently verify its positive activation mass and
  nonnegative exact transform. A finite tree whose truncation changes equality SHALL NOT
  substitute for a cyclic strategy.
- A cyclic refutation SHALL use the existing counterexample's empty `paths`,
  typed elapsed timed-product `subsystem`, and scheduler rows under ADR-038
  LC4's quotient-recipe contract. The checker SHALL derive every selected
  action's full outcome support, its source/region progress and concrete
  history lifting, and the induced chain's exact signed values; proof-role
  and counterexample-role checks SHALL retain their different meanings.
- For a mixed quantile subsystem, the scheduler SHALL instead name complete
  deterministic whole actions at the reachable public product states;
  every `FreeDelays` action SHALL select one alternative for every positive
  given vector. Private evaluator row nodes SHALL NOT be serialized. The
  checker SHALL reconstruct each selected complete kernel, derive its
  reachable public closure and solve its exact signed values itself.
  `values` and `targets` SHALL name exactly that closure's public keys and
  its actual completed targets. An omitted nonterminal action is permitted
  only for an inactive zero-value stay whose admissible divergent source
  controller the checker establishes independently. Other missing actions
  SHALL refuse. The existing nonmixed quotient-exit recipe remains unchanged.

These later-activation clauses do not resolve the existing wording difference
between this requirement's same-observation completion and the bound
FSpec FR-753's first-later-observation completion. The later-start hand
vector activates strictly before completion; the same-time regressions
preserve the existing same-observation rule. The Description and AC-1–6
apply in full, including cyclic `Retx` and its strict upper-quantile cases.
ADR-038's bounded argument L and cyclic extension LC jointly establish the
required construction; leaving supported cyclic forms `Incomplete` does
not satisfy their required verdicts.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-877-AC-1 | Over `Retx` (guard `self.x >= 1 ms`) under every scheduler, with `M` = `elapsed from holds(not c.late) until holds(c.late) within 4 ms`: `quantile 0.5 of (M) <= 2 ms` settles `proved` with a digital `exact` document of initial value `2/5` that the checker accepts. | Test (TC-2494) |
| FR-877-AC-2 | `quantile 0.5 of (M) <= 1 ms` settles `refuted`, the transform's minimum being `−1/2`; AC-1's item with its initial value set to `1/2` settles `inconclusive`, `CertificateRejected`, rule `InequalityFails`. | Test (TC-2494) |
| FR-877-AC-3 | `quantile 0.5 of (M) >= 1 ms` settles `proved` with a `region` `upper` document of initial value `−1/2` that the checker accepts. | Test (TC-2494) |
| FR-877-AC-4 | `quantile 0.9 of (M) >= 2 ms` settles `refuted` (sending at 1 ms gives `Pr(M < 2 ms) = 9/10`): the transform's maximum is exactly 0 and the tight actions reach the activated initial state, so an `upper` document of initial value 0 for it is rejected `InequalityFails` at the initial state, the first activated state its tight actions reach (FSpec FR-753-AC-5). | Test (TC-2494) |
| FR-877-AC-5 | Over `Retx` with `M` = `elapsed from holds(not c.late) until holds(c.late) within 4 ms`, `quantile 0.5 of (M) <= 4 ms` under workload `One` (the scheduler-selected send delay and minimum `99/100` of FR-204-AC-5) settles `proved` with an accepted `timed-product/v1` exact certificate. | Test |
| FR-877-AC-6 | With `A` unreachable because `send` requires `x >= 3 ms` under invariant `x <= 2 ms`, `quantile 0.5 of (elapsed from holds(c.late) until holds(c.late) within 4 ms) >= 2 ms` settles `proved`, `Exhaustive`, `Certified` with a value-free `conditional` `vacuous` region timed-product certificate with empty `targets`, `values`, and `ranking` that the checker accepts. The same claim with `<= 2 ms`, whose ordinary route does not admit a digital product, settles with that same region certificate. An all-zero numeric certificate is rejected `InequalityFails`; the same `vacuous` certificate offered for a reachable activation is rejected `InequalityFails`. | Test |
| FR-877-AC-7 | ADR-038's later-position subject, with `first` at scheduler-selected `t` in `[0,1]` ms followed by a fair draw, has measures `2-t` and `1+t` ms. Both the producer and independent checker derive dense MIN/MAX `0,1/2` for `Pr(M <= 1 ms)`, `1/2,1` for `Pr(M <= 3/2 ms)`, and `0,1/2` for `Pr(M < 3/2 ms)`. The values include the interior choice `t=1/2`, where both measures equal `3/2 ms`; enumeration of `t=0,1` alone fails the first minimum. | Analysis; Test |
| FR-877-AC-8 | On AC-7's subject, `quantile 2/5 of M <= 1 ms` settles `refuted`, shifted minimum `-2/5`, with an independently replayed refutation; `quantile 2/5 of M <= 3/2 ms` settles `proved` with an accepted region exact/lower certificate of minimum `1/10`; `quantile 3/5 of M >= 3/2 ms` settles `proved` with an accepted region upper certificate of maximum `-1/10`; and `quantile 2/5 of M >= 3/2 ms` settles `refuted`, maximum `1/10`. At `q=1/2`, the `<= 3/2 ms` form holds with minimum 0, while the `>= 3/2 ms` form is refuted at maximum 0 because tight actions reach activation. | Test |
| FR-877-AC-9 | For AC-8's honest proved documents, changing `route` to digital refuses `ObjectiveMismatch`; changing an initial value past its independently rebuilt Bellman bound rejects `InequalityFails`; removing a reachable row or changing an elapsed fraction/phase to a key the checker does not reach rejects `Malformed`. Changing a refuting witness's selected action, rational delay, draw or terminal path membership so that its independently replayed transform no longer refutes the claim, or omitting a positive-probability outcome from its complete finite policy tree, yields `inconclusive`, `replay-parity`, never a refutation. | Test |
| FR-877-AC-10 | On later-activation hand cases, an observation at elapsed exactly `W` completes, one after `W` is censored with reward `-q`, and region traversal creates no activation or completion observation. Completed and censored elapsed keys have no outgoing clock-advance moves. For a typed negative threshold `c`, both completed indicators `M <= c` and `M < c` are false because elapsed time is nonnegative; censoring still contributes `-q`. An inactive legal idle tail contributes 0; an active tail with no completion observation contributes `-q`; an active finite time-lock before `W` contributes `-q`, including a strict bounded terminal region with positive delays but no divergent continuation. A construction stopped at a real limit or interruption emits no numeric region proof; cyclicity by itself does not cause a decline. | Test |
| FR-877-AC-11 | A later-start subject lets the scheduler choose `skip`, which never activates and then idles legally, or `go`, which activates and completes exactly 2 ms later within 4 ms. For `quantile 1/2 of M >= 3/2 ms`, MAX of the strict transform is 0 (the inactive `skip` policy); every activating policy has transform `-1/2`, no Bellman-tight path from the initial key reaches activation, and the checker accepts the region upper document at 0. | Test |
| FR-877-AC-12 | A subject has later activation `A`, mandatory `B` exactly 1 ms after `A`, then an unbounded legal idle source tail. With `W=4 ms`, `quantile 1/2 of M <= 1 ms` settles `proved` with an accepted region exact/lower document of MIN `1/2`. Each side's source-only graph continues beyond the absorbing completed measure and finds a divergent continuation from `A`; neither adds a spurious stop-at-lock reward `-1/2` at `A` from the absence of an idle tail in its truncated objective graph. | Test |
| FR-877-AC-13 | A later-start subject offers `skip` (no activation, legal idle, reward 0) or `go` (later activation, then a fair choice of completion after 1 or 2 ms within 4 ms). For `quantile 1/2 of M >= 3/2 ms`, both initial choices are Bellman-tight at MAX 0, but the item settles `refuted`: extraction deliberately selects a tight `go` prefix reaching activation and replays its complete fair subtree of rewards `1/2,-1/2`. Choosing the first arbitrary tight `skip` policy is not evidence of a refutation and does not prevent extracting the activating equality policy. | Test |
| FR-877-AC-14 | After later activation, an urgent retry chooses completion at elapsed 1 ms with probability `1/4`, completion at 2 ms with probability `1/4`, or the same retry state with probability `1/2`; the retry itself advances no time. A separate fallback leaves the urgent state and never completes before `W=4 ms`. For `quantile 1/2 of M >= 3/2 ms`, MAX of the strict transform is exactly 0, attained by retrying until completion with positive activation mass, and the item settles `refuted` with an accepted finite cyclic subsystem strategy. Truncating after `N` retries and falling back has value `-2^(-N-1)` and is not that equality witness. | Analysis; Test |
| FR-877-AC-15 | Add an always-enabled zero-time `toggle` that changes a Boolean to the `Retx` subject of AC-1–4. Their dense quantile extrema and verdicts remain as stated, with accepted symbolic region evidence on region-routed items; the active toggle components must exit for admissibility. A document assigning their undecided members the value of staying forever at zero time is rejected against the independently derived normalized exits, even if it satisfies the internal self-loop equations. | Test |
| FR-877-AC-16 | An inactive source can `pulse` once per millisecond, resetting its clock under an invariant forcing the next pulse, forever without reaching a quiescent idle tail; an optional `go` activates and completes exactly 2 ms later. For `quantile 1/2 of M >= 3/2 ms`, MAX is 0 and the claim is proved because a divergent inactive pulse strategy attains 0 while every activating strategy is negative. A private tick controller establishes that zero stay without adding tick observations or tick-clock certificate rows. | Test |
| FR-877-AC-17 | After later activation, a forced one-millisecond retry resets its clock and with probability `1/2` continues or with probability `1/2` reaches a finite locked state where `B` holds. With `W=4 ms`, `quantile 2/5 of M <= 1 ms` has dense MIN=MAX `1/10` and settles proved. The infinite all-continue path diverges but has probability 0, so the initial retry state is not a global source lock; every actual eventual lock retains its probability. A test for an almost-sure tick end component cannot substitute for existential source-lock classification. | Test |
| FR-877-AC-18 | AC-14's cyclic subsystem is rejected if its selected retry action is replaced by fallback while keeping value 0, a reachable value row is omitted, an exit row chooses a fully internal action (`p_inside=1`), an active component's required exit recipe is omitted, or an inactive zero-stay omission lacks an independently established divergent controller. The checker derives all draw probabilities/support; replacing a full draw kernel by only its rewarding branches cannot be accepted. The same bytes offered in claim role cannot turn the equality refutation into a proof. | Test |
| FR-877-AC-19 | For a nonvacuous all-given workload whose complete objective product has one choice at every nonterminal state, both elapsed comparisons retain `optimization: "workload"` with accepted exact signed values, including cyclic equality subsystem evidence. Changing that spelling to either residual spelling refuses `OptimizationMismatch`. With actual remaining free-delay choices, the `<=` transform retains `workload-minimum` and the `>=` transform retains `workload-maximum`; changing either to `workload` or the other extremum refuses `OptimizationMismatch`. The producer and checker derive the choice fact independently on the complete product before using values or the selected counterexample closure. | Test |
| FR-877-AC-20 | After a deterministic prefix observation activates a measure, let fresh clocks be 0, `A` have the conditioned given delays 1 and 3 ms with mass 1/2 each, and free `B` be enabled for delays in [1,3] ms; either operation completes the measure and the invariant permits `A` at 3 ms. With W=4 ms and q=1/2, each side derives MIN=1/2 and MAX=1 for Pr(M<=1 ms), hence signed MIN=0 and MAX=1/2; for Pr(M<1 ms), both raw extrema are 0 and both signed values are -1/2. Both surface quantile comparisons at 1 ms are proved with accepted region evidence. At q=3/4, the <=1 ms claim is refuted at signed minimum -1/4 by the complete given-draw tree, with an independently replayed refutation. Neither side treats Mixed as an all-free kernel. | Test |
| FR-877-AC-21 | Prepend an actually executed deterministic given-delay operation to AC-7's skew suffix, with activation strictly before its completion observations. The subject is Mixed and retains AC-7's six dense raw CDF extrema. A mixed source cycle whose race jumps cross the private unit boundary retains its divergent continuation beyond completed/censored objective keys; a finite locked variant contributes the stated censoring payoff. Splitting a jump's private tick accounting neither redraws given delays nor adds an observation or tick-clock certificate key. | Test |
| FR-877-AC-22 | In AC-20's workload certificate, replacing workload-minimum or workload-maximum with workload or the other residual spelling refuses OptimizationMismatch before using values. Removing a positive given-vector/outcome branch from its q=3/4 elapsed refutation cannot refute, and changing its selected class, delay, elapsed phase or source-progress classification cannot establish acceptance. With insufficient actual construction/checking capacity or cancellation, the item carries its typed stop and no numeric or vacuous proof. | Test |

## Dependencies

- ADR-028 XF-2, CE-4; [FR-186](FR-186-check-probabilistic-claim-forms-at-s3.md)
  admits the form; FSpec FR-753.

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
- `<= c` SHALL be decided as `min E[[activated] · ([M <= c] − q)] >= 0`,
  certified by an `exact` or `lower` document of that minimum. `>= c` SHALL
  be decided as `max E[[activated] · ([M < c] − q)] < 0`, certified by an
  `upper` document whose initial value is below 0; at exactly 0 the checker
  SHALL search the tight actions from the initial state (FR-201) and reject
  `InequalityFails` at the first activated state reached, and SHALL accept
  when the tight actions reach no activated state, since no scheduler then
  meets equality while activating (ADR-028 CE-4, FR-201).
- The comparison `M < c` is strict, so a `>=` claim takes the region route
  (FR-922). `M <= c` takes the route FR-204 Admission "Route" gives it, which
  is digital only over a closed subject that FSpec FR-421 admits: from a
  measure that starts at position 0 on every run, or with every delay given
  (ADR-038).

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-877-AC-1 | Over `Retx` (guard `self.x >= 1 ms`) under every scheduler, with `M` = `elapsed from holds(not c.late) until holds(c.late) within 4 ms`: `quantile 0.5 of (M) <= 2 ms` settles `proved` with a digital `exact` document of initial value `2/5` that the checker accepts. | Test (TC-2494) |
| FR-877-AC-2 | `quantile 0.5 of (M) <= 1 ms` settles `refuted`, the transform's minimum being `−1/2`; AC-1's item with its initial value set to `1/2` settles `inconclusive`, `CertificateRejected`, rule `InequalityFails`. | Test (TC-2494) |
| FR-877-AC-3 | `quantile 0.5 of (M) >= 1 ms` settles `proved` with a `region` `upper` document of initial value `−1/2` that the checker accepts. | Test (TC-2494) |
| FR-877-AC-4 | `quantile 0.9 of (M) >= 2 ms` settles `refuted` (sending at 1 ms gives `Pr(M < 2 ms) = 9/10`): the transform's maximum is exactly 0 and the tight actions reach the activated initial state, so an `upper` document of initial value 0 for it is rejected `InequalityFails` at the initial state, the first activated state its tight actions reach (FSpec FR-753-AC-5). | Test (TC-2494) |
| FR-877-AC-5 | Over `Retx` with `M` = `elapsed from holds(not c.late) until holds(c.late) within 4 ms`, `quantile 0.5 of (M) <= 4 ms` under workload `One` (the scheduler-selected send delay and minimum `99/100` of FR-204-AC-5) settles `proved` with an accepted `timed-product/v1` exact certificate. | Test |
| FR-877-AC-6 | With `A` unreachable because `send` requires `x >= 3 ms` under invariant `x <= 2 ms`, `quantile 0.5 of (elapsed from holds(c.late) until holds(c.late) within 4 ms) >= 2 ms` settles `proved`, `Exhaustive`, `Certified` with a value-free `conditional` `vacuous` region timed-product certificate with empty `targets`, `values`, and `ranking` that the checker accepts. The same claim with `<= 2 ms`, whose ordinary route does not admit a digital product, settles with that same region certificate. An all-zero numeric certificate is rejected `InequalityFails`; the same `vacuous` certificate offered for a reachable activation is rejected `InequalityFails`. | Test |

## Dependencies

- ADR-028 XF-2, CE-4; [FR-186](FR-186-check-probabilistic-claim-forms-at-s3.md)
  admits the form; FSpec FR-753.

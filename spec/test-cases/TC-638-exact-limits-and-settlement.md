---
id: TC-638
title: "Exact runs stop on caller-set budgets and settle with ExactValue or ValueBounds"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-203
    type: verifies
---
# TC-638: Exact runs stop on caller-set budgets and settle with ExactValue or ValueBounds

## Description

Verify the verdict map rows, the precision and resource budgets with their defaults, inconclusive and unsupported rows, proof accounting, and the obligation identity.

Scope: FR-203-AC-1 to FR-203-AC-4, FR-203-AC-6, FR-203-AC-28 and AC-42.

## Test Procedure

Fixtures: §15.1, §15.2, §15.3 and §15.4 claims; the FR-197-AC-4, FR-201-AC-1, FR-202-AC-2 and FR-199-AC-3 cases.

1. Settle §15.2 at `5 ms`, §15.1 with `max_rational_bits` 1,024, and §15.4's `Deliver`.
2. Settle FR-197-AC-4's straddle; §15.3's per-window claim with `exact_prob.max_states` 1,000; a request omitting every limit.
3. Settle the rejected certificate, the duplicated path set and the zero-weight variant.
4. Count proofs in a summary; compare obligation identities across confidence and `precision_bits`.
5. Settle a build stopped at `max_automaton_states`, a cancelled build, an undecided successor, an unnamed internal and an unnamed non-internal expansion stop, and an `Internal` refusal.
6. Size a dense policy-evaluation system against `document.storage_bytes`: 2^40 rows under the default bound, 5 rows at exactly the bound and at one byte under it, a four-state chain solved with a one-cell bound and with the default, and each dense call site (policy, reward policy, stationary distribution, bias) under a zero bound. Cancel a four-row solve at its first Bareiss pivot-row poll. Run a timed deadline, an expected-elapsed claim, and workload and every-scheduler long-run claims under a working-storage bound their dense systems exceed. Run the timed deadline and a workload long-run claim with cancellation at a Bareiss pivot-row poll (FR-203-AC-28).
7. Run exact finite-horizon `Deliver` minimum/maximum, `DeliverEven`, and NoFault at n=10,100,300,1000. Compare their exact certificates with the field values. Observe each NoFault size through the opt-in phase observer. Run the 10,001-state large sparse control explicitly through the observer and capture its supported `P >= 9/10` result. Collect product-construction, sparse transition-row weighted-sum, rational-solve, evidence-production and independent-check observations; exclude sparse weighted sums from rational-solve elapsed time.

Tag the tests `#[trace("TC-638", "FR-203-AC-n")]`.

## Expected Results

- Step 1: `ExactValue{24233/25000}`; `ValueBounds{BackwardInduction{64}}`; `refuted` with a `Min` entry.
- Step 2: `PrecisionBudget` around `99/100`; `LimitReached` naming `max_states`, 1,000 and `exact_prob.max_states`; the published defaults.
- Step 3: `CertificateRejected`; `ReplayParity`; `ZeroWeightComponent`; no `measured` value.
- Step 4: 2 proved; distinct identities for confidence, one identity across `precision_bits`.
- Step 5: `LimitReached`, `Cancelled`, `Inconclusive(UndecidedSuccessor)`, `Failed` with the invariant diagnostic, `Failed` with the stop's cause, `Failed`.
- Step 6: `MaxWorkingBytes` before any row exists. The 5-row system is built at the bound and refused one byte under. The four-state chain is refused under the one-cell bound and decided under the default. Each dense call site refuses. The pivot-row poll records and returns `Cancelled`. Each claim that exceeds the working-storage bound settles `Incomplete(LimitReached{CertificateMaxWorkingBytes, bound})`. The cancelled requests both settle `Incomplete(Cancelled{Requested})`.
- Step 7: `Deliver` certifies minimum `24/25` and maximum `99/100`; `DeliverEven` certifies `391/400`; NoFault certifies `(9,999,999/10,000,000)^n` for each ladder size and remains above `9999/10000` at n=1000; the 10,001-state sparse control certifies 1. Every observed NoFault and sparse run reports the five named phases. The phase observer does not alter settlement or the command exit code.

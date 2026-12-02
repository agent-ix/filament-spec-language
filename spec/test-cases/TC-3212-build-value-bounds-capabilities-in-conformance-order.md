---
id: TC-3212
title: "Build value-bounds capabilities in conformance order"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-1042
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-1042-AC-24
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-1042-AC-34
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-1042-AC-35
    type: verifies
---
# TC-3212: Build value-bounds capabilities in conformance order

## Description

Verify the remaining value-bounds capabilities from checker roles through
bounded measure and quantile products. Scope: FR-1042-AC-16 to FR-1042-AC-24.
It also checks the state-predicate and bounded-fair bases in FR-1042-AC-34
and the cyclic fair-minimum `upper` of FR-1042-AC-35.
The conformance order is checker role and policy semantics; partial and subset
lower documents; expected-reward, unbounded reachability and fair bases; then
finite-horizon measure and quantile bases.

## Test Procedure

1. Check AC-1's lower and upper documents with the claim-side flag both set
   and unset, including the threshold miss and wrong-kind cases of AC-16.
2. Check AC-3's hinted and unhinted policies, including the rejected
   nonsatisfying hint of AC-17. For AC-17's Every AtMost claim, check the
   Maximum `upper` as the claim-side document, reject the Minimum `upper` as
   objective mismatch, then check the Maximum `lower` counterpart with
   `wait` and `go` policy hints.
3. Stop AC-1's exploration at `max_states`; check and settle the partial
   lower document without a counterpart, then mutate its threshold value and
   identity as specified by AC-18.
4. Check the subset-named reward lower document of AC-19, its full-product
   upper counterpart, and the changed-value negative case.
5. Run the expected-reward claim of AC-20 with `max_rational_bits` 1 and
   `max_precision_bits` 16; pass both emitted documents to a separate
   `fsl-probability-check` process and repeat with one value changed.
6. Run AC-21's unbounded reachability claim with the same limits and check
   both documents in a separate `fsl-probability-check` process; repeat with
   one value changed.
7. Run AC-22's fair eventual claim with the same limits and check both
   documents in a separate `fsl-probability-check` process; repeat with one
   value changed.
8. Run AC-23's finite-horizon mean claim with the same limits and check both
   documents in a separate `fsl-probability-check` process; repeat with one
   value changed.
9. Run AC-24's finite-horizon quantile claim with the same limits and check
   both documents in separate `fsl-probability-check` processes. In the
   `lower` document, replace only the `value` in the row keyed by the initial
   complete product key `K0` with the valid dyadic `1/16`; check that mutated
   document independently.
10. Over AC-31's claim, a two-state model with exact mean `10999/11000` and
    threshold `<= 0.99999`, run EN-5 with `max_rational_bits` 1.
11. Run AC-32's every-scheduler `>= 2` quantile claim over FR-1043-AC-6's
    cyclic `link` model with `max_rational_bits` 1 and `max_precision_bits`
    16, and check both documents in separate `fsl-probability-check`
    processes, the `upper` as the claim side and the `lower` as the
    counterpart.
12. For FR-1042-AC-34, build an acyclic `state-predicate/v1` proof with value
    `1/4` and a `bounded-fair-eventual/v1` proof with value `24/25`. Wrap each
    exact objective as `lower` and `upper`, check each document in a separate
    `fsl-probability-check` process, and mutate one lower value per base.
    Confirm the state-predicate lower keeps its rank, the upper omits ranking,
    and the bounded-fair lower keeps its remaining-horizon ranks while the
    upper omits ranking and policy. Confirm bounded fairness stays inside the
    complete base objective.
13. For FR-1042-AC-35, run `>= rational(1,3)` and `>= rational(3,8)` over
    the cyclic retry model `R` (fair minimum `3/8`) with `max_rational_bits`
    1, `max_precision_bits` 16 and `max_states` 4 and 100. Then lower the
    emitted `upper`'s `s` to value and rank 0, and separately `t`'s rank
    alone to 0, and check each forged document.

Tag the AC-17 assertions `#[trace("TC-3212", "FR-1042-AC-17")]`; tag each
other assertion `#[trace("TC-3212", "FR-1042-AC-n")]` for its criterion.

## Expected Results

- Step 1 enforces the supplied claim-side role. Step 2 accepts the Maximum
  `upper` claim-side document for Every AtMost, refuses the Minimum document
  for that claim with objective mismatch, rejects the Maximum `lower`
  counterpart with `wait` as `RankBroken`, and accepts it with `go`; the
  omitted policy retains the first satisfying full-product action.
- Step 3 settles `proved`, `ValueBounds` with `exploration: Partial`, upper
  1 and no counterpart; its documents are replay-accepted, while either
  mutation prevents proof.
- Step 4 accepts the sound subset lower and its full-product counterpart;
  the value mutation rejects `InequalityFails`.
- Steps 5 to 8 settle `proved`, `ValueBounds` enclosing the exact values 2,
  1/2, 1/2 and 5/12 respectively, and each claim-side bound meets its
  threshold. Each document is accepted by the separate checker and a
  one-value mutation is rejected.
- Step 9 settles `proved`, `ValueBounds` enclosing `3/80`, with the lower end
  at least 0; each shifted document is accepted by a separate checker. The
  mutated `lower.values[K0] = 1/16` document is rejected `InequalityFails` at
  `K0`.
- Step 10 settles `proved`, `ValueBounds` enclosing `10999/11000` with the upper
  end at most `0.99999`.
- Step 11 settles `proved`, `ValueBounds` enclosing `-17/30` with the upper
  end below 0; the claim-side `upper` and the counterpart `lower` are each
  accepted by the separate checker.
- Step 12 accepts both sides for each base in the separate checker. Each
  changed lower value is rejected; the profile-specific ranking shape is
  preserved, and bounded fairness remains in the base objective.
- Step 13 settles `proved`, `ValueBounds` enclosing `3/8` with the lower end
  meeting each threshold; each forged `upper` is rejected `RankBroken` at the
  lowered state.

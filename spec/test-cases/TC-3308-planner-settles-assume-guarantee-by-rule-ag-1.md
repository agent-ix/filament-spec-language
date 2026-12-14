---
id: TC-3308
title: "Planner settles assume-guarantee by rule AG-1"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-530
    type: verifies
---
# TC-3308: Planner settles assume-guarantee by rule AG-1

## Description

Verify FR-530-AC-19 to FR-530-AC-24 over native packages compiled from source
and FSpec FR-492 requests built from independently produced premise results.

## Test Procedure

Compile FSpec TC-2123's `M`, `A`, `B` and composition `S` as native packages
and produce each component guarantee's result by running its own item. Then:

1. Compile `S` with no `guarantee` member, then with `guarantee PA::Bounded;`
   twice, under each of the four rules, and read each emitted package back
   (FR-530-AC-19).
2. Settle `S`'s request with `documents` giving the digests of `start` and the
   Counter universe. Then, one per run: compile `B` with a `pre` clause on a
   model operation; change `documents`' `start` digest as a separate snapshot
   with the same reference label would; replace `PB::Capped` with a
   counted-window clause; make `PA::Bounded`'s item bounded with one domain
   bound different from `PB::Capped`'s item (FR-530-AC-20).
3. Replace `PA::Bounded` with `always holds(c.value <= 2)` and make slot 1
   `inconclusive`; then make slot 0 the liveness guarantee
   `eventually holds(c.value = 3)` under no fairness, its item selecting
   `stutter_closure`, and supply its `refuted` result whose lasso loop is the
   one-step closure stutter (FR-530-AC-21).
4. Settle the positive request with every premise result `certified` and read
   `discharge`; add an `environment` member used as an assumption and settle
   again; then point the `discharges` entry at a pool entry that is not
   slot 0's result (FR-530-AC-22).
5. Make `PA::Bounded` conditional on (`weak`, `Op`, `whole`) and supply only
   (`weak`, `Op`, `each`); then add an `environment` scheduling constraint
   (`strong`, `Op`, `each`) (FR-530-AC-23).
6. Select the powerset profile for a two-guarantee cycle in which one
   liveness guarantee holds only under its peer's supplied fairness; supply a
   round-0 `refuted` lasso that does not satisfy that fairness; then a round-0
   `refuted` safety result that replays on the shared subject
   (FR-530-AC-24).

Compile an unrelated supported clause in the composing package and settle it
in every run.

## Expected Results

1. `invalid_model_binding`/`malformed-declaration` and
   `invalid_model_binding`/`conflicting-binding` naming both members, at S3
   and on read-back, under every rule; no item or slot.
2. `proved` for the positive request; each mutation `unsupported`, form
   `assume-guarantee`, `reason` `subject`, `subject`, `item-kind`, `extent`,
   before any slot is read.
3. `refuted`, `decisive-counterexample`, slot 0's counterexample, no
   `mismatch`, no `cause`; then `inconclusive`, `premise-unproved` naming slot
   0 with `result` `refuted`.
4. Every `discharge` member FR-530-AC-22 lists, `run.digest` equal to the
   independently computed digest, certification `uncertified`, also with the
   environment member, which appears with its digest in
   `discharge.environment` and in `conditional_on`; the
   substituted pool entry refused `invalid-value` at the entry.
5. `refuted` with a `weaker` mismatch; then no mismatch, the environment
   constraint listed in `fairness`.
6. The first round adds no guarantee and a later round proves the guarantee;
   the replayed safety refutation settles `refuted`.

The unrelated clause settles unchanged in every run.

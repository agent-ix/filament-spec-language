---
id: TC-629
title: "Window aggregates evaluate exactly over past windows and keep the temporal layer Boolean"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-194
    type: verifies
---
# TC-629: Window aggregates evaluate exactly over past windows and keep the temporal layer Boolean

## Description

Verify aggregate evaluation under both profiles, nearest-rank quantiles, insufficient data, the window-value limit, S3 refusals, and the Boolean temporal input.

Scope: FR-194-AC-1 to FR-194-AC-12 and FR-194-AC-14 to FR-194-AC-17.

## Test Procedure

Fixtures: the timestamped response trace of FR-194-AC-1; event-position traces of FR-194-AC-2; a sparse trace with three responses; a dense trace of 20 values; the event-position `x` traces `2, 1, 0, 4` and `1, 0, 2, 3`.

1. Evaluate the quantile clause at `0.95` and `0.9`, and with threshold `0.005 s`.
2. Evaluate the `count`, `fraction`, `sum`, `min` and `max` terms of FR-194-AC-2.
3. Evaluate with `min_count 5` over the sparse trace and with `max_window_values` 10 over the dense trace; inspect the bound and typed stop.
4. Evaluate the `sum of 6 / e.x`, guarded sum, undefined-filter `count` and undefined-predicate `fraction` terms of FR-194-AC-5, their expressions checked standalone under `CheckMode::Kernel`, at every position and read the clause result and the atom at position 3, with and without `min_count 5`, and at `past[2, 3]`.
5. Evaluate the trace `1, 0, 2, 3` of FR-194-AC-6 with and without `max_window_values` 2; inspect the atom at position 3 and its oldest-first evaluation order. Inspect the filter result over a 20-position window that rejects 10 positions.
6. Check the four refused clauses; compare horizons; read the tl-mltl input and a holding result.
7. Check each FR-194-AC-7 clause and read each refusal's code, cause and locus.
8. Check each FR-194-AC-8 clause and read the full ordered list of refusals.
9. Check `count over past[0, 9] >= 1` beside the same term written `min_count 1`, compare the checked terms and the node ids of two clauses that differ only in that spelling, and evaluate both over a one-event trace; evaluate FR-194-AC-9's filtered `count` without `min_count` and the `min_count 2` count over `x` values `1, 2`.
10. Over `x` values `1, 2`, evaluate FR-194-AC-10's `count` and `sum` terms with `min_count 0` and the `count` without it at position 1; check the `min`, `max`, `fraction` and `quantile` terms with `min_count 0`.
11. With FR-194-AC-11's model `M` and units, check and evaluate the `sum`, `min`, `max` and `quantile 0.5` terms of `e.latency: Quantity<M::ms>` over `latency` values `5, 1, 4` at position 2, the `sum` with threshold `1 M::s`, the filtered `sum ... where holds(e.latency > 9 M::ms) ... min_count 0 = 0 M::ms`, and the `sum` with thresholds `10 ms` and `10 s`.
12. With FR-194-AC-12's `Lc`, check each of the four terms of `convert<Lc>(e.d)` with thresholds `5 m` and `5 s`, the `sum` of `e.d` with threshold `convert<Lc>(5 m)`, and the converted-back sum over `d` values `2, -1, 3`, read at position 2.
13. Over events stamped 0, 5000 and 10000 ms, evaluate FR-194-AC-14's four `count` windows at position 2, and the event-position `count over past[1, 3]` at position 4 of five positions.
14. Over three events stamped 7 ms with order keys 1, 2, 3 listed as 3, 1, 2, evaluate `count over past[0 ms, 0 ms]` and its `>= 3` atom at each position; repeat with another listing order.
15. Run FR-194-AC-13's unit over AC-1's trace with watermark 19 and completeness through 9, then through 19; add `min_count 30` and run through 9 and through 300000; run the first input on the carried route.
16. Run FR-194-AC-13's unit over AC-1's trace with the response at 18 ms missing its `latency`, complete through 300000.

Tag the tests `#[trace("TC-629", "FR-194-AC-n")]`.

## Expected Results

- Step 1: false, true, and the same with `0.005 s`.
- Step 2: windows 0 to 4 and 6 to 15; `3/4`; 7, 1, 4.
- Step 3: `Undefined(InsufficientData{3, 5})`; a typed stop naming `max_window_values`, bound 10, needed amount 11 and the aggregate locus.
- Step 4: clause result `UndefinedEvaluation{where: position 2, cause: division-by-zero}` (category violation) for the plain sum; at position 3 the unguarded sum, the undefined filter and the undefined predicate read `Undefined` with `division-by-zero`, also under `min_count 5`; the guarded sum is `10.5` and true, and `Undefined` with `InsufficientData{3, 5}` under `min_count 5`; at `past[2, 3]` the sum `9` true, count `2`, fraction `1`.
- Step 5: clause result `UndefinedEvaluation{where: position 1, cause: division-by-zero}`; the atom at position 3 reads `Undefined` with `division-by-zero`, never a limit stop, after visiting positions 0 and 1 oldest first. A filter that rejects 10 positions still evaluates the required 20-position window.
- Step 6: all refused; equal horizons; a Boolean signal; `tested` with `Observed`.
- Step 7: each code, cause and locus FR-194-AC-7 names, the two-fault clause reporting both in source order.
- Step 8: exactly the refusals FR-194-AC-8 lists, in that order, and no others.
- Step 9: equal terms with `min_count` 1 and one node id, each atom `true`; `Undefined(InsufficientData{0, 1})` at position 1 for the filtered count; `Undefined(InsufficientData{1, 2})` at position 0 and `true` at position 1 for `min_count 2`.
- Step 10: `true`, `false` and `true`, never `InsufficientData`; `Undefined(InsufficientData{0, 1})` without `min_count`; `invalid_package`/`invalid-value` at `0` for each of the four other terms.
- Step 11: value type `Quantity<M::ms>` over the package unit's node and the values `10`, `1`, `5`, `4` of `M::ms`; `true` with the threshold `1000` of `M::ms`; `true` for the filtered sum; `ill_typed`/`unit-mismatch` at `10 ms` and at `10 s`.
- Step 12: one `ill_typed`/`type-mismatch` at `convert<Lc>(e.d)` per term with `5 m`, and that refusal then `ill_typed`/`unit-mismatch` at `5 s`; `ill_typed`/`type-mismatch` at the threshold; the converted-back sum checks, is `4 m` and the atom is `true`.
- Step 13: 2, 1, 1 and 2; 3 over positions 1 to 3.
- Step 14: 1, 2, 3, with the `>= 3` atom true only at position 2, for every listing order.
- Step 15: `pending-window` with deadline 300000 and the atom at 19 two-valued (`IncompleteInput`); `violated`, exit 10; no `InsufficientData` through 9, `InsufficientData{20, 30}` through 300000; the carried route gives the same results.
- Step 16: `MissingValuation` at position 19 and an `indeterminate` result with reason `MissingValuation`.

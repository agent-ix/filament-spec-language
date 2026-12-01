---
id: TC-1269
title: "The clause run reports typed consequent source events"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-109
    type: verifies
---
# TC-1269: The clause run reports typed consequent source events

## Description

Verify `fsl_replay::spine::run_clause`'s `consequent_source_events` over
nested Boolean clauses, quantified and called-function clauses, runs without
a truth, and temporal runs.

Scope: FR-109-AC-11 to FR-109-AC-13 and FR-109-AC-15 to FR-109-AC-17;
native recording is additionally checked against FR-107-AC-21 to AC-23.

## Test Procedure

1. Run `NoCycle`-shaped clauses whose bodies nest `implies` under `and`, `or`,
   `not` and `implies`, with true and false antecedents from literals and from
   the snapshot; compile the same source independently and read the checked
   graph's source-map regions of each `implies` node and its consequent.
2. Run a `forall`, an `exists` and a function-calling body.
3. Run with a zero work budget; a `Function` selection; a temporal clause
   over a lasso that holds, one that is violated and a finite pending prefix.
4. Use `run_clause_observed` with explicit observation byte/work limits for
   forall/exists, map/filter comprehension, fold and seq; include duplicate
   elements, nested contexts, empty domains and quantifier early exits.
5. Observe repeated/nested local calls, calls inside binders, imported calls
   and selected dispatch precondition/body entries. Compare true owning
   occurrences and independently compiled source-map regions, and compare
   checked-source/admitted-package native recordings on supported routes.
6. Exhaust each observation allowance independently, test exact/one-short
   boundaries, missing attribution, and native early stops. At the minimal
   successful native budget run a large statically skipped implication tree
   and skipped binder/call trees with zero observation limits.

Tag the tests `#[trace("TC-1269", "FR-109-AC-n")]`.

## Expected Results

- Step 1: `Produced`, one event per `implies` node in pre-order, index equal to
  position, equal `package_id`, regions equal to the source map's, expected
  states; a clause with no implication is `Produced` and empty.
- Step 2: `Refused` with the under-binder or called-function code; truth
  unchanged.
- Step 3: `Unavailable`; `Unavailable`; `Refused(temporal-clause)` twice, then
  `Unavailable`.
- Steps 4/5: complete native expanded preorder streams, contiguous indices,
  exact occurrence/source attribution and distinct actual parent contexts;
  no unvisited elements or unentered callees. Ordinary entry refusals remain.
- Step 6: typed whole-stream observation/attribution refusal when expansion
  is required, never partial Produced; unchanged semantic charges, first
  stop, truth and witness. Every legacy Produced stream remains complete at
  zero observation allowance. No invented numeric limit default.

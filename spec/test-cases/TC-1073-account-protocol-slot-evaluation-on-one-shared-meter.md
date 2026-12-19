---
id: TC-1073
title: "Bound protocol-slot evaluation and preserve deterministic results"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-390
    type: verifies
---
# TC-1073: Bound protocol-slot evaluation and preserve deterministic results

## Purpose

Verify that protocol-slot calls obey named value, storage, live-frame,
search and deadline bounds and preserve deterministic results across repeated
and reader-backed calls.

## Procedure

1. Evaluate T twice with the default limits, then at a value/storage/live-frame
   bound exactly sufficient for the result and one unit below the needed size.
2. Evaluate C with a collection value exactly at its configured occurrence
   bound, then with one additional occurrence.
3. Evaluate registration, activation, trigger, retry and recovery slots under
   their own bounds, including the engine's exact attempt maximum.
4. Run each case through the in-process checked package and the admitted
   reader-backed package with identical inputs and bounds.

## Expected Results

- Repeated calls with the same package, slot, supply and deterministic bounds
  return equal typed results.
- A value at its bound completes; a value exceeding the bound returns a stop
  naming the setting, bound and needed amount, with no partial value.
- Live-frame and retained-storage limits stop before exceeding their bound.
- The engine enforces its discrete attempt maximum including the initial
  attempt.
- Reader-backed and in-process routes agree on completed semantics and
  deterministic value/search-limit outcomes.

---
id: TC-1422
title: "A linked protocol's step view labels every fsl-eval step and never truncates"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-578
    type: verifies
---
# TC-1422: A linked protocol's step view labels every fsl-eval step and never truncates

## Description

Verify the step view's labels, final states, assumptions, unsupported
constructs and state limit. Exercise refinement projection, concrete
lifting and exact verification on the same system.

Scope: FR-578-AC-1 to FR-578-AC-4 and FR-578-AC-7 to FR-578-AC-10.

## Test Procedure

1. Build the view of a protocol of sends, receives and a choice; compare
   the steps out of its initial state with the `fsl-eval` system's
   successors; build it twice. Build the view of a `parallel` protocol.
2. Read its final states and assumptions; build the protocol system and
   read its FR-148 assumption set.
3. Build the view of a protocol activated `on each`, of one with a
   replicated role, and of one with a text step binder.
4. Build the view of the first protocol with a state limit one below its
   reachable state count, then at that count.
5. Build the view of a protocol whose send constraint divides by zero at
   the initial state, of a `tso` protocol with five stores in one thread,
   and of a protocol with two sends of one name in two choice cases.
6. Use the FSL `worked` fixture with `exactly-once-premise`, the
   `CANCELLED` branch and an empty shipping branch (narrow). For spinning
   replace only shipping with an unbounded `repeat Spin by Seller` whose
   guard is true and whose body sends `PickIt` then receives `PickedUp`
   on `Pick`. Keep both Boolean payloads. Make `Order` and `Cancelled`
   visible. Build the refinement views at limits 8 and 11 respectively
   and one below each, then expose `Pick`. Build the exact views at
   those same limits. Compare the graph against ordered system successors
   grouped by cycle key. Repeat the admission and refusal controls of
   steps 1–3 and 5, including hidden steps. Check SC, TSO and RA.
7. Follow the accepted order into spinning's hidden shipping loop.
   Put a complete `PickIt`, `PickedUp` round in the stem, then take
   the same pair as the cycle. Lift and separately verify the resulting
   concrete steps. Use the combined edge count as `max_steps`, then
   lower it by one. Separately offer a concrete run one step over the
   bound with the original edge list.
8. After successful replay, replace only the hidden ordinal-1 send with
   a clone using `carrying(None)`. Check that transition identity is
   unchanged and that the original has a send record while its clone
   has none. Replay this walk. In a separate copy substitute the stem's
   ordinal-0 send for the cycle's ordinal-1 send. Replay the original again.
   Also change a delivery, drop a step, supply an out-of-range edge,
   start away from an initial state, disconnect the stem, move the split
   to another position and past the end, and offer empty, open and
   visible cycles separately. Keep all these lengths within the bound.

Tag the tests `#[trace("TC-1422", "FR-578-AC-n")]`.

## Expected Results

- Step 1: each step carries its kind, a node exactly when its transition
  names a control, a channel node exactly on `send` and `receive`, and its
  own binder record; the fork carries no record; the initial steps equal
  the successors in order; the two views are equal.
- Step 2: final states are non-empty with no step leaving one; the
  assumptions are equal.
- Step 3: `Unsupported` naming the clause, the role, and
  `UnenumerableRecord`, with no steps.
- Step 4: refused `StateLimit` naming the limit; then a view.
- Step 5: refused `Undetermined` at the initial state, `Cut`, and
  `UnnamedNode` naming the shared name's path.
- Step 6: narrow yields 8 states and 10 edges, spinning 11 and 14.
  Both parallel `finish` edges survive. Only spinning has the reachable
  internal shipping cycle. Exposing `Pick` changes its labels to send and
  receive on that checked channel. Initial and final indices, assumptions
  and each successor agree with the projection. At 7 and 10 the views
  refuse `StateLimit` naming the supplied limit. Exact narrow at 8 and
  exact spinning at 11 still refuse. The unsupported, cut, undetermined
  and unnamed cases give the same outcomes as the exact view.
- Step 7: the first pair uses message ordinal 0 and the next uses 1.
  The split remains after the first pair. The cycle closes on full cycle
  keys despite distinct concrete keys. Verification succeeds at the bound.
  Both lift and replay refuse excessive lengths with `StepLimit` naming
  the supplied bound, including the overlong concrete run on replay.
- Step 8: each alteration gives `InvalidPath`, including the missing
  record despite equal identity and the consumed ordinal despite equal
  projected label and target. The unchanged run still replays successfully.
  A system stop remains `Exploration`.

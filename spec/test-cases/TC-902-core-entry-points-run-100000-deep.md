---
id: TC-902
title: "Core entry points run 100,000 deep on a small stack"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-356
    type: verifies
---
# TC-902: Core entry points run 100,000 deep on a small stack

## Description

Verify that every public entry point of the qualified core takes a
100,000-deep input on a small stack and that the core never grows the stack.
Verify the additional fsl-analyze entry points FR-356 Behavior 10 lists.

Scope: FR-356-AC-5, FR-356-AC-8, FR-356-AC-9, FR-356-AC-11.

## Test Procedure

Run the procedures on a thread spawned with a 512 KiB stack.

1. For each public entry point of the S0 to S4 checker, the prove path and
   the certificate checkers, run a 100,000-deep input (a sum, an `else if`
   chain, nested `let`s or a nested `Option` type, as the entry point takes)
   under limits raised to fit.
2. List the dependencies of every crate in the core, on its own and in the
   resolved workspace build, and verify none reaches `stacker`.
3. For each route FR-356 Behavior 10 lists (monitor generation
   (`spec_from_plan`), the exact finite-horizon decision
   (`decide_bounded_event`), the recording check (`assess_recording`), the
   statistical idle-clock route (`monotone`), the analysis request, the
   statistical window, the operation-contract simulation, the zone-check
   liveness numbering and the SMT certificate checker), run a deep input shaped to
   each recursion edge reachable from its public entry point, under limits
   raised to fit, at the depth Behavior 10 states for it (100,000 for all but
   the analysis request, the statistical window, the operation-contract
   simulation and the zone-check liveness numbering); a route whose test states
   a lower depth and the super-linear cost that sets it runs that depth.
4. For each walk of FR-356 Behavior 11 (in `fsl-eval`, `fsl-analyze` and
   `fsl-semantics`), compare it with the recursive body it replaced, kept as
   a test oracle, on generated inputs; then run it over an input 100,000
   deep, or at the lower depth its test states with the super-linear cost
   that sets it. For post-condition reads and target discovery, compare
   complete `TimedSystem::steps` successor records with the recursive chain
   bodies, and require node-visit counters to show that the deep route
   reaches its whole chain. For nested options that model documents cannot
   represent, use the in-module witnessed-read and decode tests on the same
   small stack. Check both decode's 100,000-layer malformed-leaf refusal
   and its 100,000-layer successful reconstruction. Compare the digital
   guard constraint walk with its recursive pre-order on branching families,
   then collect every constraint through 100,000 nested families.

## Expected Results

- Step 1: each entry point returns its result.
- Step 2: no core crate depends on `stacker` directly or through a feature.
- Steps 3 and 4: each entry point returns its result after its walk has
  descended the whole input; a limit outcome fails the step. Recursive and
  iterative walks give the same result, refusal and side-effect order on each
  generated input.

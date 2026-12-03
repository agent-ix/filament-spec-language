---
id: TC-3303
title: "Protocol partial-order reduction preserves verdicts and replays refutations"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-162
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-160
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-216
    type: verifies
---
# TC-3303: Protocol partial-order reduction preserves verdicts and replays refutations

## Description

Exercise protocol partial-order reduction on both the source-checker and
package-checker routes. Check a hand-derived proof result, exact candidate
closure through a disabled protocol identity, a concrete refutation with a
non-vacuous replay, and pre-expansion refusals.

Scope: FR-162-AC-6 to FR-162-AC-11, FR-160 settlement and replay, and the
FR-216 footprints used to select candidates.

## Test Procedure

Use one finite model with two cells `a` and `b`, each initially at `v = 0`,
and two protocol branches. `attempt(A)` increments only `a.v` and
`attempt(B)` increments only `b.v`; each branch runs its attempt once and
then takes a side-effect-free event before terminating. The event keeps the
attempt from ending the branch, since an attempt that ends a branch writes
the shared parallel disposition and is dependent with the other branch's
terminal attempt (FR-216). The two attempts have checked, independent FR-216
read/write footprints. There is no fairness condition or state constraint.
Run this fixture through both the source-checker route and the package-checker
route, each once with partial-order reduction and once without it.

1. For the independent-attempt fixture, check the invariant
   `always holds(a.v <= 1)` on both routes and record each attempt's
   visibility, stored product states and the settled proof basis. The claim
   reads `a.v`, so `attempt(A)` is visible and `attempt(B)` is invisible.
2. At the initial state of the candidate-closure fixture, make `attempt(A)`
   and `attempt(B)` enabled and independent as above, with each branch still
   running at its attempt. Add an `attempt(C)` on
   a third branch that is disabled while `a.v = 0` and enabled when `a.v = 1`.
   Its checked enabling footprint reads exactly `(a, v)` plus its own
   protocol control location `ctl(C)`. Inspect the exact footprints, the
   candidates seeded by `attempt(A)` and `attempt(B)`, and the selected ample
   set.
3. For the violating fixture, use the same initial state and enabled attempts,
   with the claim `always holds(a.v = 0)`. Check both routes with
   partial-order reduction and replay the concrete counterexample from the
   initial state.
4. For each route, select symmetry on the protocol fixture. Separately select
   partial-order reduction on a protocol fixture whose PT-2 preservation row
   is false. Record the number of expanded product states for both refusals.

Tag each test `#[trace("TC-3303", "FR-162-AC-n")]` for the criterion it
asserts, and tag replay assertions to `FR-160` and footprint/candidate
assertions to `FR-216` as applicable.

## Expected Results

- Step 1: the hand-derived result is `Holds` on each route because `a.v`
  starts at 0 and branch A increments it exactly once; the claim does not
  read `b.v`. `attempt(A)` is visible and `attempt(B)` is invisible. Both reduced
  runs settle
  `Proved{Reduced{[PartialOrder{BreadthFirstRevisit}]}, Uncertified}`;
  both unreduced runs settle `Proved{Exhaustive, Uncertified}`. Each reduced
  run stores fewer product states than its corresponding unreduced run.
- Step 2: `attempt(A)` writes exactly `(a, v)`, `attempt(B)` writes exactly
  `(b, v)`, and disabled `attempt(C)` has the stated enabling footprint.
  `attempt(A)` affects that enabling footprint; `attempt(B)` does not. Per
  FR-156, the candidate seeded by `attempt(B)` is `{attempt(B)}`; the
  candidate seeded by `attempt(A)` is `{attempt(A), attempt(C)}`. Since the
  claim reads `a.v`, only `attempt(A)` is visible. When all successors through
  `attempt(B)` are fresh, the selected ample set is `{attempt(B)}` by the
  minimum-size rule.
- Step 3: each route settles `refuted`, `decisive-counterexample`. The
  counterexample prefix is exactly `[fork(Both), attempt(B), attempt(A)]` in
  that order. `attempt(B)` leaves `a.v = 0`; the final `attempt(A)` reaches
  `a.v = 1`. Replay from the initial state succeeds and confirms the claim
  violation.
- Step 4: selecting symmetry settles V-8
  `unsupported-requested-capability`, naming `symmetry`; selecting
  non-preserving partial-order reduction settles `ReductionNotPreserving`.
  Both refusals occur before expansion and each reports zero expanded product
  states.

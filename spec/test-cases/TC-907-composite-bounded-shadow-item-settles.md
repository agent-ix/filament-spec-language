---
id: TC-907
title: "A composite equality-parity claim settles Diverged, Agrees or refused when falsified, and by rows V-1 to V-5 when verified"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-358
    type: verifies
---
# TC-907: A composite equality-parity claim settles Diverged, Agrees or refused when falsified, and by rows V-1 to V-5 when verified

## Description

Verify both entries of FR-358. Both recompile the original proving context,
select the claimed equality node, derive the operand
domains and positions, refuse defective bounds ahead of any settlement, and carry the obligation identity on
every outcome, the full claim (the observation too). `replay_composite_parity` compares exact equality and the
completed equality result with the retained shadow, and never settles `Refuted`.
`settle_verified_shadow` applies the explicit Kani cover status and derived
position coverage, then settles by rows V-1 to V-5 for every CG FR-028-AC-17
strength.

Scope: FR-358-AC-1 to FR-358-AC-9.

## Test Procedure

Use FR-358's unit and its names `E`, `N`, `B`, `f`, `g`, `h` and `k`. Build
each request from the unit's spine compile. Unless a step says otherwise,
each request carries an `obligation_identity` that the replay carries unchanged.

1. Falsified, row F-7, with `refinement: Exhausted`, at `E`, with operands
   `Q { x: 1, s: [2] }` and `Q { x: 1, s: [3] }` and `native` `Completed`
   (then `Refused`): replay with the shadow `{ equal: true }`; with the
   opposite verdict; and with the
   exact outcome. At `N`, replay with an agreeing shadow.
2. Falsified, rows F-2 to F-6, each with an agreeing shadow:
   - F-2: at `E` with `native` `ExecutionFault`, then each `Incomplete`
     cause: deadline, cancellation, storage, value and search; repeat each
     with left `x: 12`, with value/storage bounds too small to admit the
     operands, under value/search/storage bounds too small for exact
     evaluation and with `refinement: CeilingReached`.
   - F-3: at `N` with right operand `Q { x: 2, s: [] }`; at `E` with left
     `x: 12`, with `refinement: CeilingReached`.
   - F-4: at `E` with value/storage bounds too small to admit the
     operands, with `refinement: Exhausted` and again with `CeilingReached`.
   - F-5: at `E` with value/search/storage bounds too small for exact evaluation, with
     `refinement: Exhausted` and again with `CeilingReached`.
   - F-6: at `E` with `refinement: CeilingReached`, admitted operands, a
     `Completed` native and enough limits.
3. Both entries, at `E`: call with an undeclared
   `function` replay target; with a `node` the package does not hold; with
   the node of `h`'s body while the `function` replay target names `f`; with `operator`
   `NotEqual`; with an `occurrence` the node does not have in `f`'s body and
   with one of another function.
4. Verified, `success_checks` 4 and `cover_status: Satisfied`: at `E` with
   `Exhausted` and `B`; with `[-1, 10]` on the first `x`; at `N` with
   `Exhausted` and `B`'s left half; at `k` with `DeclaredDomain`s of
   cardinality 5 on each `s` and harness cardinality 5 and `[0, 9]` on each
   element; at `c` (FR-358-AC-4's enum unit) with `Exhausted` and
   `Variants { Blue, Green, Red }` on each operand.
5. Verified, `success_checks` 4 and `cover_status: Satisfied`:
   `NotExhausted` with `B`; `Exhausted` with cardinality 2 on one `s`; with
   `[0, 8]` on one `x`; with no bound on one `x`; with an empty list at `E`;
   at `h` with harness depth 3; at `k` with harness cardinality 5 and no
   `DeclaredDomain`; at `c` with `Variants { Green, Red }` on `a` and every
   variant on `b`; at `t` (FR-358-AC-5's unit, with a `Text[0, 4]` leaf) with
   `Exhausted` and bounds covering each `x`.
6. Submit `VerifiedShadow` inputs with `cover_status: Satisfied`:
   `refinement: Disagreed` with 4 checks and `B`, and with 0 checks and an
   empty list; `CeilingReached` with 4 checks and with 0; `Exhausted` with 0
   checks and `B`. Also submit an input with `cover_status: Unsatisfied`, 4
   checks, `Exhausted` and `B`.
7. Verified at `E`, with `cover_status: Satisfied`, 4 checks and again with 0,
   each with `Exhausted`: `B` plus a bound keyed at path `[7]` of the first
   parameter; two bounds on one `x` key; an `IntegerRange` bound keyed at an
   `s`; and a request `DeclaredDomain` keyed at an `x`. At `c`: a `Variants`
   bound naming `Purple`; and a request `DeclaredDomain` over `a`.

8. Falsified, row F-1, with `refinement: Disagreed` at `E`: replay with a
   diverging shadow; with an agreeing shadow; with left `x: 12`; with
   `native` `ExecutionFault`; with limits too small for the exact
   evaluation.

9. Occurrences, at `d(a: Q, b: Q): Boolean { (a = b) and (a = b) }`: each
   of the node's two occurrences, under its own identity, through both
   entries.
10. (Retired with the identity tie.)
11. Full claim: for each outcome of steps 2 and 3 and of rows V-1 to V-5,
    `report.claim()` equals the identity built from what was sent, and
    equals no identity built from a changed `shadow` verdict, `native`,
    `refinement`, operand, `success_checks` or `cover_status`.
12. `ReplayLimits`: a request whose S1 limit is above the default
    `replay.input_bytes` refuses `LimitAboveReader` through both entries
    under the default and settles when the limit is raised.
13. Replay a falsified request with the replay target replaced by
    `frame_operation` (`Config::ConfigVersion`, `attemptUpdate`), and by
    `state_clause` (`VersionAdvances`).

Tag each test `#[trace("TC-907", "FR-358-AC-N")]` for the criterion it
backs.

The `k` cases of steps 4 and 5 have no
source form (the grammar takes only `K<T>[min, max]`), so the unbounded
`K<T>` position derivation and coverage are tested directly, over each of
`Sequence`, `Set`, `Bag` and `OrderedSet`.

## Expected Results

- Step 1: `Diverged` (`Failed`, internal failure) for the first two
  shadows, and `Agrees` (`Inconclusive(ScalarAgrees)`, holding a
  `CompositeEquality` claim and an `Equality` outcome) for the third and
  at `N`, where the exact verdict is the negation of `Equal`'s. No case
  settles `Refuted`.
- Step 2:
  - F-2: an `ExecutionFault` settles `Failed`; deadline, cancellation and
    storage stops preserve their common stop; value/search stops compare by
    their common stop fields.
  - F-3: `RefusedInput` at index 1, then at index 0 twice (each
    `Inconclusive(ReplayRefused(invalid_runtime_input))`).
  - F-4: `Incomplete { stage: Admission, stop: StopRecord }`, naming the
    owner setting, bound and needed amount, for both cases.
  - F-5: `Incomplete { stage: ExactEvaluation, stop: StopRecord }`, naming
    the owner setting, bound and needed amount, for both cases.
  - F-6: `Incomplete { stage: RefinementCeiling, stop: StopRecord }`.
    The F-4, F-5 and F-6 reports differ in
    their stage.
- Step 3: in order, `UnknownFunction` (`missing-name`), three `ScalarIdentity`
  (`invalid-request`) refusals each with its own cause and two
  `ScalarIdentity::Occurrence` refusals. Each report carries the full claim.
- Step 4: with `cover_status: Satisfied`, `Proved { basis: Checks { success_checks: 4 }, certification: Uncertified }`, success, with wire basis `bounded-proof` and the Kani backend named, for each (row V-4).
- Step 5: `Tested`, success and never `Proved`, for each (row V-5).
- Step 6: `Failed` for both `refinement: Disagreed` calls (row V-1);
  `Incomplete(ResourceExhausted)` for both `CeilingReached` calls (row
  V-2); `Inconclusive(KaniVacuousProof)`, with no proof basis or certification
  and cause `kani_vacuous_proof` for both the zero-check case and the
  `cover_status: Unsatisfied` case (row V-3).
- Step 7: each refuses with no settlement row, at 4 checks and at 0, naming
  the key.
- Step 8: `Disagreed` (`Failed`, never `Refuted`) for each case.
- Step 9: `Agrees` for both occurrences through the falsified entry and
  `Proved` through the verified one.
- Step 10: none; retired.
- Step 11: equal for the sent claim and unequal for each changed member.
- Step 12: `LimitAboveReader` under the default, a settlement when raised.
- Step 13: `invalid_runtime_input`/`unknown-member` at `/replay/frame_operation` and `/replay/state_clause`, naming `replay_composite_parity` and `function` (FR-358-AC-9).

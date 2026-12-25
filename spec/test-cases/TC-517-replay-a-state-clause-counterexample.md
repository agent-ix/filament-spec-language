---
id: TC-517
title: "The replay facade replays a state-clause counterexample and keeps its identities"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-122
    type: verifies
---
# TC-517: The replay facade replays a state-clause counterexample and keeps its identities

## Description

Verify replay of a `WitnessEnvelope<StateClauseCounterexample>`: a clause
that evaluates `false` reproduces, a clause that holds or completes no value
is inconclusive, a precondition replays over its pre state alone, an unknown
`state_clause` name refuses before admission, and an admission failure
settles no result.

Scope: FR-122-AC-1 to FR-122-AC-8.

## Test Procedure

Compile FR-108's ConfigVersion unit; build envelopes by hand for
`VersionAdvances` (an `Invocation` observation) and `ParentOrder` (a
`Current` observation, anchor `handler validate`, self `child`), taking each
clause node and `claim` occurrence for the envelope from the compiled
package, with the unit's source, the domain package and FR-108's
observation documents in the byte provision. For step 4, compile TC-466
step 3's `probe` unit (precondition `ReachesTarget`) and use its chain
`a -> b -> c` pre snapshot with a `PreCall` observation.

1. `VersionAdvances` over changed-version, on a `Witness`-arm and on an
   `Input`-arm envelope; `ParentOrder` over violating-parent.
2. `VersionAdvances` over unchanged-version; `ParentOrder` over
   healthy-parent; `ParentOrder` over violating-parent with the request's
   value limits stopping before evaluation.
3. `VersionAdvances` over changed-version with the request's
   `state_clause` naming `Absent`; with it naming `sameIdentity`.
4. `ReachesTarget` with `PreCall` over the chain's pre snapshot, `self`
   `a`, `target` `a`; with `self` `a`, `target` `c`. Form mismatches, each
   once with its documents in the provision and once without:
   `ReachesTarget` with an `Invocation` observation over the `probe`
   invocation; `VersionAdvances` with a `PreCall` observation;
   `VersionAdvances` with a `Current` observation over healthy-parent's
   snapshot.
5. `VersionAdvances` over forbidden-parent-change; over changed-version
   with its pre snapshot removed from the provision; `ParentOrder` over
   incomplete-population's snapshot.
6. Step 1's `VersionAdvances` envelope twice.
7. `VersionAdvances` over invocations whose post-state holds `child.versionNumber` -1 (pre 0, result `true`), `root.versionNumber` 1001 (pre 1000, `child` unchanged, result `false`), and whose pre-state holds `child.versionNumber` 1001; and over changed-version.
8. `VersionAdvances` over changed-version, the envelope's target
   `state_clause` `VersionAdvances`, with the request's replay target
   `function` `sameIdentity`; with `frame_operation`
   `{Config::ConfigVersion, attemptUpdate}`; with the request's
   `state_clause` `VersionAdvances` and the envelope's `ParentOrder`; each
   again with the request's source edited so it does not compile, and
   again with the source's byte-provision entry removed.

Tag the tests `#[trace("TC-517", "FR-122-AC-n")]`.

## Expected Results

- Step 1: `reproduced-with-evaluated-witness`,
  `reproduced-without-witness`, `reproduced-with-evaluated-witness`. Each
  payload carries FR-266-AC-2's decisive comparison record, each `Witness`-arm
  result holds it, and each
  result holds the evaluated `false`. Each
  result holds the sources, `package_id`, the request's `state_clause`, the
  envelope's `clause_node` and `occurrence_key`, and the identities of the
  invocation and both snapshots, or of the one current snapshot.
- Step 2: `inconclusive`, `Verdicts` (`violation`, `success`) twice, each
  holding the evaluated `true` and no compared record;
  `inconclusive`, `NoValue`.
- Step 3: `missing_declaration`/`missing-name` twice, each naming the target.
- Step 4: `reproduced-with-evaluated-witness`, holding the one pre
  snapshot's identity, no post snapshot, and `self` `a` and
  `target` `a`; `inconclusive`, `Verdicts` (`violation`, `success`); each
  form mismatch refuses `wrong_snapshot`/`wrong-observation` naming the
  clause kind and the form, with no admission, with and without its
  documents.
- Step 5: `ReplayRefusal`s holding `frame_violation`/`unauthorized-change`
  (naming `child` and `parent`), `unavailable_observation` and `Incomplete`
  `incomplete_population`/`incomplete-scope`. None settles a result.
- Step 6: equal results. `StateClauseCounterexample: FamilyPayload`
  compiles, the envelope has no string-keyed field, and a payload's
  `observation` is one of `PreCall`, `Invocation` or `Current`. The payload
  has no member naming the clause.
- Step 7: `reproduced-with-evaluated-witness` holding `false` and one range
  violation naming `child`, `versionNumber`, `[0, 1000]` and -1;
  `reproduced-with-evaluated-witness` holding `true` and one range violation
  naming `root`, `[0, 1000]` and 1001; `invalid_runtime_input`/
  `invalid-value` naming `child` and `versionNumber`; changed-version holds
  no range violation.
- Step 8: `invalid_runtime_input`/`unknown-member` at `/replay/function`,
  then at `/replay/frame_operation`, each naming the target,
  `replay_state_clause` and `state_clause`; `invalid-request` naming both targets; the same three refusals with the
  source that does not compile; `missing_import`/`missing-selection` for
  each with the provision entry removed.

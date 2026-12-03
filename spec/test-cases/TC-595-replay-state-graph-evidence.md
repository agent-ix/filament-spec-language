---
id: TC-595
title: "The replay facade replays witnesses, traps and path pairs through ModelSystem"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-170
    type: verifies
---
# TC-595: The replay facade replays witnesses, traps and path pairs through ModelSystem

## Description

Verify `replay_model_graph` on each `GraphEvidence` arm: reproduction,
disagreement, refusal, a stopped trap replay, and determinism.

Scope: FR-170-AC-1 to FR-170-AC-4, FR-170-AC-6 and FR-170-AC-8 to FR-170-AC-11.

## Test Procedure

Fixtures: the envelopes FR-168's worked examples produce, over ADR-022 §7's
units, and the edited envelopes FR-170-AC-3 and AC-4 name.

1. Replay `ReachesTwo`'s sampled and explored witnesses, with no sampler in
   the request.
2. Replay `ReachesThree`'s trap, `CanStillWin`'s trap and `InOneWay`'s path
   pair.
3. Replay the truncated witness, the trap whose stem ends at `Mid`, the path
   pair with equal sequences, and the `CanStillWin` trap in an envelope for
   its `from` variant.
4. Replay a witness with a step that is not
   enabled, one missing a path for an initial state, and one with an
   `initial` index of 1 over a one-snapshot subject; replay `ReachesThree`'s
   trap with `max_states` 2; replay one envelope twice.
5. Replay FR-170-AC-6's lasso witness, its broken variant and a product
   trap.
6. Replay `CanStillWin`'s trap at `Lost` and settle it; replay the same
   trap with its stem ending at `Mid`.
7. Over a timed subject, from source and from package bytes, replay an
   envelope with no timed reading, and one with a zone reading and no zone
   certificate.
8. On both source and package routes, replay with a `digital-clocks`
   reading over a closed timed subject: an empty witness for a predicate
   that is always true and an empty trap for a predicate that is always
   false. Repeat over subjects with strict `<` and `>` clock constraints
   in guards and nested guard families, and strict `<` time invariants, using witness,
   trap, undefined and path-pair evidence forms.
9. Write two state-graph envelopes with equal evidence over a universe and
   its reverse; replay one over the proved subject, and, from source and from
   package bytes, over the reversed universe, over no initial state and with
   a subject part of another kind.

Tag the tests `#[trace("TC-595", "FR-170-AC-n")]`.

## Expected Results

- Step 1: both reproduce.
- Step 2: the first explores 9 nodes and reproduces; the second re-executes
  `play, lose`, explores `{Lost}` and reproduces; the third reproduces.
- Step 3: each settles `inconclusive`, `Verdicts`.
- Step 4: three refusals with no result; a stopped replay result naming
  `max_states` and 2; equal results.
- Step 5: the lasso replays its loop; the moved loop entry refuses; the
  product trap goes to FR-181's replay.
- Step 6: the first explores `{Lost}`, reports node count 1, reproduces and
  settles `refuted`, `closed-scope` with no certificate checked; the second
  settles `inconclusive`, `Verdicts` naming `Won`'s state key as the
  first target node.
- Step 9: the subject parts differ; the proved subject replays; every other
  replay refuses naming `obligation_identity`.
- Step 7: each refuses `stale_dependency`/`content-mismatch`.
- Step 8: the closed subject's witness and trap reproduce on both routes;
  every strict-subject case refuses `stale_dependency`/`content-mismatch`
  before reading the evidence form and settles no result.

---
id: TC-521
title: "The explicit-state model checker proves, refutes and stops over model subjects"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-126
    type: verifies
---
# TC-521: The explicit-state model checker proves, refutes and stops over model subjects

## Description

Verify `check_model` on ADR-018 §6's worked example under both fairness
granularities, bounded clauses `on origin` and `on each`, an invariant,
deadlock detection, a mixed formula, every limit with its value, the second
phase at `max_depth`, `max_automaton_states`, and determinism.

Scope: FR-126-AC-1 to FR-126-AC-7, FR-126-AC-10, FR-126-AC-11, FR-126-AC-16 to FR-126-AC-19, FR-126-AC-26.

## Test Procedure

Fixtures: ADR-018 §6's ConfigVersion example unit and its shipped unit,
both with `attemptUpdate` framed `modifies self.versionNumber` (FR-154),
universe `{a, b}`, both versions 0, and the subject's `max_candidates` set
to 1,000,000 (TC-472's 1,000 would stop the example at its first expansion); the `Counter` unit (FR-124-AC-1); the
`Health` unit and its `Restless` variant (FR-126-AC-4).

1. The TP-4 claim under a weak `each` constraint and under a weak
   constraint with no granularity, over the example unit; under the weak
   `each` constraint over the shipped unit.
2. The TP-2 `on origin` variant and the TP-1 invariant over the example
   unit; the two TP-2 `on each` clauses of FR-126-AC-2 over `Counter`.
3. `DeadlockFreedom` over `Counter` with no `terminal` declaration and with a
   `When` member covering value 3; `always eventually holds(c.value = 0)`
   under infinite-trace.
4. The recovery-stability formula over `Health` and over `Restless`.
5. The TP-4 claim with no granularity with `max_depth` 2, with `max_depth`
   3, with `max_states` 2, with `max_transitions` 3, and with a `Cancel`
   handle already cancelled; `DeadlockFreedom` over `Counter` with a caller
   bound that stops evaluation in the `inc` precondition.
6. The `eventually[0,100]` formula over `Restless` with
   `max_automaton_states` 50 and with the default; a subject whose
   contract conjunction is refused, with no clause false and none
   undefined (FR-126-AC-6's test `TransitionSystem` over the `Counter`
   subject, whose initial state and expansions of values 0, 2 and 3 are the
   `Counter` subject's own and whose expansion of value 1, reached by `inc`
   from 0, records `ContractUndetermined` for `inc` with one `Refused`
   evaluation); `always holds(true)` over the `Counter` subject with `pre CanInc
   { q(2 - self.value) >= 0 }` (`q(x) = 6 mod x`, its body checked under
   `Kernel`) from value 2; a subject with an unbounded population root.
7. Step 1's first two requests, twice each.
8. The TP-4 claim with no granularity over the example unit with initial
   versions `a` 2 and `b` 0 (FR-126-AC-10);
   `always holds(mod_defined(c.versionNumber))` (FR-126-AC-11's
   `Kernel`-checked function) over the example unit with both versions 0 and
   with `a` 0 and `b` 1 (FR-126-AC-11).
9. The guarded `on each` clauses of FR-126-AC-16 over `Counter`: each from a
   test-built checked package carrying its `temporal_clause` node in the
   shape S4 emits (FR-337-AC-6), with its `when` condition read by the
   test's own letters.
   Then, from the same package form, the guarded TP-4 clauses of
   FR-126-AC-16: over the example unit, `eventually holds(c.versionNumber =
   2)` `on each` when `c.versionNumber = 1` under a weak `each` constraint and
   under a weak constraint with no granularity, then when `c.versionNumber =
   7` with no fairness, then with the condition undefined at version 1; over
   `Counter`, `always eventually holds(c.value = 0)` `on each` when
   `c.value = 3` and when `c.value = 7`. Replay the weak no-granularity lasso
   and the `Counter` stutter lasso by FR-128, then replay the first with the
   condition's letters reading false at every position.
10. The stutter-step clause of FR-126-AC-17 over `Counter`, then its
    counterexample replayed.
11. Step 1's weak `each` proof twice, comparing certificate order with the
    order FR-126 computes from the retained product graph; the `Fork` unit's
    `always eventually holds(f.phase = 1)` with no fairness constraint, then
    its certificate checked by FR-339's checker; FR-130-AC-5's mutex proof.
    Also run FR-126-AC-19's bound and candidate cases: `DeadlockFreedom` over
    `Counter` with a caller bound that stops its precondition, `always holds(c.value <= 3)` over the
    no-precondition `Counter` variant with a search bound that stops at position 0, and
    `DeadlockFreedom` over the example subject with `max_candidates` 1; repeat
    each with sufficient caller bounds or `expansion.max_candidates=1000000`.
12. A thousand distinct initial states under `max_states` 1 through the shared
    initial-set admission, counting generated roots and keyed states; assert
    that the second root is not constructed. A 2^40-combination
    clock-range set pulled three states deep; then two
    initial states under `max_states` 0 through `check_model`,
    `check_refinement` (three equal initial states) and the state-graph
    explorer, counting the states keyed. Run a protocol check with four
    distinct initial states and `max_states` 1 and count its root settlements.
    Repeat with a duplicate of the first root before the second distinct root.
    Place a typed construction failure on an admitted root and assert the
    original variant and location, then place it at or after the crossing
    root and assert `MaxStates` wins without constructing it. Run model checks with partial-order
    reduction and nontrivial symmetry, and sampled state-graph requests with
    and without symmetry, with distinct initial states past the limit. Run a
    state-graph request with four initial states within the budget and one
    sample per initial state. Count initial-state generation (FR-126-AC-26).

Tag the tests `#[trace("TC-521", "FR-126-AC-n")]`.

## Expected Results

- Step 1: `Holds{Exhaustive}` with 30 product states, the 15-state product of
  each bound instance; `Violated` with an
  empty stem and the three-step loop `(0,0) -upd(b)-> (0,1) -upd(b)-> (0,2)
  -upd(b)-> (0,0)` bound to `a`; `Violated` with
  the loop `(0,0) -upd(a)-> (0,0) -upd(b)-> (0,0)`, each step returning
  `false`.
- Step 2: `Violated` with a five-step prefix bound to `a`, on which `va` is never 2;
  `Holds{Exhaustive}`; `Holds{Exhaustive}`; `Violated` with the prefix
  `0 -inc-> 1`.
- Step 3: `Violated`, `kind: Deadlock`, prefix `0 -inc-> 1 -inc-> 2 -inc->
  3`; `Holds{Exhaustive}`; `Violated` with the stutter loop at value 3 and
  the stutter marker set.
- Step 4: `Holds{Exhaustive}`; `Violated` with a lasso on which `healthy`
  never holds at three consecutive positions.
- Step 5: `BoundReached{depth: 2}`; `Violated` with the AC-1 loop;
  `Stopped{ResourceExhausted, {MaxStates, 2}}`;
  `Stopped{ResourceExhausted, {MaxTransitions, 3}}`;
  `Stopped{Cancelled, None}`; `Stopped{ResourceExhausted,
  the bounded evaluator case returns `Stopped` with its common `evaluation_stop` record.
- Step 6: `Stopped{ResourceExhausted, {MaxAutomatonStates, 50}}` with an
  automaton-state count of 50 and no counterexample, then `Violated` with
  at least 101 consecutive unhealthy positions;
  `Undecided(UndecidedSuccessor)`; `Violated` with the empty prefix at
  value 2, `kind: UndefinedEvaluation`, cause `DivisionByZero`, at position 0;
  `RequiresBound` with no state explored.
- Step 7: equal outcomes and byte-equal counterexamples.
- Step 8: `Violated` bound to `a` with the one-transition stem
  `(2,0) -upd(a)-> (0,0)` and the three-transition loop
  `(0,0) -upd(b)-> (0,1) -upd(b)-> (0,2) -upd(b)-> (0,0)`, length 4;
  `Violated` bound to `a` with the prefix to position 2, `kind:
  UndefinedEvaluation`, cause division-by-zero; `Violated` bound to `a` with
  the prefix `(0,1) -upd(a)-> (1,1) -upd(a)-> (2,1)` at position 2.
- Step 9: `Violated` with the prefix `0 -inc-> 1 -inc-> 2`; `Holds{Exhaustive}`;
  `Violated` with the prefix `0 -inc-> 1 -inc-> 2 -inc-> 3`; `Holds` with the
  closure certificate of its explored product states, keyed `"each-when"`; `Violated`, `kind: UndefinedEvaluation` naming
  the activation at position 2. For the guarded TP-4 clauses:
  `Holds{Exhaustive}` with an accepted component certificate; `Violated`
  bound to `a` with the stem `(0,0) -upd(a)-> (1,0)` and the three-step
  `upd(b)` loop, length 4; `Holds{Exhaustive}`; `Violated`, `kind:
  UndefinedEvaluation` naming the activation at position 1; `Violated` with
  the prefix to value 3 and the terminal stutter loop; `Holds{Exhaustive}`.
  Both lassos replay to `reproduced-with-evaluated-witness`; with the
  condition false everywhere the replay settles `inconclusive`,
  `ReplayParity`.
- Step 10: `Violated` with the prefix `0 -inc-> 1 -inc-> 2 -inc-> 3`, a
  terminal-stutter loop at position 3 and length 4; then
  `reproduced-with-evaluated-witness`.
- Step 11: the weak `each` proof has closure and component states ascending by
  `ProductStateRef`, binding `a`'s components before `b`'s, with each binding's
  components in the computed order and byte-equal certificates across runs;
  the `Fork` result is `Holds{Exhaustive}` with components `(0,q0)`, `(0,q1)`,
  `(2,q0)`, `(1,q0)`, `(2,q1)`, `(1,q0)` carrying `MissingAcceptance` and the
  rest `Trivial`, accepted by the checker; the `UnfairStrong` entry lists
  `acq(1)` before `acq(2)`. `DeadlockFreedom` over `Counter` stops at the `inc`
  precondition with the common `evaluation_stop` record; the no-precondition
  `Counter` clause stops at position 0 without a counterexample or certificate;
  the example subject stops with `{MaxCandidates, 1}`. Each stop names
  the common StopRecord or `expansion.max_candidates`, and sufficient bounds
  allow the corresponding run to complete without that stop.
- Step 12: the shared admission refuses with `MaxStates` naming 1 after
  constructing and keying only the first admitted root; it refuses before
  constructing or keying the second distinct root. Pulling three states of
  the 2^40-combination set builds exactly three. Each of the three runs
  refuses with `MaxStates` naming 0 before constructing or keying any initial
  root (all roots are keyed under the default budget). The protocol check
  constructs one root before refusing the second distinct identity. An
  earlier duplicate consumes no additional slot. A fault in an admitted
  root keeps its variant and location. If the fault is at the crossing root,
  the already-reached limit refusal wins and the failing root is never
  constructed or settled. Reduced and sampled over-budget requests refuse
  before constructing the crossing candidate and draw no samples. The
  in-budget sampled request generates four states and retains the original
  witness indices.

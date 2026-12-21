---
id: TC-592
title: "EN-1 explores a state-graph subject once, labels it and tracks open nodes"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-167
    type: verifies
---
# TC-592: EN-1 explores a state-graph subject once, labels it and tracks open nodes

## Description

Verify the explored graph of ADR-022 §7's subjects, the open-node causes
under each limit and an undecided expansion, the deadlock-freedom item on
the same exploration, the reduction pre-check, the manifests, and
determinism.

Scope: FR-167-AC-1 to FR-167-AC-8.

## Test Procedure

Fixtures: ADR-022 §7.1, §7.2 and §7.3's units; the undecided subject,
§7.1's subject with universe `{a}` and the postcondition clause `post Guard
using v on Config::ConfigVersion::attemptUpdate { quotient(2 -
self.versionNumber) >= 1 }`, calling `function quotient using
v(divisor: Integer): Integer pure { 2 div divisor }`, whose body is checked
under `Kernel` (FR-495-AC-3), undecided at the expansion of `va = 1`,
whose candidate post-state has `va = 2`; an
undefined guard is not this fixture, because it refutes (FR-168); a subject with no initial
state; a subject with an unbounded population root.

1. Explore each §7 subject; request `ReachesTwo`, `ReachesThree` and the
   deadlock-freedom item over §7.1 together.
2. §7.1 with `max_depth` 1, and with `max_states` 3; the undecided subject.
3. The deadlock-freedom item over §7.2 with no `terminal` declaration; the
   subject with no initial state; the unbounded subject.
4. `possible`, `always possible` and `unique path` items over one subject
   with partial-order reduction selected; `possible`, `always possible` and
   `unique path` items with symmetry selected. Read the EN-1 and trace-monitor
   manifests.
5. Step 1's §7.2 request twice.
6. ADR-021 §7.1's `config_history` subject, the `ReachesTwo` instance `c = a`,
   first without symmetry and then with its admitted symmetry declaration.
7. Over §7.1's subject with universe `{a}`, explore FR-167-AC-7's
   constraint `Low` from `va = 0` and from `va = 1`; request `Absent`,
   `Bounded` and `Advance` as the constraint.
8. Over §7.1's subject with four independent objects and one initial state,
   run `workers` 1, 2, 4 and 64; repeat with `max_states` 3; also run with
   `workers` 0. The four-worker run has four successors to canonicalise at
   its first frontier state.

Tag the tests `#[trace("TC-592", "FR-167-AC-n")]`.

## Expected Results

- Step 1: 9 nodes and 18 edges, all closed; 4 nodes and 3 edges in order
  `Start`, `Mid`, `Lost`, `Won`; 5 nodes and 5 edges; one exploration
  counting 9 nodes.
- Step 2: `(1, 0)` and `(0, 1)` open `MaxDepth`, `(0, 0)` closed, end
  `Completed`; end `Stopped(StopRecord{cause: search-limit,
  setting: model_check.max_states, bound: 3, needed: 4})` with discovered
  unexpanded nodes open `NotExpanded`; the undecided node open
  `UndecidedSuccessor` and every other reachable node expanded.
- Step 3: violation at `Lost` with path `play, lose`; `NoInitialState`;
  `RequiresBound` with no node explored.
- Step 4: with partial-order reduction, `always possible` and `unique path`
  settle `ReductionNotPreserving` before their item expansion and `possible`
  is explored under POR. With symmetry, `possible` and `always possible` are
  explored over the quotient and `unique path` settles
  `ReductionNotPreserving`. The EN-1 manifest's `state_graph_forms` has
  `possible`, `always-possible` and `unique-path`, and the trace monitor
  manifest has no `state_graph_forms` member.
- Step 5: byte-equal graphs, labels and open sets.
- Step 6: 27 states without symmetry and 18 states under the stabiliser of
  `c = a`; every retained edge's target is canonical and its permutation
  maps the concrete successor to that target, with labels for `c = a`.
- Step 7: 2 nodes and 1 edge, then 1 node and none; `va = 1` open
  `ConstraintBoundary`; `NoDecision`, end `Completed`; each name refused
  before expansion.
- Step 8: byte-equal graph and item results for `workers` 1, 2, 4 and 64;
  the four-worker expansion uses four workers. With `model_check.max_states`
  3, all worker counts stop at three nodes and two edges, with nodes 0, 1 and
  2 open `NotExpanded` and the same `StopRecord{cause: search-limit,
  setting: model_check.max_states, bound: 3, needed: 4}`. `workers` 0 is refused before
  reading a predicate or successor.

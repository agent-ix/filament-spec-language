---
id: FR-331
title: "Replay a temporal counterexample over an observed trace"
type: FR
relationships:
  - target: ix://agent-ix/filament-specification/FR-181
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/US-033
    type: implements
  - target: ix://agent-ix/filament-spec-language/US-010
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-014
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-070
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-072
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-098
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-128
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-327
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-328
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-329
    type: depends_on
---
# FR-331: Replay a temporal counterexample over an observed trace

## Description

The layer-6 replay facade `fsl_replay::replay` (FR-098) SHALL dispatch an
observed `WitnessEnvelope<TemporalCounterexample>` and its already-recompiled
checked package to this replay path: it resolves the clause, reconstructs the
trace, and re-evaluates the formula at
the packet's `trace_position` with the TemporalTrace evaluator (ADR-014 §10
scenario 5). It settles an FR-072 replay result. A counterexample over a
model subject replays through `replay_model_trace` (FR-128); both share the
payload type and its evaluation. The payload is FSpec FR-364's
counterexample; this requirement replays its observed arm, for a refutation
found over a supplied trace (FR-327 to FR-329).

## Use case

A backend refutes a temporal claim and returns a counterexample trace. An
auditor with the source and the trace's documents replays it without the
backend. The replay accepts it only when it was produced for the same
clause, profile and fairness premise, and only when the evaluator agrees the
formula is false on it.

## Inputs

- FR-098's decoded request and already-recompiled checked package, including
  its byte provision holding each observed document by its document `identity`,
  limits, and `over`, the object reference
  `{"reference":{"population":P,"key":K}}` that binds the recompiled
  clause's `over` parameter in the first observed document.
- A `WitnessEnvelope<TemporalCounterexample>` (FR-070) whose payload is
  FSpec FR-364's counterexample on its observed arm, read by FR-364's
  member names: `trace: "observed"`, `kind` (formula or the
  undefined-evaluation envelope), `initial_state: null`, `prefix` and
  `loop` (steps `{document}`, each an observed document's
  `identity`), `over_binding: null`, `fairness`, `interval` (`{lower, upper}`,
  `{lower, upper: null}` or `null`) and `trace_position` (ADR-014 TR-2).
  The envelope names the clause by its clause node and occurrence key.
- `TemporalCounterexample` implements `FamilyPayload` (FR-070-AC-5); its
  model arm is FR-128's.

## Outputs

- An FR-072 replay result holding the decoded position and the evaluated
  value, or a typed `ReplayRefusal` with no partial result.

## Behavior

- FR-098 SHALL complete its common decode, dependency validation and
  recompile once before dispatch. This path SHALL use the
  resulting checked package and SHALL NOT repeat that prelude.
- This path SHALL resolve the occurrence key to the clause's operator node.
- The facade SHALL resolve the request's `over` reference in the first
  observed document and use that object when evaluating the clause. It SHALL
  refuse an absent object as `invalid_runtime_input`/`wrong-role-mapping`.
- A payload whose `trace` is `"model"` SHALL refuse
  `invalid_runtime_input`/`invalid-value`; it replays through FR-128.
- When the clause is a liveness clause, which only a lasso refutes (FSpec
  FR-364's Liveness shape), and the packet's `loop` is empty, the facade SHALL
  refuse `invalid_runtime_input`/`invalid-value`.
- When the decoded `trace_position` lies outside the represented trace, the
  facade SHALL refuse `invalid_runtime_input`/`invalid-value`.
- A packet whose clause is refuted by a finite prefix (a safety or bounded
  clause, or an undefined-evaluation envelope) spells it with an empty `loop`,
  as FR-330 and FSpec FR-364 do, and the facade SHALL admit it.
- The facade SHALL admit each observed document by FR-106 and re-evaluate
  the formula over the reconstructed trace: by FR-327 under a bounded
  profile, by FR-328 for an infinite-trace prefix with an empty loop, and by
  FR-329 for an infinite-trace lasso, including its refusals.
- When the clause's fairness set is non-empty, the facade SHALL refuse with
  `ReplayRefusal::MissingFairnessPremise{constraint}`, naming the first
  constraint of the checked fairness set, with catalog code
  `unsupported_projection`/`missing-fairness-premise`, O-16 unsupported,
  and no result: an observed trace carries no enabledness (FSpec FR-362;
  FR-328, FR-329).
- When the evaluation is `Completed(false)` at the packet's
  `trace_position`, the facade SHALL settle
  `reproduced-with-evaluated-witness`. When it is anything else (true,
  pending, `InsufficientData`, `Incomplete`, or false at another position),
  the facade SHALL retain that typed evaluation in the FR-072 result and
  settle `inconclusive` with `InconclusiveCause::ReplayParity` (ADR-013 C-09,
  O-27).
- For a packet whose refutation is `UndefinedEvaluation`, an evaluation
  that returns `Undefined` at the packet's `trace_position`, at the
  expression `where.locus` names, with an equal cause SHALL settle `reproduced-with-evaluated-witness`: the reproduced
  undefined value is the witness (ADR-018 UE-5). Anything else SHALL settle
  `inconclusive`, `ReplayParity`, retaining the typed undefined value and its
  actual position, locus and cause, including when only the locus or only the
  cause differs at the same position.
- An observed temporal `UndefinedEvaluation` packet names a `holds` atom as its
  locus (FSpec FR-364). If replay of a guarded `on each` clause is undefined
  while evaluating its activation guard, that result names the activation
  (FR-125), not a `holds` atom. Such a packet SHALL settle `inconclusive`,
  `ReplayParity`, retaining the typed undefined evaluation. The packet cannot
  claim that the guard's undefined value was reproduced by an atom.
- Replay SHALL need no backend and no solver.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-331-AC-1 | A packet for the `Counter` unit's infinite-trace clause `Reaches` (`eventually holds(c.value = 2)`) with an observed lasso, empty prefix, loop 0, 1, and `trace_position` `0` settles `reproduced-with-evaluated-witness`; the same packet with loop 0, 1, 2 settles `inconclusive`, `ReplayParity`. | Test (TC-841) |
| FR-331-AC-2 | A packet for the bounded clause `Bounded` (`eventually[0,1] holds(c.value = 2)`) over the finite trace 0, 1, 2 with `interval` `{lower: "0", upper: "1"}` under event-position and `trace_position` `0` settles `reproduced-with-evaluated-witness`; with `trace_position` `1` it settles `inconclusive`, `ReplayParity`; | Test (TC-841) |
| FR-331-AC-3 | AC-1's first packet (a liveness clause) with an empty loop, or `trace_position` `7`, or `trace: "model"`, refuses `invalid_runtime_input`/`invalid-value`. | Test (TC-841) |
| FR-331-AC-10 | The finite counterexample FR-330-AC-1 reports for `Bounded` (prefix 0, 1, 2, `loop` `[]`, `trace_position` 0), sent as a replay packet, is admitted and settles `reproduced-with-evaluated-witness`, and FR-330's `Undefined` counterexample of FR-331-AC-4 with `loop` `[]` is admitted. | Test (TC-841) |
| FR-331-AC-4 | A packet for FR-330-AC-5's `Undefined` outcome (`always[0,2] holds(temporal_mod_undefined(c.value))`, the function's body checked under `Kernel`, an interval-carrying clause, with the undefined-evaluation envelope) with `trace_position` 2 settles `reproduced-with-evaluated-witness`; the same packet with `trace_position` 1 settles `inconclusive`, `ReplayParity`. | Test (TC-847) |
| FR-331-AC-5 | AC-1's first packet for a clause `ReachesFair` (`eventually holds(c.value = 2)` under `fair weak inc`), refuses `ReplayRefusal::MissingFairnessPremise` naming `fair weak whole inc`, catalog code `unsupported_projection`/`missing-fairness-premise`, O-16 unsupported, with no result and no formula evaluated. | Test (TC-841) |
| FR-331-AC-6 | An observed temporal replay request for AC-1 carries `over` `{"reference":{"population":"Counters","key":"c1"}}`; decoding and re-encoding preserves both values, and the replay resolves that object in the first observed document before evaluation. A request that carries `over` for a function or frame target refuses `invalid_runtime_input`/`unknown-member` at `/replay/over`. | Test (TC-841) |
| FR-331-AC-7 | **RETIRED (staleness check withdrawn).** The clause-node identity check is deleted. | Test (TC-847), retired |
| FR-331-AC-8 | An undefined-evaluation packet whose replayed `Undefined` has the same position but a different source locus or catalogued cause settles `inconclusive`, `ReplayParity`, and preserves the actual typed undefined value. A packet whose replayed outcome is `InsufficientData` or `Incomplete` likewise settles `inconclusive`, `ReplayParity`, preserving the complete typed outcome, including the limit, setting, bound, required amount and locus for a limit stop. | Test (TC-847) |
| FR-331-AC-9 | Replay an observed temporal `UndefinedEvaluation` packet for the clause `GuardUndefined`, `on each (q: Counters::Counter) when (temporal_mod_undefined(q.value)) { always[0,0] holds(c.value = c.value) }` (FR-330-AC-5's function, its body checked under `Kernel`), over the snapshots with `c.value` 2, 0, 1, with `trace_position` 0 and `locus` naming the clause's `holds` atom. The checked activation guard is undefined at position 0 with cause `division-by-zero`, so replay settles `inconclusive`, `ReplayParity`, retaining the typed `Undefined` at position 0 and no undefined locus; the atom locus does not identify the activation guard. | Test (TC-847) |

## Dependencies

- ADR-014 §3 TR-2, §10 scenario 5 (amended in place with the observed step
  content), §11; ADR-018 SM-1, SM-7; ADR-013 C-09, O-25, O-27.
- [FR-098](FR-098-execute-a-replay-request.md),
  [FR-070](FR-070-implement-typed-counterexample-witness-envelope.md),
  [FR-072](FR-072-implement-typed-replay-result.md),
  [FR-128](FR-128-replay-a-model-counterexample.md) (the model-subject step
  content and `replay_model_trace`), [FR-327](FR-327-evaluate-a-temporal-clause-over-a-finite-trace.md),
  [FR-328](FR-328-evaluate-an-infinite-trace-clause-over-a-finite-prefix.md),
  [FR-329](FR-329-evaluate-an-infinite-trace-clause-exactly-over-a-lasso.md).

## References

- Linear QSL-384 (spec ticket); QSL-43 (implementation).
- FSpec FR-364 (counterexample replay and wire): Linear STD-131 (QS-8).
- FSpec FR-364's observed arm (the wire form for a counterexample over a
  supplied trace; Linear STD-147).
- FSpec FR-362 (the missing fairness premise).

---
id: FR-342
title: "Classify a clause-run disposition into one refinement class"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-034
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-017
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-109
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-115
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-341
    type: depends_on
---
# FR-342: Classify a clause-run disposition into one refinement class

## Description

When the spec-versioning gate (FR-340) has a `ClauseRunReport` from
`run_clause`, it SHALL classify the report's disposition once into a
refinement class and keep the disposition's stage beside it. The
classification reads the typed disposition, never message text (ADR-011
FB-02).

## Inputs

A `ClauseRunReport` (FR-109).

## Outputs

`(RefinementClass, ClauseRunStage)`: one of FR-341's classes or `absent`,
the FR-109 stage (`compile`, `select`, `admit` or `evaluate`), and the
disposition's codes and causes. An `incomplete` class also carries the
limit reached and its value when the disposition names one.

## Behavior

The classification SHALL be one exhaustive `match` over
`ClauseDisposition` with no wildcard arm, giving:

| `ClauseDisposition` | Class |
| --- | --- |
| `Compile(r)` | FR-341's class of `r` (`admitted` cannot occur) |
| `UnknownLanguage` | `tool failure` (the gate supplies no extracted source) |
| `MissingName` | `absent` |
| `NotAPredicate` | `refused` |
| `Admit(Refused)`, `ArgumentRefusal` carrying neither cancellation nor a stop record | `refused` |
| `Admit(Incomplete)`, `ArgumentRefusal` carrying cancellation or `RunRefusal::Stopped` | `incomplete` |
| `Admit(Fault)`, `EvaluateFault` | `tool failure` |
| `Evaluate(Completed(Boolean(true)))` | `admitted` |
| `Evaluate(Completed(Boolean(false)))`, `Evaluate(Refused)`, `FrameViolation` | `refused` |
| `Evaluate(Refuted)` with cause `UndefinedEvaluation{where, cause}` (an undefined evaluation settles refuted) | `refused` |
| `Evaluate(Completed(Integer))` | `tool failure` (FR-109 selects only `Boolean` functions, so it cannot occur) |
| `Evaluate(Incomplete)` | `incomplete` |

- For an `incomplete` class the classification SHALL carry the limit the
  disposition names (a model limit, a caller-bound stop record or a type-admission ceiling), preserving the bound and setting where present.
  A cause that names no numeric limit (an admission `Incomplete` such as
  `incomplete_population`/`incomplete-scope` or cancellation) carries its code
  and cause only. Cancellation carries the observed `requested` or
  `deadline` cause and establishes no refinement verdict.

## Constraints

| ID | Constraint | Type | Validation |
| --- | --- | --- | --- |
| FR-342-CON-1 | The classification matches `ClauseDisposition` with no wildcard arm and reads no message text. | Design | Inspection |

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-342-AC-1 | Over FR-109's ConfigVersion fixtures: healthy-parent classifies `admitted` at stage `evaluate`; violating-parent classifies `refused` at `evaluate`; FR-115's forbidden-parent-change frame run classifies `refused` at `evaluate`. | Test (TC-862) |
| FR-342-AC-2 | A `Clause` selection naming `Absent` classifies `absent` at `select`; a `Function` selection of a function returning `Integer` classifies `refused` at `select`; dangling-parent classifies `refused` at `admit`; a `Function` selection with an argument naming an unknown parameter classifies `refused` at `admit`. | Test (TC-862) |
| FR-342-AC-3 | incomplete-population classifies `incomplete` at `admit`, naming its cause `incomplete_population`/`incomplete-scope`; argument admission stopped by cancellation classifies `incomplete` at `admit`, with code `cancelled` and the observed cause `requested` or `deadline`; argument admission carrying `RunRefusal::Stopped` classifies `incomplete` at `admit` and preserves the stop cause, setting, bound and needed amount; an evaluation stopped by a caller value or storage bound classifies `incomplete` at `evaluate`, preserving the common stop record's setting, bound and needed amount; a run whose compile reaches a type-admission ceiling classifies `incomplete` at `compile`, naming that ceiling and its value. | Test (TC-862) |
| FR-342-AC-4 | An `UnknownLanguage` disposition, an `Admit(Fault)` and an `EvaluateFault` each classify `tool failure`. | Test (TC-862) |
| FR-342-AC-5 | A run whose compile refuses classifies at stage `compile` with exactly the class FR-341 gives its `CompileRefusal`: `missing-model` (no package supplied) classifies `tool failure` at `compile`. | Test (TC-862) |

## Dependencies

- FR-109 (`ClauseRunReport`, `ClauseDisposition`), FR-115
  (`FrameViolation`), FR-341 (compile classification), FR-100 (outcome mapping).

## References

- ADR-017 §2 RF-2 "Run classification".
- Specification ticket QSL-386; implementation ticket QSL-40.

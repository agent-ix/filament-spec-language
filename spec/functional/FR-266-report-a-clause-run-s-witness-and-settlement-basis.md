---
id: FR-266
title: "Report a clause run's settlement basis and separating witness"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-010
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-031
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-109
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-265
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-243
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-351
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-330
    type: depends_on
---
# FR-266: Report a clause run's settlement basis and separating witness

## Description

FR-109's `ClauseRunReport` SHALL carry a settlement basis (FSpec FR-243) on
every report and the separating witness record (FSpec FR-351) exactly when
that basis is decisive, as ADR-031 SW-3, SW-10 and its basis ruling decide.
A `Clause` selection takes both from FR-265's derivation. The basis is the
clause run's own; a model-check verdict's basis is FR-127's (ADR-031 SW-3).

## Inputs

- An FR-109 `ClauseRunRequest` and the report FR-109 builds for it.
- For a `Clause` selection that completes a Boolean at stage `evaluate`,
  FR-265's basis and record.

## Outputs

`ClauseRunReport` gains two members:

- `basis`: one FSpec FR-243 label, present on every report;
- `witness`: `Option<SeparatingWitnessRecord>`, present exactly when
  `basis` is `decisive-counterexample` or `decisive-witness`.
- `member_reads`: the members a refuted state clause reads on its own `self`,
  each with its typed value in the observed snapshot, in body order and once
  each. A read on another object (a quantifier binding, a population member,
  a reference) is not listed. The outcome item reports them as its own
  `member_reads` member, `[{"member", "value"}]`, only when the report holds no
  separating `witness`; the `witness` member keeps the FSpec FR-351 record and
  is unchanged. A refuted Boolean clause so says which members made it false.

## Behavior

- For a `Clause` selection whose disposition is stage `evaluate`, category
  `success` or `violation`, the entry SHALL set `basis` and `witness` to
  FR-265's basis and record.
- For a `Function` selection whose disposition is stage `evaluate`,
  category `success` or `violation`, the entry SHALL set `basis`
  `closed-scope` and no `witness`: a function run as a claim has its result
  decided by the whole call.
- For a `Frame` selection whose disposition is stage `evaluate`, category
  `success` or `violation`, the entry SHALL set `basis` `closed-scope` and
  no `witness`; the frame witness stays FR-115's.
- For a `Temporal` selection (FR-330) whose disposition is stage
  `evaluate`, the entry SHALL set `basis` by the evaluator's result, with
  no `witness`: `closed-scope` for `Completed(true)`,
  `Completed(false)` and an `Undefined` that is a violation, because the
  verdict is decided over the whole supplied trace and its counterexample
  travels in FR-267's `temporal` member, not in an FR-351 record;
  `unsettled` for `Pending`, because FR-243's `unsettled` is a truth that is
  pending (a finite prefix that can show no more); and `unavailable` for
  every other result (`insufficient-data`, a missing fairness premise, a
  stop, a refused condition, a trace refusal and an internal failure).
  This top-level `basis` is the clause run's. A `Progressed` or
  `Timestamped` run also returns FR-501's result report as
  `ClauseRunReport::finite_window` (FR-330), whose own `basis` is the
  evaluator's finer one: an open-scope verdict settled through silent
  samples reports `decisive-counterexample` or `decisive-witness` there
  (FR-504), while this member stays `closed-scope`.
- For every other disposition (stage `compile`, `select` or `admit`, and
  category `refusal`, `undefined`, `incomplete` or `internal-failure` at
  stage `evaluate`), the entry SHALL set `basis` `unavailable` and no
  `witness`, and SHALL put no substitute value in the witness's place.
- The clause run's exit code (FR-285, FR-109) SHALL be unchanged by these members.
- Two runs of one request SHALL give equal `basis` and `witness`.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-266-AC-1 | A `Clause` run of FR-265's `AllBelow` over `high` reports stage `evaluate`, `violation`, `truth: false`, exit 10, `basis` `decisive-counterexample` and FR-265-AC-1's record; `SomeAtLeast` over `high` reports `success`, exit 0, `decisive-witness` and FR-265-AC-2's record; `AllBelow` over `low` reports `success`, `closed-scope` and no `witness`. Running the `AllBelow` request twice gives equal reports. | Test (TC-741) |
| FR-266-AC-2 | FR-108's corpus requests keep their FR-109 dispositions and exit codes and add: healthy-parent `decisive-witness` and violating-parent `decisive-counterexample`, each with the FR-265 comparison record of `ParentOrder`'s `<` (operands the parent's `versionNumber` then `child`'s, `decision_path` the `implies` then the `<`); absent-parent `closed-scope` with no `witness`, its walk ending at `present(self.parent)`; changed-version `decisive-counterexample` with the comparison record of `VersionAdvances`'s first `=` (operands the `Integer` 4 of `child`'s converted post-call `versionNumber` then the `Integer` 3 of its pre-call `versionNumber` plus one, `decision_path` the `and`, the first `implies` and that `=`), and unchanged-version `decisive-witness` with the comparison record of the second `=`, operands `child`'s post-call then pre-call `versionNumber`, both 2, `decision_path` the `and`, the second `implies` and that `=`; advanced-version `closed-scope`: the second `implies`'s antecedent `not result` is false, so the path passes that `not` and ends at the `result` read, which is neither a decisive occurrence nor a comparison, and the run carries no `witness`; missing-model, dangling-parent, incomplete-population and value-limit-stop `unavailable` with no `witness`. A `Function` selection of `sameIdentity` reporting `violation` carries `closed-scope` and no `witness`, and the same selection with `b` naming `ghost` (stage `admit`) carries `unavailable`. | Test (TC-741, TC-2981) |
| FR-266-AC-3 | A `Frame` selection whose invocation changes a member outside its frame (FR-115) reports `violation` with `basis` `closed-scope`, no `witness`, and its FR-115 frame witness unchanged. A report built for an `evaluate` `internal-failure` carries `unavailable` and no `witness`. | Test (TC-741) |
| FR-266-AC-4 | FR-330-AC-2's `Reaches` runs report `basis` `unsettled` for the `Finite` trace (`pending`), `closed-scope` for the `Lasso` with loop 0, 1 (`violation`) and for loop 0, 1, 2 (`success`); FR-330-AC-5's undefined run reports `closed-scope`; FR-330-AC-4's `incomplete` run, FR-330-AC-6's `unsupported` run and FR-330-AC-3's empty-loop refusal report `unavailable`; none carries a `witness`. | Test (TC-1160) |
| FR-266-AC-5 | A `Clause` run of an invariant `self.closed implies self.merged` over an object with `closed` true and `merged` false reports `violation`, `basis` `closed-scope`, no `witness` and, in the outcome item, `member_reads` `[{"member": "closed", "value": {"boolean": true}}, {"member": "merged", "value": {"boolean": false}}]`; the text output reads `witness: self.closed = true, self.merged = false`. A member the clause reads only on another object is not listed. A violation with a separating record keeps that record and carries no `member_reads`. | Test |

## Dependencies

- [ADR-031](../decisions/ADR-031-state-forall-separating-witness.md) SW-3,
  SW-10 and the basis ruling (R-3).
- [FR-109](FR-109-run-a-state-clause-through-the-spine.md) (the report this
  extends), [FR-115](FR-115-run-an-operation-frame-over-an-invocation.md)
  (the frame selection), [FR-265](FR-265-derive-a-state-clause-separating-witness.md)
  (the derivation), [FR-108](FR-108-run-the-configversion-spine-corpus.md)
  (the corpus).
- FSpec FR-243 (basis labels) and FSpec FR-351 (the record).

## References

- Owning ticket: Linear QSL-389. Implementation: Linear QSL-45.
- FSpec half (Linear STD-144): FSpec FR-352-AC-6 (the basis label on
  `native-run-result/2`).

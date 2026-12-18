---
id: FR-279
title: "Execute a checked function, clause or expression as a library operation"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/ADR-029
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-275
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-294
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-296
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-100
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-109
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-106
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-107
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-277
    type: depends_on
  - target: "ix://agent-ix/filament-specification/FR-300"
    type: depends_on
---
# FR-279: Execute a checked function or clause as a library operation

## Description

FSL SHALL expose `execute`, which calls a checked function, evaluates a
checked clause, or evaluates a checked expression through the
execution-backend seam (FR-294, ADR-029 OP-1).

FR-100's native-run/1 request for a `1-draft` program is the command encoding
of `execute` with a function selection.

### Clause execution and `run_clause`

A clause selection evaluates one checked state clause over the observations
FR-106 admitted for it: `execute` and `PreparedEntries::evaluate` take the
clause's `QualifiedName` and that `AdmittedObservations` value, which are
exactly the inputs of S6a's clause entry
`CheckedPackageEvaluation::evaluate_clause` (FR-107). `execute` does not
compile, select or admit. FR-109's `fsl_replay::spine::run_clause` is the
reference pipeline that does: it compiles the unit, resolves the clause by
name, admits the request's observations by FR-106 and calls `evaluate_clause`
directly, keeping the `ClauseEvaluation`'s decision trail for the separating
witness (FR-268) and the consequent source events. The interpreter's
`evaluate` calls the same `evaluate_clause` and returns its `evaluation`
member. So clause execution has one evaluator, S6a's clause entry, and two
callers; `run_clause` does not route through `execute`. This is the simplest
consistent design for three reasons: the seam takes a `CheckedPackage` and
returns `Evaluation<Value>`, so it can neither run `run_clause`'s source
front end nor carry the decision trail `run_clause` reports; FR-106
admission needs the document provisions, package input and observation
limits, which belong to a request, not to a prepared backend; and
`run_clause` is a replay path, and replay runs only through S6a (ADR-029
EB-3), so `run_clause` takes no chosen backend. EB-3 restricts replay
only: a function call through the function run entries
(`fsl_replay::spine::run`, with and without `RunRequest::execution`,
which takes the caller's `SuppliedBackends` and the `PrepareLimits` as an
explicit parameter) is execution, not replay, and runs on the call's chosen
backend as FR-296 states. The public surface of `fsl_replay::spine` names no
`fsl_eval` type (FR-100-AC-8); the backend-taking entry lives in
`fsl_replay::backends`.

## Inputs

```rust
pub fn execute(
    package: &CheckedPackage,
    request: &ExecuteRequest,
    backends: &SuppliedBackends<'_>,
    limits: &ExecuteLimits,
    meter: &mut Meter,
    run: &mut SuppliedRun,
    cancel: &Cancel,
) -> Result<Executed, CallFailure>;

pub struct Executed {
    pub backend: ExecutionBackendChoice,
    pub evaluation: Evaluation,
}

pub struct ExecuteRequest {
    pub selection: ExecuteSelection,
    pub backend: ExecutionBackendChoice,
}

pub enum ExecuteSelection {
    Function {
        name: QualifiedName,
        arguments: Vec<Value>,
        environment: ObjectEnvironment,
    },
    Clause {
        clause: QualifiedName,
        input: AdmittedObservations,
    },
    Expression {
        expression: Arc<CheckedExpression>,
        arguments: Vec<Value>,
        environment: ObjectEnvironment,
    },
}

pub struct ExecuteLimits {
    pub prepare: PrepareLimits,
    pub session: SessionLimits,
}
```

- `&CheckedPackage`.
- The selection, one of:
  - a function: its `QualifiedName`, its argument values in parameter order
    (`Vec<Value>`, what `CheckedPackageEvaluation::call` takes) and the
    `ObjectEnvironment` the call reads objects from;
  - a state clause: its `QualifiedName` and the `AdmittedObservations`
    (FR-106) admitted for that clause, which supply every object and value
    the clause reads, so a clause selection has no `ObjectEnvironment`.
  - a checked expression: its checked expression handle, values for its
    parameters in order and the `ObjectEnvironment` it reads. The selected
    prepared entry identifies the expression by its root `NodeKey` when the
    checked graph has one; inline forms without a key remain a valid
    expression selection.
- The execution backend the caller chose, `ExecutionBackendChoice`, and the
  backends the caller supplies, `SuppliedBackends` (FR-296).
- The preparation and evaluator-session bounds in `ExecuteLimits`. It has no
  `Default`; the caller states both `prepare` and `session` explicitly.
- `fsl-eval::execute` constructs one `PrepareMeter` from `ExecuteLimits::prepare`
  and the request's `Cancel`; it passes only that meter to the selected
  backend's `prepare`.
- The caller's existing live `Meter`, already constructed under the accounting
  `ScalarLimits`, and cumulative supplied-value `SuppliedRun` (FR-277).
  `execute` neither replaces nor resets them. `CallLimits` projects the
  evaluator-session bound into the prepared call.
- `&Cancel`.

## Outputs

`Result<Executed, CallFailure>`, where `Executed { backend:
ExecutionBackendChoice, evaluation: Evaluation }` identifies the backend
that actually ran beside its evaluation. Identity is execution metadata;
it is never added to FR-286's outcome document and does not change qualification
identity. The evaluation is the `Evaluation` the backend's
`call` or `evaluate` returns, or a `CallFailure`: `Input`, `Fault` or
`Cancelled` from the call or from `prepare`; `AbiMismatch` when AOT preparation
rejects a built artifact with a different same-run package ABI;
`Limit(PrepareLimitReached)`
(FR-294) when `prepare` reaches a `PrepareLimits` bound; `Unsupported` with the `UnsupportedEntry` when the
chosen backend is not supplied or did not prepare the entry.

## Behavior

- The runtime `execute` path constructs one `PrepareMeter` from its explicit
  `ExecuteLimits::prepare` and `Cancel`, then passes only that meter to the
  chosen backend's `prepare`. The `fsl_replay::spine::run` entry with
  `RunRequest::execution` supplies those inputs to this path; it does not
  construct a second meter. Each parity-runner prepare constructs its own
  meter for that prepare, and each direct backend test constructs its own
  meter for its prepare. The backend and injected generator receive only the
  meter in every path.
- The `execute` operation shall prepare exactly the selected entry with the
  chosen execution backend under `limits.prepare`, the one `PrepareLimits`
  that applies to whichever backend is chosen.
- For a function selection, the `execute` operation shall call the prepared
  entry through `PreparedEntries::call` with a `PreparedCall` holding the
  arguments, environment, `CallLimits { session: limits.session }`, existing
  meter, cumulative supplied-value run and caller's cancellation handle.
- For a clause selection, the `execute` operation shall evaluate the
  prepared clause through `PreparedEntries::evaluate` with the admitted
  observations and existing meter. The supplied-value run bounds admission of
  function arguments only and is not read for a clause, whose input FR-106 has
  already admitted.
- For an expression selection, the `execute` operation shall prepare that
  checked expression, then evaluate it through
  `PreparedEntries::evaluate_expression` with its parameter values, object
  environment, accounting limits, session limits and cancellation handle.
- When the chosen backend is the interpreter, an expression selection shall
  return the result of `CheckedPackageEvaluation::evaluate_with_session_limits`
  for the same checked expression, parameter values, object environment and
  limits.
- If the chosen backend is not supplied, then `execute` shall return
  `CallFailure::Unsupported(UnsupportedEntry { backend, cause: NotSupplied
  })` naming the chosen backend, without calling any backend's `prepare`.
- If the chosen backend's `prepare` lists the entry `unsupported`, then
  `execute` shall return `CallFailure::Unsupported` with that entry's
  `UnsupportedEntry`.
- If `prepare` returns `PrepareFailure::Limit(LimitExceeded)`, then
  `execute` shall return `CallFailure::Limit(PrepareLimitReached)` holding
  that `LimitExceeded`'s setting, configured value and counter reached, and
  no locus.
- If `prepare` returns `PrepareFailure::Cancelled` or `Fault`, then
  `execute` shall return `CallFailure::Cancelled` or `Fault` with the same
  payload.
- If `prepare` returns `PrepareFailure::AbiMismatch`, then `execute` shall
  return `CallFailure::AbiMismatch`; it shall not remap the refusal to `Fault`
  or `Unsupported`.
- When the chosen backend is the interpreter, the `execute` operation shall
  return, for a function, what `CheckedPackageEvaluation::call_supplied`
  returns under the caller's cumulative supplied-value run and live meter,
  and for a clause, the `evaluation` member of what
  `CheckedPackageEvaluation::evaluate_clause` returns for the same clause,
  observations and accounting limits, or its `CallFailure`.

## Acceptance Criteria

Successful-result comparisons below concern `Executed.evaluation`; the backend
metadata is checked separately by AC-7. Accounting bounds are those of the
caller's live meter.

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-279-AC-1 | `execute` with the interpreter backend over FR-100-AC-4's unit returns, for `lt(5, 3)`, `flag(1)` and `id(4)`, the `Evaluation` `CheckedPackage::call` returns for the same arguments, and for `id(12)` the same `CallFailure::Input`. | Test (TC-760) |
| FR-279-AC-2 | Over FR-109's ConfigVersion unit, for the FR-109-AC-1 healthy-parent and violating-parent requests, `execute` with the interpreter and a clause selection naming `ParentOrder`, with the `AdmittedObservations` FR-106 admits for it from the request's snapshot, returns `Ok` with the `evaluation` member of `CheckedPackageEvaluation::evaluate_clause` for the same clause, observations and accounting limits; FR-100's outcome mapping of that `Evaluation` is `Completed(Boolean(true))` and `Completed(Boolean(false))` respectively, equal to the `Evaluate` disposition `fsl_replay::spine::run_clause` reports for the same request. | Test (TC-760) |
| FR-279-AC-3 | For each FR-100-AC-1, AC-4 and AC-6 request, the `outcome` member of FR-100's `spine-run-result/1` document equals the rendering of `execute`'s result for the same source, function, arguments and accounting limits. | Test (TC-760) |
| FR-279-AC-4 | `execute` choosing a supplied test backend standing in for `aot`, with `ExecuteLimits::prepare.code_bytes` set to 1 and a backend whose `prepare` observes that bound and reports the denied second byte, returns `CallFailure::Limit(filament_eval::PrepareLimitReached { setting: PrepareSetting::CodeBytes, bound: 1, actual: 2 })`; `setting.name()` is `prepare.code_bytes`, category is Incomplete, and FR-285 exit is 22. The unchanged `ExecuteLimits::prepare` reaches the backend as the sole bounds input encapsulated by its `PrepareMeter`. `PrepareFailure::AbiMismatch` returns the typed `CallFailure::AbiMismatch` specified by FR-401-AC-14; `PrepareFailure::Fault` returns `CallFailure::Fault` with the same `InternalFault`. Through `fsl_replay::spine::run` with `RunRequest::execution`, a `Call` choosing `jit` and a supplied test `jit`, a `prepare` parameter below the generated entry size returns the incomplete outcome naming `prepare.code_bytes`, and one above it completes. | Test (TC-760) |
| FR-279-AC-5 | A `compile_fail` doctest that builds `ExecuteLimits` with `..Default::default()` or without `session` fails to compile, and a control that states `session` and `prepare` explicitly compiles. Over FR-100-AC-4's unit, `execute` with the interpreter for `id(4)` under a caller-supplied run with `supplied.admission_work_units` 0 returns the same `CallFailure::Supplied` that `CheckedPackageEvaluation::call_supplied` returns under that run, while the same request under a run with `SuppliedLimits::default()` returns the evaluation of AC-1. | Test (TC-760) |
| FR-279-AC-6 | `execute` accepts a checked expression selection, prepares its checked root as `EntrySelection::Expression` when the graph has a root key, and calls `PreparedEntries::evaluate_expression` with the expression's arguments, environment, accounting and session limits. The interpreter returns the same result as `CheckedPackageEvaluation::evaluate_with_session_limits` for expressions from both `check_expression` and `check_postcondition_expression`; a standalone `pre(...)` returns the FR-403-AC-13 outside-value-family fault. | Test (TC-1121) |
| FR-279-AC-7 | A successful `execute` on Interpreter and a supplied JIT returns `Executed` naming the selected backend beside the evaluation. The evaluation's FR-286 outcome document remains byte-equal for equal evaluations across backends. A missing JIT returns typed Unsupported without an Executed result or an interpreter run. | Test |

## Dependencies

- ADR-029 OP-1: the `execute` row.
- [FR-275](FR-275-take-a-typed-request-limits-and-cancel-on-every-lifecycle-operation.md): the call shape.
- [FR-294](FR-294-run-every-execution-backend-behind-one-seam.md): the seam.
- [FR-296](FR-296-select-the-execution-backend-in-the-request.md): backend selection.
- [FR-100](FR-100-run-a-named-function-through-the-spine.md): the command encoding; [FR-109](FR-109-run-a-state-clause-through-the-spine.md): the reference clause pipeline.
- [FR-106](FR-106-admit-snapshots-and-invocations.md), [FR-107](FR-107-evaluate-state-clauses-at-s6a.md): the admitted clause input and S6a's clause entry.
- [FR-277](FR-277-bound-every-lifecycle-operation-by-caller-limits.md): the supplied-value limits and explicit supply of the accounting limits.
- FSpec FR-300: the `execute` operation.

## References

- QSL-393 (V1-A06): typed library APIs.
- FSpec FR-300 (STD-141): the FSpec half.

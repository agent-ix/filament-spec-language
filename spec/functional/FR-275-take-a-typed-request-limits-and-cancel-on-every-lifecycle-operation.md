---
id: FR-275
title: "Take a typed request, caller limits and a cancellation handle on every lifecycle operation"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/ADR-029
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-276
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-277
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-098
    type: references
  - target: "ix://agent-ix/filament-specification/FR-300"
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-003
    type: references
---
# FR-275: Take a typed request, caller limits and a cancellation handle on every lifecycle operation

## Description

FSL SHALL expose its lifecycle stages as typed library operations with one
call shape (ADR-029 LC-2, OP-1). The FSL-owned operations are `parse`,
`format`, `select`, `check`, `check_fences`, `package`, `execute`,
`analyze`, `monitor`, `replay`, `inspect` and `render`. `format` lives in the core library, layer 1
`fsl_cst::format`; the driver's `format` verb (ADR-029 CB-5) and the
qualification runner call it. The driver-owned operations `lower`, `generate` and
`prove` reach FSL through FR-280.

| Operation | Takes | Returns | Behaviour |
| --- | --- | --- | --- |
| `parse` | source bytes and `SourceIdentity` | `Staged<ParsedSource>` | FR-278 |
| `format` | an admissible `ParsedSource` | `Staged<FormattedSource>`, the formatted bytes | FR-003 |
| `select` | domain package documents by identity, the unit's model selections | `Staged<AdmittedModels>` | FR-278 |
| `check` | `ParsedSource`, `AdmittedModels`, the dependency input | `Staged<CheckedPackage>` | FR-278 |
| `check_fences` | a spec artifact inventory and the module manifests that type it | `Staged<FenceReport>` | FR-355 |
| `package` | `&CheckedPackage` | `Staged<EmittedPackage>` | FR-278 |
| `execute` | `&CheckedPackage`, a function or clause selection, arguments, `ObjectEnvironment`, the execution backend | `Result<Evaluation<Value>, CallFailure>` | FR-279 |
| `analyze` | `&CheckedPackage`, claim items, subject binding, engine settings | `Staged<AnalyzeOutcome>` | FR-281 |
| `monitor` | `&CheckedPackage`, clause selections, a `MonitorTrace` | `Staged<MonitorOutcome>` | FR-283 |
| `replay` | `ReplayRequest` with its byte provision | `Staged<ReplayResult>` | FR-098 |
| `inspect` | a package, outcome or graph, and a view selector | `Staged<View>` | FR-297 |
| `render` | an outcome or `View`, the output form, and `RenderSources`, the source byte provision | `Staged<Rendered>`, the rendered bytes | FR-298 |

Each operation also takes its limits value (FR-277) and `&Cancel` (FR-276).
For each call, the frontend arms the cancel handle from a finite monotonic
deadline; the library reads no clock. An omitted deadline uses FR-255's finite
default (`TBD(measurement)`). Only an explicitly trusted local run may opt out
with `DeadlineSupply::Unbounded`; external replay, independent checking,
servers and third-party packages always have a finite deadline.
A failure is `StageFailure<C>` with the operation's own cause type `C`
(ADR-013 T-4).

## Inputs

For each operation: its typed request, which names the source and artifact
identity and the profile it runs under; its limits value; `&Cancel`.

## Outputs

`Result<Staged<T>, StageFailure<C>>`, with `T` the operation's output, except
`execute`, which returns `Result<Evaluation<Value>, CallFailure>` (ADR-011
§2.3). `analyze` returns one FR-331 terminal record per requested item inside
`Staged` (ADR-013 O-24).

## Behavior

- Each FSL lifecycle operation shall take its typed request, its limits value
  and `&Cancel` as its parameters, and shall be bounded by the finite deadline
  the owning frontend arms on that handle. The frontend uses FR-255's finite
  default when the caller omits a deadline. An explicit `DeadlineSupply::Unbounded`
  is accepted only from a trusted local entry point; it is never a default
  and is unavailable to external replay, independent checking, servers or
  third-party packages.
- Each operation that consumes an earlier stage's output shall take that
  output's own type (`ParsedSource`, `AdmittedModels`, `CheckedPackage`,
  `EmittedPackage`), so a program that passes another stage's value, raw
  bytes or an unchecked value does not compile.
- Each operation shall return the same outcome for the same request and
  limits whenever its `Cancel` handle is not cancelled.
- Each operation shall return a typed outcome for every input, and an
  internal invariant failure shall return `StageFailure::Fault` (or
  `CallFailure::Fault` for `execute`) rather than a panic across the public
  boundary.
- A deadline or cancellation stop shall preserve its direct cause and be
  incomplete, never a proved, refuted or measured verdict. A stopped checker
  establishes no result, and a stopped operation publishes no partial
  artifact except settled records that the operation's contract explicitly
  preserves.
- Each operation that takes an earlier stage's output shall run none of the
  stages that produced it: `check` runs S3 and S4 over its `ParsedSource`
  without re-running S1 or S2, and `package`, `execute`, `analyze` and
  `monitor` run no stage up to S4 over their `CheckedPackage`.

### Proof-spine boundary

For the accepted linked Rust proof spine, this lifecycle contract is extended
by the existing package-read/package and command/result-reader entry points;
it does not introduce another public proof protocol. The FSL package reader
owns the projection of an admitted requirement occurrence and its checked
package into one borrowed `ProofJob<'a>`. It constructs that borrow from the
same retained source/package selection and obligation identity. It does not
serialize or store a second copy of the job or its facts. Source and checked
package entry paths must produce the same semantic projection for equivalent
admitted input.

The moved shared runner owned by Contract IR owns the single admitted
`ProofBudget`, including the proof-wide time bound and first-stop
classification. The Exact-owned `Cancel` handle supplies the cancellation and
stop vocabulary. The Driver and each phase borrow the same instances through
selection, preparation, execution, replay and settlement. Child work uses the
lesser of the caller's remaining allowance and the remaining parent budget;
no phase resets or replaces the deadline, cancellation authority or resource
budget. FSL does not add a proof-specific limits type or re-read a source or
package to reconstruct a request after preparation. FSL keeps the existing
provider registry and result reader, evaluates observations through its
existing semantics, and emits one terminal record per native request item.
The Driver adapts providers to FSL's registry and invokes the FSL replay entry
after receiving typed evidence when the job requires replay.
FSL does not import Driver or a Codegen runner. A stopped phase preserves its
original cause and cannot produce a proof result.

The shared proof route has one provider negotiation and one terminal record.
The execution-backend choice in FR-296 continues to govern `execute` calls;
it is not a second selector for a proof job. A proof family cannot add a
separate request, limits object, result envelope, replay path or fallback.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-275-AC-1 | Over `tests/fixtures/spine-compile.native`, the chain `parse`, `select` (no domain packages), `check`, `package`, each called with default limits and an uncancelled `Cancel`, returns `Staged` values at every step, `format` over the `ParsedSource` returns the bytes FR-003 specifies for that source, and `package` returns the bytes FR-027's `compile` command writes for that source. `execute` on the resulting `CheckedPackage` selecting `seven` with no arguments completes with the integer 7. `inspect` with the package view and `render` of that view both return `Staged` values. | Test (TC-755) |
| FR-275-AC-2 | Passing raw source bytes to `check`, a `ParsedSource` to `package`, package bytes to `execute` or `analyze`, and a `ParsedSource` to `monitor`, each fails to compile (`compile_fail` doctests), and each has a compiling control with the correct type. | Test (TC-755) |
| FR-275-AC-3 | Calling each of the twelve operations twice with equal requests and limits returns equal outcomes. | Test (TC-755) |
| FR-275-AC-4 | A property test over arbitrary source bytes, arbitrary trace documents and arbitrary replay request bytes calls `parse`, `check`, `monitor` and `replay`; every call returns `Ok` or a typed `StageFailure`, and no call panics. | Test (TC-756) |
| FR-275-AC-5 | `check` over the `ParsedSource` of FR-275-AC-1 runs no S1 or S2 stage, and `package`, `execute` and `monitor` over its `CheckedPackage` run none of S1 to S4: with every limit of those stages set to zero, each call returns the outcome it returns under default limits, and no stop it returns names a setting of those stages. | Test (TC-755) |
| FR-275-AC-6 | For equivalent admitted source and checked-package proof requests, FSL's package reader projects the same occurrence, obligation identity, target and ordered members into one borrowed job; the projection retains references to admitted owner data and exposes no serialized or independently stored copy. A mismatch or missing required binding is a named refusal before Codegen preparation. | Inspection and Test |
| FR-275-AC-7 | The same admitted shared `ProofBudget` and Exact `Cancel` reach every proof-spine phase by borrow. Child limits do not exceed the caller or remaining parent allowance, and no phase renews the deadline or replaces the stop authority. A stop in selection, preparation, execution or replay retains its originating phase and first cause, settles no proof, and cannot be replaced by a later success. Each admitted request item receives exactly one terminal record; no proof-family fallback or second result path runs. | Test |
| FR-275-AC-8 | Before `generate` publishes an artifact and before `prove` launches Kani or Verus, FSL independently compares the original obligation's ordered restrictions, premises, members and source sites with Codegen's report of what the checked prepared member emits. A missing, duplicated, narrowed, reordered or cross-bound member/site, or any premise/restriction mismatch, refuses before publication and launch. The passing comparison binding is retained with typed evidence and checked at terminal settlement; a later mismatch cannot reuse it. | Test |

## Dependencies

- ADR-029 LC-2, OP-1: the operation set and the call shape.
- ADR-013 T-4: `Staged<T>` and `StageFailure<C>`.
- ADR-011 §2.3: `execute`'s result type.
- [FR-276](FR-276-cancel-a-lifecycle-operation.md): `Cancel`.
- [FR-277](FR-277-bound-every-lifecycle-operation-by-caller-limits.md): limits.
- [FR-098](FR-098-execute-a-replay-request.md): `replay`'s behaviour.
- FSpec FR-300: the typed lifecycle API, limits and cancellation on every
  request, and wrong-stage input refusal, as the FSpec half in References aligns it.

## References

- QSL-393 (V1-A06): typed library APIs.
- QSL-390 (ARCH-50): ADR-029.
- FSpec FR-300 (STD-141): the FSpec half.

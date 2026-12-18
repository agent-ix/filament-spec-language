---
id: FR-294
title: "Run every execution backend behind one seam that admits checked input only"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-030
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/ADR-029
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-276
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-106
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-107
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-277
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-279
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-098
    type: references
  - target: "ix://agent-ix/filament-specification/FR-306"
    type: depends_on
---
# FR-294: Run every execution backend behind one seam that admits checked input only

## Description

One trait in layer 5 (`fsl-eval`, module `execution`) holds every execution
backend (ADR-029 EB-1):

- `ExecutionBackend::prepare(&self, package: &CheckedPackage, entries:
  &[EntrySelection], meter: &mut PrepareMeter)` returns
  `Result<Self::Prepared, PrepareFailure>`. An entry the backend cannot run
  is recorded inside `Self::Prepared` as unsupported for that entry only.
- `PreparedEntries::unsupported(&self) -> &[(EntrySelection,
  UnsupportedEntry)]` lists the selected entries the backend did not
  prepare, in selection order, each with its cause.
- `PreparedEntries::call(&self, request: PreparedCall<'_>)` has the contract of
  `CheckedPackageEvaluation::call_supplied`. The request carries the entry,
  arguments, environment, `CallLimits`, existing live meter, cumulative
  supplied-value run and caller's cancellation handle.
- `PreparedEntries::evaluate(&self, clause: &QualifiedName, input:
  &AdmittedObservations, meter: &mut Meter, cancel: &Cancel)` has the
  contract of `CheckedPackageEvaluation::evaluate_clause` (FR-107) over
  `input`, metered by the caller's existing meter, returning that `ClauseEvaluation`'s
  `evaluation` member.
- `PreparedEntries::evaluate_clause` takes the same inputs as `evaluate`
  and returns the complete existing `ClauseEvaluation`, including FR-265's
  reports, trail and receiver path; `evaluate` is its Evaluation projection.
- `call` and `evaluate` return `Result<Evaluation<Value>, CallFailure>`. Calling an entry the
  backend recorded unsupported returns `CallFailure::Unsupported` with that
  entry's `UnsupportedEntry`.

The seam's types:

| Type | Definition |
| --- | --- |
| `EntrySelection` | One entry to prepare. A named entry holds a `NamedEntryKind` (`Function` or `Clause`) with the entry's `QualifiedName`, built by the constructors `EntrySelection::function(name)` and `EntrySelection::clause(name)`: a checked function or a checked state clause by name. An expression entry (FR-279) holds the expression's root `NodeKey` when the checked graph has one, built by `EntrySelection::expression(root)`. `EntrySelection::kind()` gives the `EntryKind` (`Function`, `Clause` or `Expression`). |
| Function arguments | `&[Value]`: the argument values in parameter order, as `CheckedPackageEvaluation::call` takes them; admitted by the call, not by `prepare`. |
| Clause input | `&AdmittedObservations`: the observations FR-106 admitted for the named clause (FR-109's `admit` stage), as `evaluate_clause` takes them. A clause reads its objects and values from them and takes no `ObjectEnvironment`. Observations admitted for another clause return the `CallFailure::Input(ObservationsMismatch)` `evaluate_clause` returns. |
| `CallLimits` | `session: SessionLimits`, the live-occurrence bound of one application. The `PreparedCall` separately carries the caller's live `Meter` and cumulative `SuppliedRun` (FR-277), which retain accounting and helper spend across calls. `evaluate` takes the existing meter alone: its input is already admitted, so no supplied-value phase applies. |
| `PrepareLimits` | `compile_work_units: u64` and `code_bytes: u64`: the translation work and the generated code size one `prepare` may use. Published defaults 16777216 units and 67108864 bytes; setting names `prepare.compile_work_units` and `prepare.code_bytes` (FR-277). The interpreter translates nothing and charges neither. The counters and charge points are in "Prepare charges" below. |
| `PrepareMeter` | The owner of each `prepare` invocation SHALL construct exactly one meter from that invocation's exact `PrepareLimits` and `Cancel`. In production, `fsl-eval::execute` owns the runtime invocation (FR-279), and the FR-563 parity runner owns each backend and reference invocation, using the FR-294 default `PrepareLimits` with its run's `Cancel`. A direct test SHALL own its own invocation and meter. `ExecutionBackend::prepare` and an injected generator receive only this meter. It alone enforces `compile_work_units` and `code_bytes`; no backend or generator creates another counter, copies the bounds or receives separate limits or cancellation inputs. |
| `PackageAbi` | The single opaque, equality-comparable ABI identity type owned by `filament_eval` (FR-401). The checked-package owner supplies this exact type and the built artifact returns this exact type; no wrapper or conversion separates preparation comparison from the FR-401 diagnostic. The package-format owner defines serialization. |
| `PrepareFailure` | `Limit(LimitExceeded)`, naming the `PrepareLimits` field, its configured value and the counter reached; `Cancelled(CancelCause)`; `AbiMismatch { subject: AbiMismatchSubject { checked_package: PackageAbi, selected_entry: SelectedEntryIdentity }, expected: PackageAbi, actual: PackageAbi }`, when the built artifact's ABI differs from the same-run checked package ABI; `Fault(InternalFault)`. The subject identifies that checked package and selected entry; `expected` is the same-run package value and `actual` the built-artifact value. It fails the whole `prepare` and has no per-entry variant. |
| `UnsupportedEntry` | `backend: ExecutionBackendChoice` (FR-296), the backend that did not run the entry, and `cause: UnsupportedCause`. |
| `UnsupportedCause` | `NotSupplied`: the caller supplied no such backend (FR-296); `Untranslatable { construct: UntranslatableConstruct, location: Location }`: the first construct of the entry, in clause-node order, that the backend cannot translate, and its source location; or `EnvironmentRefused(EnvironmentRefusal)`: the host environment refused a resource every entry of that backend needs, so no entry is prepared (the JIT's only member is `ExecutableMemoryRefused`: the operating system denied executable memory, as a hardened Linux does for a `PROT_EXEC` `mmap` or `mprotect`, FR-560). |
| `UntranslatableConstruct` | `ExpressionForm(name)`: a checked expression form the backend does not translate, by its ADR-012 form name (`literal`, `name`, `operator`, `let`, `if`, `call`, `record`, `collection`, or the owning family's form name); `ValueType(ValueType)`: a checked value type the backend has no representation for; or `Operation(NodeKey)`: the node key of a checked operation the backend does not implement. |

Beside its admission, fault and cancellation arms, `CallFailure` has
`Unsupported(UnsupportedEntry)`, `Limit(PrepareLimitReached)` and
`AbiMismatch`; `Limit` and `AbiMismatch` come only from `prepare` (FR-279).
`CallFailure::AbiMismatch { subject, expected, actual }` propagates the
corresponding typed `PrepareFailure::AbiMismatch` payload unchanged (FR-401).
`CallFailure` lives in the `filament-eval`
leaf, which depends on no FSL crate (FR-401), so its arm cannot hold
`fsl-foundation`'s `LimitExceeded` and its `Locus`.
`PrepareLimitReached { setting, bound, actual }` is the leaf's own,
locus-free record of a reached prepare limit: `setting` is
`PrepareSetting::CompileWorkUnits` or `PrepareSetting::CodeBytes`, whose
`name()` is `prepare.compile_work_units` or `prepare.code_bytes`; `bound` is
the configured value; `actual` is the counter the refused charge reached. A
prepare budget is charged over the selected entries, not at a source
location, so the record has no locus. Its O-16 category is incomplete and
its catalog code is `stage_limit_exceeded`.
Unsupported is not an evaluation
outcome (ADR-013 O-16), so it is a `CallFailure` arm and never an
`Evaluation`.

### Prepare charges

The owner of each `prepare` invocation SHALL initialize exactly one
`PrepareMeter` from that invocation's exact limits and cancellation handle,
then passes only that meter to the selected backend's `prepare`. Runtime
`fsl-eval::execute` uses its `ExecuteLimits::prepare`; the FR-563 parity runner
uses the FR-294 default `PrepareLimits` for each backend and reference
prepare; a direct test constructs the meter for its own prepare. For AOT,
`fsl-aot` passes the same meter to the injected generator. The meter is the
only source and enforcement of the preparation bounds and cancellation
state.
`prepare` charges `compile_work_units` one unit for each checked node of a
selected entry's body that the backend translates, before it translates that
node. It charges `code_bytes` once for each generated block's exact byte
length before retaining that block, including an AOT artifact when the
generator returns it as one block. Retaining or assembling already charged
blocks adds no charge. At each charge the meter polls its `Cancel` (FR-276): a cancelled handle returns
`PrepareFailure::Cancelled` with the handle's cause at that charge. A charge
that would exceed its bound is not admitted and returns
`PrepareFailure::Limit` with the counter the charge would have reached. A
`prepare` that stops returns no prepared value.

Three backends implement the seam: the interpreter in `fsl-eval`, which
accepts every entry S6a accepts and runs S6a; AOT in FSL's `fsl-aot`; and JIT in FSL's `fsl-jit` (layer X).

The interpreter is the reference: S6a defines what a checked package means,
and replay runs only through S6a (ADR-029 EB-3, ADR-011 FB-07).

`prepare` takes `&CheckedPackage`, which only S4 constructs (ADR-011 §4), so
every backend admits checked input only, by type (ADR-029 EB-2). AOT's
`generate` step takes the `EmittedPackage` that the same run's `check`
produced, and the IR reader checks it against that run's expected
`package_id` (ADR-011 E5).

## Inputs

As the trait signatures state.

## Outputs

As the trait signatures state.

## Behavior

- Layer 5 shall define `ExecutionBackend` and `PreparedEntries` with the
  signatures the Description states.
- The interpreter backend shall accept every entry S6a accepts.
- The interpreter's `call` shall return what
  `CheckedPackageEvaluation::call_supplied` returns for the same function,
  arguments and environment, under a meter built from `limits.accounting`
  holding `cancel` and a supplied-value run built from `limits.supplied` and
  `cancel`.
- The interpreter's `evaluate` shall return the `evaluation` member of what
  `CheckedPackageEvaluation::evaluate_clause` returns for the same clause and
  observations under a meter built from `accounting` holding `cancel`, or
  that call's `CallFailure`.
- When a backend cannot translate a construct of a selected entry,
  `prepare` shall return `Ok` with that entry listed by `unsupported` with
  an `Untranslatable` cause, and shall prepare the other selected entries.
- When the host environment refuses a resource every entry of a backend
  needs, `prepare` shall return `Ok` with every selected entry listed by
  `unsupported` with an `EnvironmentRefused` cause naming the refusal.
- When `call` or `evaluate` names an entry its `prepare` recorded
  unsupported, the prepared value shall return `CallFailure::Unsupported`
  with that entry's `UnsupportedEntry`.
- When a backend's `prepare` reaches a checked body node to translate, the
  `prepare` operation shall charge one `compile_work_units` unit and poll
  `&Cancel` before translating the node.
- When a backend's `prepare` has a block of generated code or a built
  artifact to keep, the `prepare` operation shall charge its byte length to
  `code_bytes` and poll `&Cancel` before keeping it.
- The `prepare` operation shall name in each `Untranslatable` cause the
  first untranslatable construct's kind and identity and its `Location`.
- When a backend's translation reaches a `PrepareLimits` bound, the
  backend's `prepare` operation shall return `PrepareFailure::Limit` naming
  that field and its configured value.
- Each backend's `prepare` and each `PreparedEntries` method shall honour
  `&Cancel` as FR-276 states.
- Every backend explicitly implements `PreparedEntries::evaluate_expression`.
  An expression it cannot execute returns the typed `UnsupportedEntry`; the
  seam supplies no default internal fault for an unimplemented entry route.
- The `replay` facade shall evaluate through S6a for every request.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-294-AC-1 | The interpreter backend, prepared over FR-100-AC-4's unit with every function selected, returns for each AC-4 call, under `SuppliedLimits::default()`, the `Evaluation` or `CallFailure` that `CheckedPackage::call` returns for the same arguments and accounting limits. Prepared over FR-109's ConfigVersion unit with `ParentOrder` and `NoCycle` selected, `evaluate` of `ParentOrder` over the observations FR-106 admits from the healthy-parent and the violating-parent snapshots returns the `evaluation` member of `CheckedPackageEvaluation::evaluate_clause` for the same clause, observations and accounting limits; `evaluate` of `ParentOrder` over observations admitted for `NoCycle` returns `CallFailure::Input(ObservationsMismatch)`, as `evaluate_clause` does. | Test (TC-778) |
| FR-294-AC-2 | Passing package bytes, a `ParsedSource` or an unchecked expression to `prepare`, and package bytes read from a file to AOT's `generate` step, each fails to compile (`compile_fail` doctests with compiling controls). | Test (TC-778) |
| FR-294-AC-3 | A test backend standing in for `jit` that cannot run the third of three selected entries returns `Ok` from `prepare`; `unsupported` lists exactly that entry with `UnsupportedEntry { backend: Jit, cause: Untranslatable { construct, location } }`, `construct` and `location` the construct the test backend names; calling the two other entries returns their interpreter results, and calling the third returns `CallFailure::Unsupported` with the same `UnsupportedEntry`. | Test (TC-778) |
| FR-294-AC-4 | `prepare`, `call` and `evaluate` with a handle already cancelled return `PrepareFailure::Cancelled`, `CallFailure::Cancelled` and `CallFailure::Cancelled`. | Test (TC-778) |
| FR-294-AC-5 | `PrepareLimits::default()` has `compile_work_units` 16777216 and `code_bytes` 67108864. A test backend that charges one compile work unit per entry, prepared over three entries with `compile_work_units` 2, returns `PrepareFailure::Limit` naming `prepare.compile_work_units`, configured value 2 and counter 3; with the default it returns `Ok`. The interpreter prepared over the same entries with both fields 0 returns `Ok`. | Test (TC-778) |
| FR-294-AC-6 | A test backend that follows "Prepare charges", prepared over FR-262-AC-1's `count` alone, records one `compile_work_units` charge per checked body node it translates, each before that node, and one `code_bytes` charge per generated block equal to its byte length, each before the block is kept; with `compile_work_units` one below the body's node count it returns `PrepareFailure::Limit` naming `prepare.compile_work_units` with that bound and the node count as the counter, and with `code_bytes` one below the generated byte total it names `prepare.code_bytes` with the total as the counter; at exactly each count it returns `Ok`. Cancelled with `Requested` from a second thread after the observer has seen 3 charges, it returns `PrepareFailure::Cancelled(Requested)`, no prepared value, and at most one charge after the cancellation. | Test (TC-778) |
| FR-294-AC-7 | A test backend standing in for `jit` that does not translate `let`, has no representation for `Decimal` and does not implement one checked operation, prepared over three entries whose first untranslatable constructs are, in clause-node order, a `let`, a `Decimal` parameter and an application of that operation, lists them as `Untranslatable { construct: ExpressionForm("let"), location }`, `Untranslatable { construct: ValueType(Decimal), location }` and `Untranslatable { construct: Operation(k), location }`, `k` the operation's node key and each `location` that construct's; an entry with a `let` after the operation application names the operation. | Test (TC-778) |
| FR-294-AC-8 | Interpreter and every linked execution backend run the same `backend_conformance` cases: required fixed scalar and state-clause results; an object read with its fixed answer or the backend's typed Untranslatable form and location; cancellation before preparation and call; zero and nested session bounds and work exhaustion; typed unsupported selection without fallback. A deliberately faulty backend fails the required scalar case. The suite identifies the actual backend beside each successful evaluation. | Test |

## Shared backend contract conformance

The test-support module `backend_conformance` is run by every existing execution
backend. It verifies fixed common scalar and state-clause results, an object read
over an admitted object (or its typed unsupported form), cancellation before preparation and call, work and live-session
bound exhaustion, and unsupported selection as a typed outcome. The suite
rejects a backend that faults or declines all required common cases. These
contract cases do not replace FR-563's qualification gate.

## Dependencies

- ADR-029 EB-1 to EB-3: the seam, checked-only input and the reference.
- ADR-011 §4, E5, FB-07: construction, the IR reader and replay.
- ADR-013 T-4: `CallFailure`.
- [FR-276](FR-276-cancel-a-lifecycle-operation.md): cancellation.
- [FR-106](FR-106-admit-snapshots-and-invocations.md), [FR-107](FR-107-evaluate-state-clauses-at-s6a.md): the admitted clause input and S6a's clause entry.
- [FR-277](FR-277-bound-every-lifecycle-operation-by-caller-limits.md): `SuppliedLimits` and explicit supply of `ScalarLimits`.
- [FR-279](FR-279-execute-a-checked-entry-as-a-library-operation.md): `execute`.
- [FR-098](FR-098-execute-a-replay-request.md): replay.
- FSpec FR-306: AOT and JIT execution, as the FSpec half in References aligns it.

## Overlap

FSL owns the AOT backend, the crate `fsl-aot` (ADR-029 EB-6): the
toolchain build of the artifact `generate` emitted and the child-process run.
Lowering and generation with the AOT target stay with the driver and CG.

## References

- QSL-393 (V1-A06a): checked-only AOT and JIT.
- QSL-390 (ARCH-50): owner ruling 3, recorded on the ticket.
- FSpec FR-306 (STD-141): the FSpec half.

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
  &[EntrySelection], limits: &PrepareLimits, cancel: &Cancel)` returns
  `Result<Self::Prepared, PrepareFailure>`. An entry the backend cannot run
  is recorded inside `Self::Prepared` as unsupported for that entry only.
- `PreparedEntries::unsupported(&self) -> &[(EntrySelection,
  UnsupportedEntry)]` lists the selected entries the backend did not
  prepare, in selection order, each with its cause.
- `PreparedEntries::call(&self, request: PreparedCall<'_>)` has the contract of
  `CheckedPackageEvaluation::call_supplied`. The request carries the entry,
  arguments, environment, `CallLimits`, shared bounds, mutable live-storage
  owner, cumulative supplied-value run and caller's cancellation handle.
- `PreparedEntries::evaluate(&self, clause: &QualifiedName, input:
  &AdmittedObservations, bounds: &Bounds, storage: &mut LiveStorage,
  cancel: &Cancel)` has the
  contract of `CheckedPackageEvaluation::evaluate_clause` (FR-107) over
  `input`, bounded by the caller's execution context, returning that `ClauseEvaluation`'s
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
| `CallLimits` | `session: SessionLimits`, the live-frame bound of one application. The `PreparedCall` carries the caller's execution bounds, storage owner and cancellation handle for this run. `evaluate` takes the same execution bounds: its input is already admitted. |
| `PrepareLimits` | `compile_work_units: u64` and `code_bytes: u64`: the discrete number of checked nodes translated and the generated code bytes one `prepare` may retain. Setting names are `prepare.compile_work_units` and `prepare.code_bytes`. The interpreter translates no nodes and retains no generated code. |
| `PrepareFailure` | `Limit(LimitExceeded)`, naming the `PrepareLimits` field, configured bound and needed count or byte size; `Cancelled(CancelCause)`; `Fault(InternalFault)`. It fails the whole `prepare` and has no per-entry variant. |
| `UnsupportedEntry` | `backend: ExecutionBackendChoice` (FR-296), the backend that did not run the entry, and `cause: UnsupportedCause`. |
| `UnsupportedCause` | `NotSupplied`: the caller supplied no such backend (FR-296); `Untranslatable { construct: UntranslatableConstruct, location: Location }`: the first construct of the entry, in clause-node order, that the backend cannot translate, and its source location; or `EnvironmentRefused(EnvironmentRefusal)`: the host environment refused a resource every entry of that backend needs, so no entry is prepared (the JIT's only member is `ExecutableMemoryRefused`: the operating system denied executable memory, as a hardened Linux does for a `PROT_EXEC` `mmap` or `mprotect`, FR-560). |
| `UntranslatableConstruct` | `ExpressionForm(name)`: a checked expression form the backend does not translate, by its ADR-012 form name (`literal`, `name`, `operator`, `let`, `if`, `call`, `record`, `collection`, or the owning family's form name); `ValueType(ValueType)`: a checked value type the backend has no representation for; or `Operation(NodeKey)`: the node key of a checked operation the backend does not implement. |

Beside its admission, fault and cancellation arms, `CallFailure` has
`Unsupported(UnsupportedEntry)` and `Limit(PrepareLimitReached)`; `Limit`
comes only from `prepare` (FR-279). `CallFailure` lives in the `filament-eval`
leaf, which depends on no FSL crate (FR-401), so its arm cannot hold
`fsl-foundation`'s `LimitExceeded` and its `Locus`.
`PrepareLimitReached { setting, bound, needed }` is the leaf's own,
locus-free record of a reached prepare limit: `setting` is
`PrepareSetting::TranslationNodes` or `PrepareSetting::CodeBytes`, whose
`name()` is `prepare.compile_work_units` or `prepare.code_bytes`; `bound` is
the configured value; `needed` is the count or byte size that would exceed it.
A prepare limit is checked over the selected entries, not at a source
location, so the record has no locus. Its O-16 category is incomplete and
its catalog code is `stage_limit_exceeded`.
Unsupported is not an evaluation
outcome (ADR-013 O-16), so it is a `CallFailure` arm and never an
`Evaluation`.

### Prepare bounds

`prepare` counts each checked node it translates as one discrete translation
node. It reserves generated code against `code_bytes` before retaining it.
Cancellation is polled at bounded intervals during translation and code
generation; the result preserves the cancellation cause. A denied node or
byte reservation returns `PrepareFailure::Limit` with the setting, bound and
needed count or byte size. A stopped `prepare` returns no prepared value.

Three backends implement the seam: the interpreter in `fsl-eval`, which
accepts every entry S6a accepts and runs S6a; AOT in FSL's `fsl-aot`; and JIT in FSL's `fsl-jit` (layer X).

The interpreter is the reference: S6a defines what a checked package means,
and replay runs only through S6a (ADR-029 EB-3, ADR-011 FB-07).

`prepare` takes `&CheckedPackage`, which only S4 constructs (ADR-011 §4), so
every backend admits checked input only, by type (ADR-029 EB-2). AOT's
`generate` step takes the selected typed plan and its checked package
binding (FR-1059). The binding pairs the exact emitted or admitted handoff
bytes and dependency closure with the same checked package and confirms
the expected `package_id` under ADR-011 E5. S5 IR continues to serve the
proof-harness generator.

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
  arguments and environment, under the same bounds, live-storage owner,
  supplied-value limits and cancellation cause.
- The interpreter's `evaluate` shall return the `evaluation` member of what
  `CheckedPackageEvaluation::evaluate_clause` returns for the same clause and
  observations under the same bounds and live-storage owner, or that call's
  `CallFailure`.
- The borrowed JIT callable entry shall use the caller's `CallLimits`,
  execution bounds, storage owner and cancellation handle through the same
  prepared call. A deadline armed at lifecycle intake remains in force
  through preparation, native entry, kernel calls and publishing the value.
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
  `prepare` operation shall count one `translation_nodes` visit and poll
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
| FR-294-AC-1 | The interpreter backend, prepared over FR-100-AC-4's unit with every function selected, returns for each AC-4 call, under `SuppliedLimits::default()`, the same completed semantic result or value/search-limit outcome that `CheckedPackage::call` returns for the same arguments and bounds. Prepared over FR-109's ConfigVersion unit with `ParentOrder` and `NoCycle` selected, `evaluate` of `ParentOrder` over the observations FR-106 admits from the healthy-parent and the violating-parent snapshots returns the `evaluation` member of `CheckedPackageEvaluation::evaluate_clause` for the same clause, observations and bounds; `evaluate` over observations admitted for `NoCycle` returns `CallFailure::Input(ObservationsMismatch)`, as `evaluate_clause` does. | Test (TC-778) |
| FR-294-AC-2 | Passing package bytes, a `ParsedSource` or an unchecked expression to `prepare`, and passing package bytes alone to AOT's typed `generate` step, each fails to compile (`compile_fail` doctests with compiling controls). | Test (TC-778) |
| FR-294-AC-3 | A test backend standing in for `jit` that cannot run the third of three selected entries returns `Ok` from `prepare`; `unsupported` lists exactly that entry with `UnsupportedEntry { backend: Jit, cause: Untranslatable { construct, location } }`, `construct` and `location` the construct the test backend names; calling the two other entries returns their interpreter results, and calling the third returns `CallFailure::Unsupported` with the same `UnsupportedEntry`. | Test (TC-778) |
| FR-294-AC-4 | `prepare`, `call` and `evaluate` with a handle already cancelled return `PrepareFailure::Cancelled`, `CallFailure::Cancelled` and `CallFailure::Cancelled`. | Test (TC-778) |
| FR-294-AC-5 | `PrepareLimits::default()` has finite `compile_work_units` and `code_bytes` bounds. A backend whose selected entries require more translation nodes than the configured bound returns `PrepareFailure::Limit` naming `prepare.compile_work_units`, the bound and needed count. The interpreter requires no translation nodes or generated-code bytes. | Test (TC-778) |
| FR-294-AC-6 | A backend prepared over FR-262-AC-1's `count` alone reserves the exact generated byte total before retaining it. At one byte below that total it returns `PrepareFailure::Limit` naming `prepare.code_bytes`, the bound and needed size; at the exact size it returns `Ok`. Cancellation during translation returns `PrepareFailure::Cancelled` and no prepared value. | Test (TC-778) |
| FR-294-AC-7 | A test backend standing in for `jit` that does not translate `let`, has no representation for `Decimal` and does not implement one checked operation, prepared over three entries whose first untranslatable constructs are, in clause-node order, a `let`, a `Decimal` parameter and an application of that operation, lists them as `Untranslatable { construct: ExpressionForm("let"), location: Expression(let site) }`, `Untranslatable { construct: ValueType(Decimal), location: FunctionParameter { function: f, slot: s } }` and `Untranslatable { construct: Operation(k), location: Expression(operation site) }`; `k` is the operation's node key, `f` is the declaring function's stable node key, and `s` is that parameter's zero-based argument slot. An entry with a `let` after the operation application names the operation. | Test (TC-778) |
| FR-294-AC-8 | Interpreter and every linked execution backend run the same `backend_conformance` cases: required fixed scalar and state-clause results; object reads with the fixed answer or typed unsupported form; cancellation; live-frame, storage, value and search limits; typed unsupported selection without fallback. A deliberately faulty backend fails the required scalar case. | Test (TC-780) |
| FR-294-AC-9 | Calling a genuine prepared JIT function through its borrowed callable entry and through `PreparedEntries::call` with the same caller session limits gives the same result. At one occurrence below the measured frame need each stops with `live-frames`, `evaluation.live_occurrences`, the configured bound and needed amount. At the exact bound both complete. With the original cancellation handle tripped at a reached preparation, native kernel or completed-result-copy checkpoint, each affected path preserves `Requested` or `Deadline` and returns no completed value or prepared artifact from that path. | Test (TC-778) |

## Shared backend contract conformance

The test-support module `backend_conformance` is run by every existing execution
backend. It verifies fixed common scalar and state-clause results, an object read
over an admitted object (or its typed unsupported form), cancellation, live-frame,
storage, value and search bound exhaustion, and unsupported selection as a typed outcome. The suite
rejects a backend that faults or declines all required common cases. These
contract cases do not replace FR-563's qualification gate.

## Dependencies

- ADR-029 EB-1 to EB-3: the seam, checked-only input and the reference.
- ADR-011 §4, E5, FB-07: construction, the IR reader and replay.
- ADR-013 T-4: `CallFailure`.
- [FR-276](FR-276-cancel-a-lifecycle-operation.md): cancellation.
- [FR-106](FR-106-admit-snapshots-and-invocations.md), [FR-107](FR-107-evaluate-state-clauses-at-s6a.md): the admitted clause input and S6a's clause entry.
- [FR-277](FR-277-bound-every-lifecycle-operation-by-caller-limits.md): owner-specific supplied-value bounds and explicit finite value-size limits.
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

---
id: FR-296
title: "Select the execution backend in the request, with no substitution"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-030
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/ADR-029
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-279
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-294
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-285
    type: depends_on
  - target: "ix://agent-ix/filament-specification/FR-301"
    type: depends_on
---
# FR-296: Select the execution backend in the request, with no substitution

## Description

The caller picks the execution backend in the `execute` request (ADR-029
EB-8). The choice is one of the seam's closed set: `interpreter`, `aot` or
`jit`, with `interpreter` as the default. The CLI spells the choice
`--engine interpreter|aot|jit`.

The choice is `ExecutionBackendChoice { Interpreter, Aot, Jit }`, the
`backend` member of `ExecuteRequest` (FR-279), whose `Default` is
`Interpreter`. The binary links the backends it supports and passes them to
`execute` as `SuppliedBackends`:

```rust
pub struct SuppliedBackends<'a> {
    pub aot: Option<&'a dyn SuppliedBackend>,
    pub jit: Option<&'a dyn SuppliedBackend>,
}

pub trait SuppliedBackend {
    fn prepare_entries(
        &self,
        package: &CheckedPackage,
        entries: &[EntrySelection],
        limits: &PrepareLimits,
        cancel: &Cancel,
    ) -> Result<Box<dyn PreparedEntries + '_>, PrepareFailure>;
}

impl<B: ExecutionBackend> SuppliedBackend for B { /* boxes B::Prepared */ }
```

`ExecutionBackend` has an associated `Prepared` type, so it is not
dyn-compatible. `SuppliedBackend` is its object-safe form, implemented for
every `ExecutionBackend` by boxing the prepared value. The interpreter is
always available, because `fsl-eval` owns it, so `SuppliedBackends` has no
interpreter member and `SuppliedBackends::default()` supplies the
interpreter alone. A choice whose backend the caller has not supplied
refuses before any stage as unsupported (exit 21), with
`CallFailure::Unsupported` cause `NotSupplied`. A name outside the set refuses as an unknown argument
(exit 20). The chosen backend runs, or the request refuses; another backend
never runs in its place.

## Inputs

The backend choice in the `execute` request, and the backends the caller
supplies.

## Outputs

Execution identity travels beside the evaluation (FR-279), and beside the
outcome in the command's outer run report (FR-100); it is absent from the
FR-286 outcome document. Source package and clause command routes that cannot
execute a chosen non-interpreter backend refuse that choice explicitly before
evaluation. They never discard it and run the interpreter.

`execute`'s outcome from the chosen backend, or an unsupported refusal
before any stage.

## Behavior

- The `execute` request shall name its backend from the closed set
  `interpreter`, `aot`, `jit`, and shall default to `interpreter`.
- If the chosen backend is `aot` or `jit` and its `SuppliedBackends` member
  is `None` or declares a different implementation kind, then `execute` shall return `CallFailure::Unsupported` with
  `UnsupportedEntry { backend, cause: NotSupplied }`, naming the backend,
  before any stage. Backend kind is declared by the implementation and checked
  against the selected slot before preparation; successful execution metadata
  comes from that checked implementation.
- If the chosen backend lists the entry `unsupported` (FR-294), then
  `execute` shall return `CallFailure::Unsupported` with that entry's
  `UnsupportedEntry`.
- The `execute` operation shall run only the chosen backend.
- The command shall take one selection from `RunRequest.execution`. The
  linked selection supplies the interpreter and the JIT. A caller may
  supply its own implementations. An absent selection uses the interpreter.
- The command shall check the selected supply and its implementation kind
  before reading a request. JIT preflight shall
  admit only a `native-run/1` source function call, with or without
  `requirements`, before provider setup. A different route refuses with `NotSupplied`. The run
  uses the admitted bytes under the run's byte ceiling.
- The command shall apply `prepare.compile_work_units` and
  `prepare.code_bytes` independently to JIT preparation. Omitted limits
  retain the FR-255 defaults. An interpreter call refuses either override.
- The command shall pass the one intake-owned cancellation handle
  (`RunRequest.cancel`, inherited from linked execution preflight where
  present) to function execution on either engine and item settlement
  (FR-961). The same finite deadline is inherited across preflight, provider
  setup, execution and result publication (FR-255).

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-296-AC-1 | An `execute` request that names no backend runs `seven` on the interpreter and completes with 7. | Test (TC-781) |
| FR-296-AC-2 | An `execute` request choosing `jit` with `SuppliedBackends::default()` returns `CallFailure::Unsupported(UnsupportedEntry { backend: Jit, cause: NotSupplied })`, category unsupported (exit 21), and no stage runs. | Test (TC-781) |
| FR-296-AC-3 | With a test JIT that lists one entry `unsupported` with cause `Untranslatable`, and with a test JIT that lists the entry with cause `EnvironmentRefused(ExecutableMemoryRefused)`, `execute` of that entry returns `CallFailure::Unsupported` with that `UnsupportedEntry`, category unsupported (exit 21), and the interpreter is never called. | Test (TC-781) |
| FR-296-AC-4 | `ExecutionBackendChoice::default()` is `Interpreter`; a test JIT passed as `SuppliedBackends { aot: None, jit: Some(&jit) }` through the blanket `SuppliedBackend` implementation runs `seven` when `jit` is chosen and is the only backend whose `prepare` is called, and the call completes with 7; the same holds when the call runs through `fsl_replay::spine::run` with `RunRequest::execution`. | Test (TC-781) |
| FR-296-AC-5 | A package, clause (including extracted source), or item-batch command request with RunExecution choosing Jit or Aot returns typed Unsupported naming that choice before evaluating; it never reports an interpreter completion. This covers source and package batches. An interpreter choice retains the existing result. | Test |
| FR-296-AC-6 | Interpreter supplied in either the Jit or Aot slot returns typed Unsupported with cause NotSupplied naming the requested backend before preparation or evaluation, for plain and requirement-bearing function calls. It produces no executed-backend metadata. | Test |
| FR-296-AC-7 | For the source call `add(1, 2)`, with or without requirements, the linked JIT executes the integer addition and reports backend `jit` beside the result 3. The semantic outcome bytes equal those of the interpreter. | Test |
| FR-296-AC-8 | An unavailable selection refuses with `NotSupplied` before opening an unreadable request. A linked JIT selection on a non-call route refuses with `NotSupplied` before provider registration. Replacing a preflighted source call on disk leaves the selected call unchanged, and lowering the run byte ceiling below its size refuses before execution. | Test |
| FR-296-AC-9 | On either engine, with or without requirements, an execution handle cancelled before the call produces `cancelled` (exit 22) with the first cause, `requested` or `deadline`, and no result. | Test |
| FR-296-AC-10 | With the other preparation limit funded, setting `prepare.compile_work_units` to 0 or `prepare.code_bytes` to 1 for the linked JIT addition stops before evaluation with `stage_limit_exceeded` (exit 22) naming the setting, bound and needed amount. Raising the bound permits the same call. An interpreter call refuses either setting (exit 20). | Test |

## Dependencies

- ADR-029 EB-8: backend selection.
- [FR-279](FR-279-execute-a-checked-entry-as-a-library-operation.md): `execute`.
- [FR-294](FR-294-run-every-execution-backend-behind-one-seam.md): the seam.
- [FR-285](FR-285-map-every-outcome-category-to-one-exit-code.md): exit codes.
- FSpec FR-301: commands never select a fallback target.

## Overlap

The driver repository specifies and tests the `--engine` option against
FSpec FR-306: a name outside the set refuses as an unknown argument
(exit 20), and a backend the binary does not link refuses as unsupported
(exit 21).

## References

- QSL-393 (V1-A06a): checked-only AOT and JIT.
- FSpec FR-306 (STD-141): the FSpec half.

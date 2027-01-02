---
id: TC-778
title: "The interpreter implements the execution seam, and the seam admits checked input only"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-294
    type: verifies
---
# TC-778: The interpreter implements the execution seam, and the seam admits checked input only

## Description

Verify the `ExecutionBackend` seam with the interpreter and a test backend.

Scope: FR-294-AC-1 to FR-294-AC-7 and FR-294-AC-9.

## Test Procedure

1. Prepare the interpreter backend over FR-100-AC-4's unit with every function selected and call each AC-4 case; call `CheckedPackage::call` with the same inputs. Prepare the interpreter over FR-109's ConfigVersion unit with `ParentOrder` and `NoCycle` selected; admit the healthy-parent and violating-parent snapshots for `ParentOrder` by FR-106 and evaluate `ParentOrder` over each through `evaluate` and through `CheckedPackageEvaluation::evaluate_clause`; evaluate `ParentOrder` through `evaluate` over observations admitted for `NoCycle`.
2. Compile the `compile_fail` doctests that pass package bytes, a `ParsedSource` and an unchecked expression to `prepare`, and file bytes to AOT's `generate` step, beside compiling controls.
3. Prepare a test backend standing in for `jit` that cannot run the third of three selected entries; read `unsupported`, and call all three entries.
4. Call `prepare`, `call` and `evaluate` with a handle already cancelled.
5. Read `PrepareLimits::default()`. Prepare the interpreter over checked entries with `code_bytes` zero.
6. Prepare a generated artifact at its exact `code_bytes` size and one byte below it. Repeat with cancellation during translation.
7. Prepare a test JIT that does not translate `let`, has no `Decimal` representation and does not implement one operation, over three entries whose first untranslatable constructs are a `let`, a `Decimal` parameter and that operation's application, and over an entry with a `let` after the operation application.

8. Call a real JIT function through the borrowed entry and
   `PreparedEntries::call` with the same supplied limits. Run at the
   measured live-frame need and one below it. Exercise the original
   cancellation handle at reached preparation, native kernel and
   completed-result-copy checkpoints, and run uncancelled controls.

Tag the tests `#[trace("TC-778", "<AC id>")]`.

## Expected Results

- Step 1: each pair of results is equal, `evaluate`'s being `evaluate_clause`'s `evaluation` member; the mismatched observations return `CallFailure::Input(ObservationsMismatch)`.
- Step 2: the doctests fail to compile and the controls compile.
- Step 3: `prepare` returns `Ok`; `unsupported` lists the third entry alone with `UnsupportedEntry { backend: Jit, cause: Untranslatable { construct, location } }`; the first two calls return their interpreter results and the third returns `CallFailure::Unsupported` with the same `UnsupportedEntry`.
- Step 4: `PrepareFailure::Cancelled`, `CallFailure::Cancelled` and `CallFailure::Cancelled`.
- Step 5: the artifact default is 67108864 bytes. The interpreter requires no generated artifact and prepares at zero.
- Step 6: the exact-size artifact is admitted. The smaller bound returns `PrepareFailure::Limit` naming `prepare.code_bytes`, its bound and needed size. Requested cancellation preserves its cause and returns no prepared artifact.
- Step 7: `Untranslatable` with `ExpressionForm("let")`, `ValueType(Decimal)` and `Operation(k)`, each with its construct's `location`; the mixed entry names the operation.
- Step 8: the two entry points agree. The exact session bound admits; one
  below returns `live-frames` with the setting, configured bound and needed
  amount. The original requested cancellation and deadline each retain their
  respective cause, with no completed result or prepared artifact from the
  affected checkpoint.

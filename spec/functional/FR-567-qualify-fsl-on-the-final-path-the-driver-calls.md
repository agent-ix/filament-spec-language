---
id: FR-567
title: "Qualify FSL on the final path the driver calls"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/US-035
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-350
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-353
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-352
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-563
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-565
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-287
    type: references
  - target: "ix://agent-ix/filament-specification/FR-306"
    type: references
---
# FR-567: Qualify FSL on the final path the driver calls

## Description

The final path is the path a user's run takes: a `quire` verb in the driver
calls an FSL library operation (FR-287), which runs on the interpreter or on
a non-interpreter backend the build links (FR-296). The `qualify` gate's
verdict SHALL cover that path, not only the entry points the corpus runner
calls: the gate (FR-353) runs three parts in every run and reports
`qualified` only when all three pass.

| Part | Passes when | Name of a failure |
| --- | --- | --- |
| `corpus` | FR-353's verdict over the FR-350 run is `qualified` | each failing capability, as FR-353 names it |
| `lifecycle-matrix` | every `Case` of FR-565's `lifecycle_matrix()` gives a document or item whose category and exit code equal the case's expected ones | `lifecycle-matrix/<verb>/<kind>` for each failing case |
| `parity` | FR-563's runner over every non-interpreter backend the FSL workspace links reports no finding | `parity/<backend>` with the backend's findings |

The `lifecycle-matrix` part passes when every `Case` passes.

When the workspace links no non-interpreter backend, the `parity` part is
reported `no-backend` and passes: the final path is then the interpreter
alone, which the other two parts cover. Every parity finding, a
`reference-fault`, `reference-prepare-limit`, `generator-exhausted` or
`unbuildable-case` included, fails the part. FR-353's corpus preflight governs
`qualify` before any part runs, and its refusal exits 2 before any vector
executes. A `ParityRefusal` for an unreadable corpus, a document-level failure
only (FR-563), is likewise a preflight refusal of `qualify`. In a corpus that
passes the preflight, a problem confined to one vector refuses nothing: the
`corpus` part settles it per vector (FR-350), and where the parity runner
selects that vector it is an unbuildable case, which fails the `parity` part
when FR-563 records `unbuildable-case` for it.

The FR-352 report gains one `parts` member naming each part and its result;
its capability coverage is unchanged. The FSL version the report names is the
build's own: `env!("CARGO_PKG_VERSION")` of the `filament-spec-language`
package the gate ran against, never a version written into the gate's
source.

When the host supplies a backend, the `parity` part SHALL report its kind
as `parity/<backend>` in text and in the JSON part's `backends` member. A
kind SHALL report `failed` if any instance of that kind has a nonzero
FR-563 finding count, and `passed` otherwise. The `parity` part retains the
aggregate result and findings, including native-outcome findings. With no
supplied backend the part SHALL omit the `backends` member.

When the host or test replacement supplies backend descriptors,
qualification SHALL apply FR-563's kind rules before executing any part.
When a descriptor fails validation, qualification SHALL refuse with exit 2
and no verdict.
Qualification SHALL pass its invocation cancellation handle to the parity
runner. If that handle cancels parity, qualification SHALL return the
existing cancellation error with the caller's cause and no verdict.

Driver SHALL host the official qualification frontend above FSL and CG.
That frontend SHALL invoke the FSL qualification library's `corpus`,
`lifecycle-matrix` and `parity` parts together, using FR-565's
`lifecycle_matrix()` and the non-interpreter backends linked into that build.
The Driver SHALL supply native analysis through its sole public analysis
operation, the same operation its user-facing analysis path calls.
`AnalyzeNegotiation`, `run_engines`, `profile_of`, the manifest and item
conversions, disposition readback, diagnostic conversions and their table
tests SHALL have one implementation home in Driver.

The FSL qualification library SHALL accept a production execution port for
that operation using the existing public FSL request path, `RunLimits`,
`CommandLimits`, cancellation, `RunResult` and `RunError` types. It SHALL
preserve the complete typed analysis outcome, including root refusal and
nested item diagnostics. The port SHALL preserve the caller's limits,
cancellation and source identities. It SHALL introduce no mirrored request
or result type, new wire format, or FSL compile dependency on Driver or CG.
FSL SHALL NOT supply a second negotiation implementation or invoke a
subprocess when the port is absent. A run requiring the operation without
its host SHALL produce the typed preflight qualification refusal of
[FR-353](FR-353-settle-the-complete-v1-qualification-verdict.md), before any
part runs.

The FSL library entry `fsl_qualification::qualify::run(inputs: &QualifyInputs)` and the
legacy `cargo run --package xtask -- qualify` entry SHALL remain available;
neither entry SHALL silently replace a required Driver host with local
negotiation. The production execution port SHALL be available independently
of `test-support` and SHALL NOT replace a parity reference or backend.
Under `fsl-qualification`'s `test-support` feature, `QualifyInputs` also accepts a
replacement matrix cell set, replacement backends, a substituted parity
reference and a replacement parity generated-unit count, so a test can make
each part fail without running the default generated units; the command line
offers none of them. With no replacement, and always from the command line,
the `parity` part takes FR-295's default seed and count 10,000 and
`ParityLimits::default()`. The replacement count sets how many units are
generated and excuses no finding on a unit that runs. The exit contract stays
FR-353's: 0 when `qualified`, 1 when any part fails, 2 on a refusal before a
verdict. The `complete-v1: qualified` label keeps FR-353's meaning and also
requires the `lifecycle-matrix` and `parity` parts to pass.

A non-interpreter backend's results are on the final path only through the
`parity` part: a backend the build links and the parity part has not passed
leaves the run `not-qualified`.

### Specialized Runtime operations

For FR-350's source-backed native model-based testing, verification-plan
execution and value-synthesis modes, Driver SHALL supply the existing public
provider-aware run operation through the same selected production host.
The operation SHALL receive the original path, `RunLimits`, caller
`RequestOverrides` and cancellation without substitution. It SHALL reuse
Driver's existing negotiation and engine assembly; the plan coordinator
receives the selected negotiator and providers for the methods its steps
actually execute. No local no-analysis sentinel, copied registry or alternate
runtime may replace that operation.

The port SHALL retain the existing `RunResult`/`RunError` distinction and
their owned sources and diagnostics. A specialized successful run whose
`outcome` is absent SHALL retain its complete native value and public exit,
not acquire a synthetic lifecycle outcome. An operation error SHALL retain
the actual public Execute diagnostic document. The production port adds no
mirror result type, wire format or FSL dependency on Driver or CG. A selected
specialized vector without its required host SHALL receive the same typed
preflight host refusal before any qualification part executes; neither the
library nor the legacy entry silently supplies a substitute.

The full corpus, lifecycle-matrix and parity assembly remains mandatory.
FR-563's current corpus selection has function entries only, so the three
recognized specialized Runtime modes SHALL be counted as not selected by
that part. A passing corpus outcome establishes no parity comparison for
them. The existing function-case findings, generated parity units and
`no-backend` rule remain unchanged; a real parity finding still makes the
assembly `not-qualified`.

## Inputs

FR-353's inputs; the FR-565 cases; the non-interpreter backends the
workspace links; the Driver-supplied production analysis operation where the
selected run requires native analysis.

## Outputs

The FR-352 report with the three parts and the verdict; the exit code.

## Behavior

- The `qualify` gate shall run the `corpus`, `lifecycle-matrix` and `parity`
  parts in every run.
- When all three parts pass, the gate shall report `qualified` and exit 0.
- If a `lifecycle-matrix` case's category or exit code differs from the
  case's expected one, then the gate shall report `not-qualified`, naming
  `lifecycle-matrix/<verb>/<kind>`, and exit 1.
- If the parity runner reports a finding for a linked backend, then the
  `qualify` gate shall report `not-qualified`, naming `parity/<backend>`, and exit 1.
- When the workspace links no non-interpreter backend, the gate shall report
  the `parity` part `no-backend` and treat it as passed.
- If the parity runner records `unbuildable-case` for a vector of a corpus
  that passes FR-353's preflight, then the gate shall report `not-qualified`,
  naming `parity/<backend>`, and exit 1 without refusing.
- The `qualify` command line shall offer no setting of the parity
  generated-unit count.
- The FR-352 report shall name each part and its result.
- The FR-352 report shall name as the FSL version the
  `filament-spec-language` package's `CARGO_PKG_VERSION` from the build that
  ran.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-567-AC-1 | Over FR-353-AC-1's passing fixture corpus, with every matrix case passing and a linked test backend that delegates to the interpreter, `qualify` reports `complete-v1: qualified`, names the three parts as passed, and exits 0. | Test (TC-1396) |
| FR-567-AC-2 | Through `fsl_qualification::qualify::run` under `test-support`, the AC-1 run with the matrix case set replaced by one whose `check`/`refusal` case expects exit 21 reports `not-qualified`, naming `lifecycle-matrix/check/refusal`, and exits 1, although the `corpus` part passes. | Test (TC-1396) |
| FR-567-AC-3 | Through `fsl_qualification::qualify::run` under `test-support`, the AC-1 run with FR-295-AC-1's rounding backend supplied in place of the delegating one reports `not-qualified`, naming `parity/jit` and the finding, and exits 1. | Test (TC-1396) |
| FR-567-AC-4 | The AC-1 run with no non-interpreter backend linked reports the `parity` part `no-backend` and `complete-v1: qualified`, exit 0; the AC-1 run whose parity reference (substituted under `test-support`) returns `Fault` reports `not-qualified`, naming `parity/jit` with a `reference-fault` finding, exit 1. | Test (TC-1396) |
| FR-567-AC-5 | The AC-1 report's FSL version is the filament-spec-language crate version (the root package's version, not the `xtask` crate's) and equals `env!("CARGO_PKG_VERSION")` evaluated in the `filament-spec-language` crate of the same build; built from a scratch copy whose `filament-spec-language` package version is changed to `9.9.9`, the report names `9.9.9`. | Test (TC-1396) |
| FR-567-AC-7 | Through `fsl_qualification::qualify::run` under `test-support`, the AC-1 run with a replacement generated-unit count of 3 and a delegating backend that counts its `prepare` calls passes, with one call for each corpus parity case and three more; `cargo xtask qualify` given `--count 3` refuses it as a malformed argument, exit 2; with no replacement the `parity` part takes FR-295's default seed, count 10,000 and `ParityLimits::default()`. | Test (TC-1396) and Inspection |
| FR-567-AC-8 | The AC-1 run over a corpus that passes the preflight and also holds a `runtime`/`run` vector that expects a value and names an absent source file does not refuse: it executes the other vectors, reports `not-qualified`, naming `parity/jit` with an `unbuildable-case` finding carrying that vector id, and exits 1; the AC-1 run over a corpus with two vectors of one id, and the AC-1 run over a corpus with a parent-traversing input path, each refuse under FR-353's preflight before any part runs, calling no backend's `prepare`, give no verdict and exit 2. | Test (TC-1396) |
| FR-567-AC-9 | Through the official Driver host, a passing corpus containing native analysis runs all three parts and reports their results together. The analysis vector traverses the same public Driver operation as user-facing analysis and retains the independently expected complete outcome, including an envelope with root refusal and nested item diagnostics. A matrix mismatch and a parity finding each make this hosted run `not-qualified` even when the corpus passes. | Test |
| FR-567-AC-10 | The library and legacy entry remain callable. A run requiring native analysis without the production host refuses before any vector, matrix case or parity preparation executes, emits no verdict or coverage report and exits 2 under FR-353. Neither entry falls back to local negotiation or a subprocess. | Test |
| FR-567-AC-11 | The production port uses existing FSL path, limits, cancellation and result/error types; it is present without `test-support`, introduces no FSL-to-Driver or FSL-to-CG compile edge, and does not select a replacement parity oracle or backend. Driver owns the only negotiation, engine construction and conversion implementation and its table tests. | Inspection |
| FR-567-AC-16 | `fsl-qualification` is a product package with no normal or build dependency path to `xtask`, `fsl-conformance` or `fsl-jit`; `xtask` depends on `fsl-qualification` and retains only command and gate glue; no shipped FSL package has a normal or build dependency on `xtask`. | Inspection |
| FR-567-AC-17 | The architecture dependency guard accepts the live workspace graph and rejects fixture normal and build edges from shipped packages to `xtask`, while allowing a dev-only fixture edge. | Test |
| FR-567-AC-12 | A hosted analysis call receives the selected request path, caller limits and cancellation token without substitution; its full typed result retains source identities and diagnostics. The hosted AC-1 report satisfies AC-5, including its same-build equality assertion and scratch-package version `9.9.9` control. | Test |
| FR-567-AC-13 | Through the official selected Driver host, FR-350's specialized testing, executing-plan and value-synthesis vectors invoke the real provider-aware public run operation with the original path, effective RunLimits/RequestOverrides and cancellation. A negotiated-method plan control reaches that host's actual negotiator and providers; a model_based_test step retains its existing non-negotiated method. The complete specialized values/public refusal documents retain their source and diagnostic identities; no copied registry or local sentinel runs instead. | Test |
| FR-567-AC-14 | A selected specialized vector without its required host refuses before corpus, lifecycle-matrix or parity work, with the existing typed preflight refusal and exit 2. Both the library and legacy entry retain this behavior; no subprocess, alternate runtime or fabricated lifecycle result repairs an absent host or absent outcome on a valid specialized run. | Test |
| FR-567-AC-15 | With a linked delegating backend and a fixture containing one valid function-entry vector plus one valid vector of each specialized family, parity compares the function case and its generated units and reports three corpus vectors not selected. Those specialized vectors gain no executed or passed parity comparisons from matching the corpus oracle. Existing selected-function unbuildable findings, all three-part failures and no-backend handling remain unchanged. | Test |
| FR-567-AC-18 | With the FR-563-AC-24 child supplied through the public host entry and a passing corpus and lifecycle matrix, text and JSON report `parity/aot` as `passed` for the correct child and `failed` for the wrong child, with qualification exits 0 and 1 respectively. Supplying both children gives one failed `parity/aot` result in either descriptor order and retains the wrong child's finding. A run without a supplied AOT backend has no `parity/aot` result. | Test |
| FR-567-AC-19 | A mismatching backend descriptor refuses before any qualification part runs, with exit 2 and no verdict. When a backend cancels the caller's token during parity preparation, qualification returns the existing typed cancellation with the same cause and no verdict. | Test |

## Dependencies

- [FR-350](FR-350-run-the-conformance-corpus-against-fsl.md), [FR-352](FR-352-report-capability-coverage.md), [FR-353](FR-353-settle-the-complete-v1-qualification-verdict.md): the corpus run, the report and the verdict, whose "if and only if" names the two parts this requirement adds.
- [FR-563](FR-563-run-the-parity-gate-and-fail-on-any-difference-from-the-interpreter.md): the parity runner.
- [FR-565](FR-565-publish-the-lifecycle-matrix-cases-the-driver-cli-half-runs.md): the matrix cases.
- [FR-287](FR-287-reach-fsl-through-the-driver-cli.md): the driver CLI that calls these operations.
- FSpec FR-306: backend parity.

## Overlap

Driver hosts the complete qualification assembly and also qualifies its CLI
half of the matrix (FR-565). FSL retains ownership of the corpus, matrix and
parity library machinery, including the parity of `fsl-aot`'s build-and-run
harness (FR-563). Driver also runs the real-generator AOT parity run.

## References

- QSL-390 (ARCH-50).

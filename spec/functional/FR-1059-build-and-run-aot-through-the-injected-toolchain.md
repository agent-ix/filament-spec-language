---
id: FR-1059
org: agent-ix
title: "Build and run AOT through the injected toolchain"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/US-030, type: traces_to }
  - { target: ix://agent-ix/filament-spec-language/ADR-029, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-294, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-295, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-563, type: depends_on }
  - { target: ix://agent-ix/filament-specification/FR-331, type: references }
---
# FR-1059: Build and run AOT through the injected toolchain

## Description

FSL's `fsl-aot` SHALL implement ExecutionBackend by building the injected
generator's FR-331 artifacts with the caller-named toolchain during prepare
and executing the resulting artifact as a child process during call or
evaluate. Ownership and forbidden dependency edges remain ADR-029 EB-6 and
ADR-011 FB-11.

## Inputs

The checked package and selected entries; the injected generator; an explicit
toolchain identity (executable, version, target and build options);
`PrepareLimits`, the caller-owned preparation meter and preparation
cancellation input, per-call limits, admitted inputs and evaluation
cancellation.

At the same-run AOT seam, the package owner SHALL supply a typed
`PackageAbi` value derived from the checked package being prepared. It is an
opaque, equality-comparable ABI identity: it is neither inferred from source
text nor reconstructed from a serialized artifact. The selected entry,
package ABI and preparation controls travel together to the injected
generator; this contract does not prescribe the ABI's byte representation.

## Outputs

Prepared AOT entries or PrepareFailure; the unchanged seam evaluation or
CallFailure from the framed child response.

## Behavior

- The generator SHALL return the existing FR-331 artifacts and
  occurrence-keyed source map for the negotiated entries. Unsupported
  entries SHALL emit no executable entry and retain their typed causes.
- The build SHALL use only the named toolchain and explicit inputs, without
  ambient toolchain discovery, network dependency resolution or a shell
  command assembled from source names. Equal artifact bytes, toolchain
  identity, target and options SHALL yield equal executable bytes before
  relocation and call-input-dependent state, excluding no timestamps or
  paths unless the toolchain canonicalizes them before publication.
- Prepare SHALL charge one compile_work_units unit before each translated
  checked node and code_bytes for every retained artifact's bytes as
  FR-294 requires. The same-run AOT seam SHALL pass the owner-supplied
  `PackageAbi`, the caller's `PrepareLimits`, the same caller-owned
  preparation meter and the preparation cancellation input to generation.
  The generator SHALL use that meter and cancellation input for translation;
  it SHALL NOT create a separate compile-work counter or convert a preparation
  stop into a logical evaluation stop. The preparation meter and cancellation
  input are distinct from the per-call semantic meter and evaluation
  cancellation. Build cancellation SHALL terminate and reap the toolchain
  child and return `PrepareFailure::Cancelled` with no prepared artifact.
- A prepared entry SHALL retain the exact `PackageAbi` supplied at its
  same-run seam. Admission before execution SHALL compare that typed value
  with the ABI of the checked package selected for the run; a missing or
  unequal value SHALL return a typed preparation failure before invoking the
  child. ABI equality SHALL NOT be established by comparing only selected
  entry names or source bytes.
- Call and clause evaluation SHALL use ADR-029 PL-3 framing, carrying the
  admitted semantic inputs, exact caller limits and cancellation state. The
  child SHALL run the same semantic charge schedule as the interpreter and
  return consumed charges and stop details; the parent SHALL validate that
  response before accepting the result. Parent serialization and waiting
  SHALL NOT add charges to the semantic evaluation budget.
- Cancellation during a call SHALL reach the child at semantic charge
  points. The parent SHALL terminate and reap a cancelled child before
  returning, and SHALL NOT reuse its partial response as a value.
- A malformed, missing or extra response, wrong entry identity, impossible
  charge record or unexpected child termination SHALL return Fault without
  a verdict. An ordinary child evaluation refusal, undefined or incomplete
  SHALL retain its typed cause and location rather than become Fault.
- FSL qualification SHALL inject only fsl-conformance's test fixture
  generator. The Driver host SHALL supply lower then generate for production
  runs and own real-generator AOT parity. Neither route SHALL introduce an
  FSL dependency on Driver, CG or IR, including a subprocess fallback.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1059-AC-1 | An injected Rust fixture generator and explicit toolchain build selected entries once; ten calls reuse the prepared artifact and match the interpreter, including clause detail records. Two clean builds with equal inputs yield equal executable bytes; changing an explicit target or build option is recorded as a different toolchain input. No ambient PATH or network resolution changes the selected toolchain. | Test |
| FR-1059-AC-2 | With the fixture's measured translated-node count N and retained artifact bytes B, prepare succeeds at N and B and returns FR-294 Limit at N−1 and B−1 naming the counter reached. The same-run generator observes the caller's preparation meter and cancellation input, and the prepared entry retains the exact typed `PackageAbi` supplied for its checked package. Removing or changing that ABI causes typed preparation refusal before child invocation. Preparation cancellation during generation and toolchain build returns `PrepareFailure::Cancelled`, leaves no prepared artifact and no live child; it never becomes a logical evaluation stop. | Test |
| FR-1059-AC-3 | Calls at zero, exact and one-under semantic work limits match the interpreter's outcome, charge point, typed cause, location and losses. Capture reproduces the same ordered charges across the child boundary; cancelling during evaluation reaps the child and returns cancellation without a result. | Test |
| FR-1059-AC-4 | Fixture children with truncated or duplicate frames, wrong entry identity, an out-of-range charge total or an unexpected exit each yield Fault and no value; ordinary Undefined and Incomplete frames retain their interpreter payload. Dependency inspection finds no Driver, CG or IR edge in fsl-aot or its FSL qualification path. | Test |

## Dependencies

This requirement adds criteria for the already assigned FSL AOT ownership;
it makes no claim of an existing fsl-aot implementation. The caller-facing
CLI spelling for naming a toolchain belongs to the Driver's contract.

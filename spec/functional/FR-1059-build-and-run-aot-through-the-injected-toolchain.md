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
`PrepareLimits`, preparation cancellation, per-call limits, admitted inputs
and evaluation cancellation. At the FR-294 prepare boundary, `fsl-aot` creates
one `PrepareMeter` from the supplied limits and cancellation input.

When `fsl-aot` receives FR-294 `prepare` for a checked package, it SHALL obtain
that package owner's opaque, equality-comparable `PackageAbi` and pass the
same value with each selected entry to the injected generator. The ABI is not
inferred from source text or reconstructed from a serialized artifact; its
representation is owner-defined.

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
- At the FR-294 prepare boundary, `fsl-aot` SHALL create one `PrepareMeter`
  from the exact `PrepareLimits` and cancellation input, then pass that same
  meter and cancellation input to the generator. The generator SHALL charge
  the meter before each translated node and retained artifact byte; it SHALL
  NOT create or enforce a second preparation counter. The preparation
  meter and cancellation input are separate from the per-call semantic meter
  and evaluation cancellation, and preparation exhaustion SHALL remain a
  `PrepareFailure`, never a logical evaluation stop.
- `fsl-aot` SHALL retain the exact same-run `PackageAbi` with each prepared
  entry and compare it with the ABI attached to the built artifact before
  invoking the child. An unequal identity SHALL return
  `PrepareFailure::AbiMismatch` with no child invocation. Equality SHALL NOT
  be established by comparing selected entry names or source bytes.
- Cancellation during generator work or toolchain build SHALL terminate and
  reap the toolchain child and return `PrepareFailure::Cancelled` with no
  prepared artifact.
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
| FR-1059-AC-2 | With the fixture's measured translated-node count N and retained artifact bytes B, prepare succeeds at N and B and returns FR-294 `PrepareFailure::Limit` at N−1 and B−1 naming the reached counter. | Test |
| FR-1059-AC-3 | Calls at zero, exact and one-under semantic work limits match the interpreter's outcome, charge point, typed cause, location and losses. Capture reproduces the same ordered charges across the child boundary; cancelling during evaluation reaps the child and returns cancellation without a result. | Test |
| FR-1059-AC-4 | Fixture children with truncated or duplicate frames, wrong entry identity, an out-of-range charge total or an unexpected exit each yield Fault and no value; ordinary Undefined and Incomplete frames retain their interpreter payload. Dependency inspection finds no Driver, CG or IR edge in fsl-aot or its FSL qualification path. | Test |
| FR-1059-AC-5 | A fixture generator charges the exact `PrepareMeter` created once by the FR-294 backend at the prepare boundary before each translated node and retained artifact byte. The observed counters equal N and B at successful completion; the generator performs no separate bound check or local counting. | Test |
| FR-1059-AC-6 | Cancellation after a fixed translated-node prefix returns `PrepareFailure::Cancelled` with no prepared artifact and no logical evaluation stop. | Test |
| FR-1059-AC-7 | Cancellation during toolchain build returns `PrepareFailure::Cancelled`, leaves no prepared artifact and no live child. | Test |
| FR-1059-AC-8 | A prepared entry retains the same-run package owner's `PackageAbi`. A built artifact carrying a different ABI returns `PrepareFailure::AbiMismatch` before child invocation; the matching ABI invokes the child. | Test |

## Dependencies

This requirement adds criteria for the already assigned FSL AOT ownership;
it makes no claim of an existing fsl-aot implementation. The caller-facing
CLI spelling for naming a toolchain belongs to the Driver's contract.

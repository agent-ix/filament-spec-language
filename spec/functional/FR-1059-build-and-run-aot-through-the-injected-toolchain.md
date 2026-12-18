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
`PrepareLimits`, the caller's preparation cancellation handle, per-call
limits, admitted inputs and evaluation cancellation. Under FR-294, the owner
of each prepare constructs exactly one meter from that invocation's limits
and cancellation. `fsl-eval::execute` owns the runtime prepare and uses its
`ExecuteLimits::prepare`; the FR-563 parity runner owns each parity prepare
and uses the FR-294 defaults. The backend and injected generator receive only
that meter.

When a caller invokes FR-294 `prepare` for a checked package, `fsl-aot` SHALL
obtain the opaque, equality-comparable `PackageAbi` from the crate that
produced that same-run checked package and pass the same value with each
selected entry to the injected generator. The ABI is not inferred from source
text or reconstructed from a serialized artifact; its representation is
owner-defined. FSL's preparation seam compares the typed identity from the
same-run package with the identity returned by the built artifact; the
package-format owner defines any serialization used for FR-306 binding.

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
- The owner of each prepare invocation SHALL construct exactly one
  `PrepareMeter` from its exact `PrepareLimits` and `Cancel` and pass only
  that meter to the backend. For runtime execution the owner is
  `fsl-eval::execute`; for parity it is the FR-563 runner.
- When `fsl-aot` calls its generator, the generator SHALL charge the same meter
  once per translated node and once per generated block using each block's
  exact byte length before retaining it; assembling or retaining already
  charged blocks adds no charge. The generator SHALL NOT create a second
  counter or receive copied limits or cancellation inputs. Preparation
  exhaustion remains a `PrepareFailure`, separate from per-call semantic
  limits and evaluation cancellation.
- When the injected toolchain returns a built artifact, `fsl-aot` SHALL compare
  its ABI with the exact same-run `PackageAbi` retained for that entry before
  accepting the prepared entry or invoking the child. If the identities are
  unequal, `fsl-aot` SHALL return `PrepareFailure::AbiMismatch` with no child
  invocation.
  Equality SHALL NOT be established by comparing selected entry names or
  source bytes.
- Cancellation during generator work or toolchain build SHALL terminate and
  reap the toolchain child and return `PrepareFailure::Cancelled` with no
  prepared artifact.
- Call and clause evaluation SHALL use ADR-029 PL-3 framing, carrying the
  admitted semantic inputs, exact caller limits and cancellation state. The
  child SHALL run the same semantic charge schedule as the interpreter and
  return consumed charges and stop details; the parent SHALL validate that
  response before accepting the result. The parent process SHALL NOT add
  semantic evaluation charges for serialization or waiting.
- Cancellation during a call SHALL reach the child at semantic charge
  points. The parent SHALL terminate and reap a cancelled child before
  returning, and SHALL NOT reuse its partial response as a value.
- When the child returns a malformed, missing or extra response, wrong entry identity,
  impossible charge record or unexpected termination, `fsl-aot` SHALL return Fault
  without a verdict.
- When the child returns an ordinary evaluation refusal, undefined or incomplete
  result, `fsl-aot` SHALL retain its typed cause and location rather than return Fault.
- FSL qualification SHALL inject only fsl-conformance's test fixture
  generator. The Driver host SHALL supply lower then generate for production
  runs and own real-generator AOT parity. Neither route SHALL introduce an
  FSL dependency on Driver, CG or IR, including a subprocess fallback.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1059-AC-1 | An injected Rust fixture generator and explicit toolchain build selected entries once; ten calls reuse the prepared artifact and match the interpreter, including clause detail records. Two clean builds with equal inputs yield equal executable bytes; changing an explicit target or build option is recorded as a different toolchain input. No ambient PATH or network resolution changes the selected toolchain. | Test |
| FR-1059-AC-2 | With the fixture's translated-node count N and total generated-block bytes B, prepare succeeds at N and B and returns FR-294 `PrepareFailure::Limit` at N−1 and B−1 naming the reached counter. Each generated block contributes its exact byte length once before retention. | Test |
| FR-1059-AC-3 | Calls at zero, exact and one-under semantic work limits match the interpreter's outcome, charge point, typed cause, location and losses. Capture reproduces the same ordered charges across the child boundary; cancelling during evaluation reaps the child and returns cancellation without a result. | Test |
| FR-1059-AC-4 | Fixture children with truncated or duplicate frames, wrong entry identity, an out-of-range charge total or an unexpected exit each yield Fault and no value; ordinary Undefined and Incomplete frames retain their interpreter payload. Dependency inspection finds no Driver, CG or IR edge in fsl-aot or its FSL qualification path. | Test |
| FR-1059-AC-5 | `fsl-eval::execute` constructs one meter from the runtime request's limits and cancellation handle, and an instrumented fixture verifies that the same meter reaches the backend and generator. For a parity prepare, the FR-563 runner constructs the meter from FR-294's default prepare limits and its run cancellation handle, and the same meter reaches the backend and generator. The generator charges each translated node and each generated block's exact byte length once before translation or retention; counters equal N and B at success, with no second counter or copied limits/cancellation inputs. | Test |
| FR-1059-AC-6 | Cancellation after a fixed translated-node prefix returns `PrepareFailure::Cancelled` with no prepared artifact and no logical evaluation stop. | Test |
| FR-1059-AC-7 | Cancellation during toolchain build returns `PrepareFailure::Cancelled`, leaves no prepared artifact and no live child. | Test |
| FR-1059-AC-8 | A prepared entry retains the same-run package owner's `PackageAbi`. A built artifact carrying a different ABI returns `PrepareFailure::AbiMismatch` before child invocation; the matching ABI invokes the child. | Test |
| FR-1059-AC-9 | A mismatching built artifact returns `PrepareFailure::AbiMismatch` with a `subject` identifying the same-run checked package and selected entry, `expected` equal to that package's `PackageAbi`, and `actual` equal to the built artifact's `PackageAbi` of the identical type. `execute` preserves the same typed values in `CallFailure::AbiMismatch` as specified by FR-401-AC-14. | Test (TC-760) |

## Dependencies

This requirement adds criteria for the already assigned FSL AOT ownership;
it makes no claim of an existing fsl-aot implementation. The caller-facing
CLI spelling for naming a toolchain belongs to the Driver's contract.

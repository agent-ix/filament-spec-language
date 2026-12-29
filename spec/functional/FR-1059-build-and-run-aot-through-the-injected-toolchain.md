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
PrepareLimits, per-call limits, admitted inputs and cancellation.

## Outputs

Prepared AOT entries or PrepareFailure; the unchanged seam evaluation or
CallFailure from the framed child response.

## Generated crate and identity

The AOT generator SHALL return one uncompressed USTAR archive per emitted
crate. Each entry SHALL be a regular file with a unique portable relative
path in ascending byte order. The writer SHALL use mode 0644, zero uid,
gid and modification time, empty owner and group names, zero padding and
exactly two trailing zero blocks. The archive SHALL include `Cargo.toml`,
`Cargo.lock`, `src/main.rs`, the exact projected bytes as `plan.json`,
the exact admitted package bytes as `package.qpkg`, and an `aot.json` descriptor with
version `filament.aot-crate/v1`. The descriptor SHALL name the checked
package, ordered selected occurrence keys, exact executor interface and
dependency identities, and the package and plan digests. The FR-331 source
map SHALL address byte ranges in the archive, using the regular file
payload offsets for mapped generated Rust and plan data. Archive headers,
padding and launcher plumbing need no mapping.

FSL SHALL encode the descriptor and its versioned projection as canonical
RFC 8785 JSON using `filament-canonical`. The projection uses exact decimal
strings for quantities outside the JSON safe-integer range and FSpec FR-181
for typed values. FSL SHALL own the projection, including control
flow, operand constants and representations, source locations and selected
entry order. The projection SHALL have a version, express references by
stable checked-package and occurrence identities, and avoid process
addresses or private Rust or JIT frame layouts. The FSL codec SHALL
preserve selected entries in request order and functions, blocks,
instructions, slots and operands in their typed plan index order. CG SHALL
use the bytes produced by that codec. The FSL executor SHALL
admit the projection against its declared version and the admitted checked
package identity. The projection SHALL be closed over the runtime data it
requires. The executor may rebind checked references using the embedded
package if strict admission requires no unavailable dependency, extension or
catalog inputs. When the selected entry requires a reference or authority
outside the frozen projection and embedded package, the generator SHALL
refuse that entry naming the construct and checked locus. CG SHALL render
the plan's control flow and reference the
FSL executor's operations and frame interfaces. The shared executor SHALL
implement those operations and frame semantics. The child SHALL use the
projected plan data and linked executor without checking source, lowering a
checked entry again or invoking a different evaluation backend.

The shared executor SHALL expose a checked `run_frame_address` adapter for
immediate backend dispatch of a prepared call frame. It SHALL return the
process-local address of the first argument word as a signed 64-bit runtime
word, and SHALL reject an invalid or closed frame index or an address that
does not fit that word. For an empty frame the returned address SHALL NOT be dereferenced.
For a non-empty frame the address is valid only while the frame's argument
storage remains live and unchanged. It SHALL NOT be serialized in the archive
projection or PL-3 messages.

The package digest SHALL be SHA-256 of the exact E5 package bytes. The
plan digest SHALL be SHA-256 of the ASCII prefix `filament.aot-plan/v1`
followed by a zero byte and the exact canonical plan projection bytes.
The crate digest SHALL be SHA-256 of the exact archive bytes. All three
digests SHALL render as lower-case hexadecimal. The crate digest is
recorded outside the archive. The published crate identity SHALL bind the
crate digest; it does not replace the exact FR-331 artifact bytes or source
map. These digests identify inputs and outputs within an invocation. They
grant no authority to install or reuse an executable.

The driver SHALL bind the source route's typed `EmittedPackage`, or the
strict handoff admission paired with its original bytes, to the checked
package and admitted dependency closure of the current invocation. The
AOT backend SHALL retain that binding as expected input before prepare.
The backend SHALL accept builds only from the trusted linked generator
called during this prepare. Provider-produced `generate` artifacts carry
no build or execution authority.

The materializer SHALL validate the archive representation and its byte
bounds before extracting regular files beneath a fresh private build root.
The materializer SHALL restrict paths to ASCII letters, digits, period,
underscore, hyphen and slash and refuse empty components, dot and dot-dot
components, absolute paths, case-insensitive duplicates, links, special
files, malformed headers or padding and extra data after the terminator.
The parent SHALL check the archive against its independently known binding,
selected occurrences, pinned executor interface and exact runtime lock.
The parent SHALL check the archived package bytes against the binding and
recompute the plan and crate digests from the bounded bytes supplied by the
linked generator during the current prepare. The backend SHALL reject a
target that cannot execute on the host before publishing a prepared
artifact. The standalone generate operation emits an archive without
requiring a build. The build SHALL use approved Cargo targets and locked
offline runtime dependencies supplied as explicit local toolchain inputs.
The materializer SHALL refuse crate-supplied build scripts, extra targets
and artifact-selected dependencies. Format version, executor interface, lockfile, explicit
toolchain identity, target and build options collectively bound artifact
reproducibility to the admitted inputs.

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
- Prepare SHALL enforce FR-294's translation-node and code-byte bounds before
  publishing a prepared artifact. The generator SHALL receive the same bounds
  and cancellation capability, so it cannot bypass node translation limits.
  Build cancellation SHALL terminate and reap the toolchain child and return
  Cancelled with no prepared artifact.
- The parent and child SHALL exchange version `filament.aot-call/v1`
  messages using ADR-029 PL-3 framing. Each frame contains `protocol`,
  `request_id`, `kind` and `body`. The parent assigns `request_id` and
  sends one `call` or `evaluate` frame. Its body contains `package_digest`,
  `plan_digest`, `occurrence`, `inputs`, `limits` and `state`.
  The child replies with one `result` frame echoing the request ID; its
  body repeats the digests and occurrence and supplies `outcome` and
  `state_delta` for diagnostic usage only. A `cancel` frame from the parent repeats the request ID
  and carries the typed cancellation cause in `body.cause`.
  The protocol SHALL encode semantic values as FSpec FR-181 typed values
  and clause observations with their FR-106 bindings and exact occurrence
  identities. The child SHALL preserve the evaluator's typed outcome,
  clause details, source location, losses and common stop record. The
  parent SHALL validate the entire response against the original request
  before accepting the result. The child boundary exposes no Rust layout
  or Cranelift calling convention.
- The parent SHALL retain its existing storage owner and caller bounds across
  calls. When the parent is about to launch a child, the parent SHALL derive the child's byte
  limit and deadline from its remaining allowance and reserve the child byte
  limit with that owner. The request SHALL carry that cap and deadline with the
  applicable value-size, live-frame and search bounds. The parent SHALL hold
  the reservation until the child returns or is reaped. The child SHALL enforce
  its assigned byte limit and deadline and observe the request's semantic value
  and search bounds and cancellation. Child-reported resource use is
  diagnostic only. The parent SHALL release the reservation after reaping and
  admit a returned result using the existing owner before publication. A
  failed or cancelled exchange SHALL publish no result and release transient
  reservations before returning.
- While a call is running, the parent SHALL propagate cancellation to the child. The
  parent SHALL terminate and reap a cancelled child before
  returning, and SHALL NOT reuse its partial response as a value.
- The parent SHALL return Fault without a verdict on a malformed, missing
  or extra response, mismatched identity, impossible stop record or
  unexpected child termination. The parent SHALL preserve the typed cause
  and location of ordinary child evaluation refusal, undefined or incomplete
  outcomes.
- FSL qualification SHALL inject only fsl-conformance's test fixture
  generator. The Driver host SHALL compose FSL typed-plan lowering and CG
  crate rendering for production runs and own real-generator AOT parity.
  FSL SHALL keep both AOT routes free of Driver, CG and IR dependencies,
  including subprocess fallback.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1059-AC-1 | An injected Rust fixture generator and explicit toolchain build selected entries once; ten calls reuse the prepared artifact and match the interpreter, including clause detail records. Two clean builds with equal inputs yield equal executable bytes; changing an explicit target or build option is recorded as a different toolchain input. No ambient PATH or network resolution changes the selected toolchain. | Test |
| FR-1059-AC-2 | With the fixture's measured translated-node count N and retained artifact bytes B, prepare succeeds at N and B and returns FR-294 Limit at N−1 and B−1 naming the counter reached. Cancellation during generation and toolchain build returns Cancelled, leaves no prepared artifact and no live child. | Test |
| FR-1059-AC-3 | Calls under equal caller value, search, live-frame and storage bounds return the same semantic outcome, typed cause, location and losses as the interpreter. Caller-bound stops carry the common stop record across the child boundary; cancelling during evaluation reaps the child and returns cancellation without a result. | Test |
| FR-1059-AC-4 | Fixture children with truncated or duplicate frames, wrong entry identity, an impossible common stop record or an unexpected exit each yield Fault and no value; ordinary Undefined and Incomplete frames retain their interpreter payload. Dependency inspection finds no Driver, CG or IR edge in fsl-aot or its FSL qualification path. | Test |
| FR-1059-AC-5 | The same admitted package bytes, selected occurrences and generator inputs produce the same archive bytes, plan and crate digests and occurrence map from source and checked-package handoff. A changed plan or archive changes its corresponding digest. Each mapped archive range points into the expected regular file's payload and resolves to the same checked occurrence. | Test |
| FR-1059-AC-6 | The materializer refuses a version, identity, digest or archive-path violation before invoking the toolchain. A matching version, archive and package builds through the named toolchain with the locked dependency inputs offline. A child with a mismatched package, plan or request identity yields Fault and no evaluation. | Test |
| FR-1059-AC-7 | The production generator's focused qualification target checks the archive's Rust formatting, offline build and interpreter parity for each supported construct, including typed stops and refusals. Its coverage matrix lists each checked construct as emitted and exercised or refused by name with no artifact. Each change to the generator, shared executor or crate contract records that gate's result as pull-request evidence. | Test |
| FR-1059-AC-8 | With a pre-existing reservation in the caller's storage owner and a partially elapsed deadline, successive calls receive byte caps and deadlines derived from the remaining caller allowance. The parent holds each cap against that owner while the child runs and releases it after the child returns or is reaped. The child enforces its assigned byte cap and deadline. Changing a well-formed usage report changes only diagnostics. A malformed, duplicate or cancelled response publishes no evaluation and releases the reservation after reaping the child; any retained result is admitted against the existing owner. | Test |
| FR-1059-AC-9 | A crate generated from an admitted package-only handoff builds and executes with no source files or source resolver, matching the interpreter for the same entry. A selected entry whose runtime data requires unavailable import or extension authority returns a typed unsupported refusal naming the construct and checked location, without emitting a crate for that entry. | Test |
| FR-1059-AC-10 | Preparing an otherwise admitted crate with a toolchain target incompatible with the host returns a typed preparation failure before publishing an executable. No evaluation child launches. | Test |
| FR-1059-AC-11 | For a prepared call frame, `run_frame_address` returns the signed runtime word holding the first argument word's process-local address. A negative, out-of-range, or closed frame index returns a fault, and an address that cannot fit the signed runtime word returns a fault. An empty frame's returned address is not dereferenced. No frame address appears in the archive projection or PL-3 messages. | Test |

## Dependencies

This requirement adds criteria for the already assigned FSL AOT ownership;
it makes no claim of an existing fsl-aot implementation. The caller-facing
CLI spelling for naming a toolchain belongs to the Driver's contract.

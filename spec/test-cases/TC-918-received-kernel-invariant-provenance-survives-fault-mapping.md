---
id: TC-918
org: agent-ix
title: "Received typed kernel invariant provenance survives fault mapping"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-096
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-090
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-121
    type: references
  - target: ix://agent-ix/filament-exact/FR-369
    type: references
---
# TC-918: Received typed kernel invariant provenance survives fault mapping

## Description

Verify the received-kernel route separately from FSL-owned constructors.
Scope: FR-096-AC-19 and FR-090-AC-17; existing FR-121 fault terminal mapping
is a dependency, not a new replay-phase contract. Use the kernel's actual
typed cause set, without copying or extending its enum in FSL.

## Test Procedure

1. For every kernel CheckedInvariantCause admitted by the dependency type,
   supply a received `Refusal::CheckedInvariant { cause }` to S6a's stop
   conversion. Enumerate the causes exhaustively without a wildcard default.
   For payload-bearing causes, supply distinct valid typed IllTypedCause
   payloads and compare the retained typed values, not their display text.
2. Repeat at located and unlocated stop seams, and through public call and
   public evaluate fault propagation. Attempt kernel refusal-record creation;
   inspect the kernel code/cause accessors and the fault's provenance.
3. Send each resulting fault through replay's existing admission-fault and
   evaluation-fault paths. Inspect terminal classification, diagnostic,
   replay basis and retained typed provenance.
4. Verify mapping does not invoke evaluation or alter the received fault.
   Pair with ordinary kernel refusal, Undefined and Incomplete stops and a
   typed family refusal.
   Include an FSL-owned `boolean-value-expected` fault as a provenance-negative
   control, without manufacturing a kernel payload for it.

## Expected Results

Every received cause becomes `Err(InternalFault)` at S6a, code
`runtime_invariant`, category internal failure, invariant
`checked-program-invariant`, with the identical typed cause (and identical
typed nested payload where present) accessible as fault provenance. Located
and unlocated stops both produce faults, not Evaluations or refusal records.
Kernel `code()` and `cause()` are absent for CheckedInvariant. A newly admitted
kernel cause requires explicit enumeration, not a fallback cause.

Public mappings retain `CallFailure::Fault` and the original stage, invariant
and typed provenance. Both replay fault paths produce Failed with an
internal-failure diagnostic and unavailable basis; neither produces an
ordinary-refusal Inconclusive terminal. Mapping performs no evaluation and
preserves the received cause. Ordinary refusal/undefined/incomplete controls
retain their existing outcomes; an ordinary replay refusal remains
Inconclusive. The FSL-owned negative control has no synthetic kernel cause.

## Native Integer Capacity Vector

Scope: FR-096-AC-21. Supply `Refusal::CheckedInvariant { cause:
NativeIntegerCapacityBreach }` to S6a's stop conversion at a located and an
unlocated seam, and pair it with the kernel stop `IntegerOutOfDomain {
target: Int[-5, 9] }`. The capacity breach becomes `Err(InternalFault)` with
stage `S6a`, invariant `checked-program-invariant`, code `runtime_invariant`,
cause `established-invariant-broken`, category internal failure, no named
fields and `kernel_cause()` equal to `NativeIntegerCapacityBreach`; kernel
refusal-record creation returns none. The paired domain stop still builds the
`integer_out_of_domain` record with `expected` `Int[-5, 9]`.

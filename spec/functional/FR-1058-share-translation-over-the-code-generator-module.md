---
id: FR-1058
org: agent-ix
title: "Share translation over the code-generator module"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/US-030, type: traces_to }
  - { target: ix://agent-ix/filament-spec-language/ADR-035, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-294, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-561, type: depends_on }
---
# FR-1058: Share translation over the code-generator module

## Description

The checked-term translator SHALL be generic over
`cranelift_module::Module`, with JIT allocation and object emission confined
to module construction and finalization. This is the native translator's
module interface; it does not move CG's Rust generation into FSL or replace
the injected generator required by ADR-029 EB-6.

## Inputs

Checked entries, a code-generator module and one `PrepareMeter`. The runtime
`fsl-eval::execute` caller constructs the meter from its request's
`ExecuteLimits::prepare` and `Cancel`; each FR-563 parity prepare uses a meter
constructed by the runner from FR-294's default `PrepareLimits` and the run's
`Cancel`; each direct translator/backend test constructs one from its
test-owned limits and cancellation handle. The translator receives no
parallel limits or cancellation inputs.

## Outputs

Translated blocks, typed unsupported entries or PrepareFailure.

## Behavior

- One translator SHALL select operations, declare signatures and emit
  checked-term instructions for both a JITModule and an ObjectModule.
- The translator SHALL traverse expression trees and call dependencies
  iteratively, with pending state bounded by admitted prepare work, rather
  than reject an entry at a fixed host-recursion depth.
- The prepared value SHALL own the pool that holds operand constants, type
  descriptors and locations, and it SHALL remain immutable after prepare.
  The translator SHALL emit generated calls that retain FR-561's
  per-operation fixed-symbol shim boundary.
- The shared translator SHALL receive only the caller-owned
  `PrepareMeter` and use its node and code-byte charges and cancellation
  points; module selection SHALL NOT bypass prepare accounting or silently
  invoke another translator. Runtime execute, parity-runner and direct-test
  callers each own the one meter for their prepare as specified in FR-279,
  FR-563 and FR-294 respectively; the translator does not construct or
  duplicate it.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1058-AC-1 | The same translator type instantiates with JITModule and ObjectModule. For identical checked entries and target settings, emitted pre-relocation instruction bodies, imported operation symbols and entry signatures agree; target-specific finalization is the only module-specific branch. | Test |
| FR-1058-AC-2 | Checked expressions and acyclic dependency chains deeper than 192 and 10000 prepare without a fixed-depth unsupported result on a 512 KiB caller stack when the caller-owned `PrepareMeter` limits suffice; exact and one-under compile-work/code-byte limits and cancellation retain FR-294's result and charge points in both module modes. Runtime and parity callers use the limits assigned by FR-279 and FR-563; a direct test uses its test-owned limits. Each caller constructs one meter per prepare, and the shared translator receives only that meter. | Test |
| FR-1058-AC-3 | Pools contain constants, type descriptors and locations only, are immutable after prepare and remain alive while any generated entry runs; relocation inspection finds the per-operation shim targets of FR-561 and no operation-index dispatch interpreter in generated calls. | Inspection |

## Dependencies

ADR-035 retains Cranelift selection. An object-module instantiation is not
the Driver's production AOT generator or evidence that fsl-aot exists.

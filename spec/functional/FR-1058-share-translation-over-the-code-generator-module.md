---
id: FR-1058
org: agent-ix
title: "Lower checked terms for the JIT module"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/US-030, type: traces_to }
  - { target: ix://agent-ix/filament-spec-language/ADR-035, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-294, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-561, type: depends_on }
---
# FR-1058: Lower checked terms for the JIT module

## Description

The checked-term translator SHALL use the Cranelift module interface for
JIT code generation, with executable allocation confined to module
construction and finalization. ADR-029 EB-6 owns the separate Rust crate
generation and the shared FSL typed plan it consumes.

## Inputs

Checked entries, a code-generator module, PrepareLimits and cancellation.

## Outputs

Translated blocks, typed unsupported entries or PrepareFailure.

## Behavior

- One JIT translator SHALL select operations and declare signatures from
  the typed plan, then emit those instructions through JITModule.
- The translator SHALL traverse expression trees and call dependencies
  iteratively, with pending state bounded by admitted prepare work, rather
  than reject an entry at a fixed host-recursion depth.
- The prepared value SHALL own an immutable pool of operand constants,
  type descriptors and locations. Generated calls SHALL retain FR-561's
  per-operation fixed-symbol shim boundary.
- JIT translation SHALL use FR-294's translation-node and code-byte bounds
  and cancellation behavior through module finalization.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1058-AC-1 | Withdrawn with the Cranelift ObjectModule delivery path (QSL-1954). | Withdrawn |
| FR-1058-AC-2 | Checked expressions and acyclic dependency chains deeper than 192 and 10000 prepare without a fixed-depth unsupported result on a 512 KiB caller stack when translation-node and code-byte bounds suffice. Insufficient bounds and cancellation retain FR-294's typed JIT prepare result. | Test |
| FR-1058-AC-3 | Pools contain constants, type descriptors and locations only, are immutable after prepare and remain alive while any generated entry runs; relocation inspection finds the per-operation shim targets of FR-561 and no operation-index dispatch interpreter in generated calls. | Inspection |

## Dependencies

ADR-035 retains Cranelift selection for JIT. FR-1059 owns the generated
Rust crate path for AOT.

---
id: FR-1085
org: agent-ix
title: "Emit admitted checked plans for GPU evaluation"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-1084, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/ADR-029, type: depends_on }
---
# FR-1085: Emit admitted checked plans for GPU evaluation

## Description

When a GPU target admits a checked function, the emitter SHALL consume the shared typed execution plan.

## Behavior

Use the same `fsl-plan` output that the JIT consumes and that ADR-029 specifies
for AOT. The target validates the representations, reachable control flow,
slot accesses, operation kinds and the function signature before emission.
The target admits a finite unary Boolean function or predicate
whose acyclic plan uses only supported word instructions and transfers.
For bounded integer predicates, the unary parameter interval fits a signed
32-bit word and the result is Boolean. Integer constants, slots and transfers
retain signed 64-bit values. Integer ordering accepts two defined register
operands and writes a Boolean. Each transfer preserves its slot kinds and
places an integer only in an interval containing its source interval. Branches
and returns read defined Boolean slots.
For the signed target, the shared lowerer may place an exact integer literal
that fits signed 64 bits in a singleton register when it supplies a checked
integer ordering operand, directly or through a conditional arm. Other exact
values retain their ordinary representations and the target refuses handles.
A rejected root names its unsupported plan construct before any device
module is loaded. Plan transfers preserve the order and parallel assignment
of block arguments.

Emit the FR-1084 word ABI from Rust. A supported call maps each admitted
Boolean or signed integer input to one corresponding Boolean result word.
Decode a signed input word by sign extension and check it against the admitted
interval. Require the complete result in input order and reject non-Boolean
output words before publishing any result. Retain native reference evaluation for unsupported
plans. Do not settle a model exploration or a runtime stop from the standalone
plan emitter. Limits, model expansion and proof/witness settlement need
their own qualification.

## Dependencies

[ADR-029](../decisions/ADR-029-lifecycle-cli-provider-plugin-cache-codegen-boundaries.md)
owns the shared checked lowering boundary.
[FR-1084](./FR-1084-admit-and-dispatch-bounded-gpu-work.md) owns device admission
and dispatch.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-1085-AC-1 | A checked FSL model's named transition function and predicate use the shared plan and give the native reference result for every admitted input on a qualified device. A branch exercises both paths and preserves its input/result ordinal. | Test |
| FR-1085-AC-2 | An unsupported representation, unsupported operation or malformed block transfer is diagnosed before device preparation, and the existing native path remains available. | Test |
| FR-1085-AC-3 | Checked signed integer predicates dispatched through the word ABI agree with native evaluation across negative inputs, both signed 32-bit endpoints and device block boundaries. A branch transfer preserves a checked integer operand beyond the signed 32-bit range. Malformed types, operands, transfers and result buffers refuse before they can publish a result. | Test |

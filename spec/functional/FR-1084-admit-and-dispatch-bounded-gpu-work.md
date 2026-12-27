---
id: FR-1084
org: agent-ix
title: "Admit and dispatch bounded GPU work"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/ADR-047, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-255, type: depends_on }
---
# FR-1084: Admit and dispatch bounded GPU work

## Description

When a qualified FSL operation requests device execution, the GPU dispatcher SHALL enforce the admitted device, buffer and cancellation contract.

## Behavior

Load the CUDA Driver API optionally at runtime. Report absent driver, absent
device and unsupported capability distinctly from failure of an admitted
device operation. The initial target admits Linux x86_64 and NVIDIA Ampere
compute capability 8.6. Higher capabilities require separate qualification.
An automatic backend selector may choose the existing exact CPU path when
the device target is unavailable or ineligible. A typed cancellation or
device fault cannot publish a completed device result.

Only an admitted lowering or a trusted built-in test supplies executable
kernels. The initial kernel ABI has bounded input and output word buffers,
a logical item count and a bounded scalar parameter. Work items beyond
the logical count are inactive. The host validates word counts, checked byte
sizes and launch dimensions before reserving memory. A caller-derived
device byte ceiling bounds simultaneous buffers and remains independent of
the reference route's cumulative logical charges. A retained buffer from
a previous request cannot bypass the current ceiling.

## Backend interface

- `GpuDevice::probe` checks availability and exposes the supported device
  capability before the caller emits a kernel.
- `GpuDevice::prepare_u32_kernel` loads a trusted generated PTX module and
  resolves its entry. The trusted-kernel boundary is explicit. The generator
  guarantees memory accesses stay within the bound input and output words.
- `PreparedU32Kernel::dispatch` accepts the input words,
  `U32Launch { items, output_words, parameter }`, the current device byte
  ceiling and the request cancellation handle. The launch ABI, in order,
  is input pointer, output pointer, logical item count and scalar parameter,
  with 256 threads per block. The initial ABI admits exactly one input word
  and one output word per item. Kernels write each requested output word
  and guard indices at or above the logical count.

## Settlement

The dispatcher checks cancellation before allocating or submitting work
and before making completed output available. A submitted chunk remains
bounded and synchronized before buffer reuse. If device work fails, discard
its output and release or retire the unusable resource. An admitted
execution consumes only the inputs and produces the result shape defined
by its kernel plan.

## Dependencies

[ADR-047](../decisions/ADR-047-accelerate-packed-finite-workloads-on-the-gpu.md)
owns the host and device boundary.
[FR-255](./FR-255-name-the-setting-that-raises-a-reached-limit.md) owns logical
request limit names and accounting.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-1084-AC-1 | A generated word transform on a qualified device returns exactly the CPU fixture's output for 259 items, including the padded final launch group. A host with no CUDA driver can run the CPU transform through the same selection behavior. | Test |
| FR-1084-AC-2 | An invalid item count or byte overflow is rejected before launch, and a combined input/output reservation one byte over the caller ceiling returns the typed device memory limit without launching. A later smaller ceiling cannot reuse an over-ceiling reservation. | Test |
| FR-1084-AC-3 | Pre-cancelled dispatch returns cancellation without launching. A driver failure does not expose partial words. Unsupported hardware and a missing driver remain distinct from an operational failure after admission. | Test |

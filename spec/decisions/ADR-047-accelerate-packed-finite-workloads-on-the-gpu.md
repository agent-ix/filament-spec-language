---
id: ADR-047
org: agent-ix
title: "Accelerate packed finite workloads on the GPU"
type: ADR
relationships:
  - { target: ix://agent-ix/filament-spec-language/ADR-029, type: relates_to }
  - { target: ix://agent-ix/filament-spec-language/ADR-021, type: relates_to }
  - { target: ix://agent-ix/filament-spec-language/FR-1095, type: realizes_requirement }
  - { target: ix://agent-ix/filament-spec-language/FR-1072, type: realizes_requirement }
---
# ADR-047: Accelerate packed finite workloads on the GPU

## Status

Proposed for review. Proceed with a bounded walk-sampling prototype. Defer
compiled graph exploration and EN-1 safety qualification.

## Context

Long independent walks amortize dispatch and transfers when each trace returns
a compact result. Breadth-first expansion has different traffic: the next
frontier depends on duplicate detection and canonical commitment of the
current level. Returning every successor consumes bandwidth before any visited
merge or safety checks. The workload screen varied with level width and the
CPU baseline, so it does not establish a case for end-to-end exploration.

## Decision

Keep EN-1 as the search and settlement owner. Treat device code as an execution
target of the packed finite-kernel boundary. Place checked-package lowering at
ADR-029's generation seam and keep CUDA orchestration at the host boundary.
The per-entry AOT subprocess and the JIT are separate evaluation paths.

The proposed graph target depends on the packed CPU explorer design for
admissibility, identity, ordered expansion and stops, typed results, witness
reconstruction and the comparison baseline. Reconcile those interfaces
against its reviewed specification before graph qualification. A sampling
prototype needs only a finite transition step and sampler work partition.
It owns neither a visited set nor a frontier.

Start the experiment on Linux x86_64 and NVIDIA Ampere compute capability 8.6.
Evaluate generated PTX loaded via the CUDA Driver API first. Keep driver loading
optional and outside evaluator and analyzer dependencies. Re-evaluate a
Rust-to-device toolchain once it demonstrates the same qualification fixtures
and an acceptable build and support burden. Limit deployment claims to tested
driver and hardware configurations.

`fsl-gpu` owns device detection, driver loading, bounded allocation and
dispatch at layer X. Its foundation depends on `filament-exact` for request
cancellation. The checked lowering and the device interface remain separate,
so core evaluators and reference execution have no CUDA dependency.

## Consequences

A future graph experiment keeps packed states, its exact visited set, frontier
and discovery parents resident. Start with a bitmap only for a proved injective,
bounded dense rank. Otherwise use a full-word comparison after hash lookup.
Enforce the logical retained-entry budget and a separate allocator ceiling.
The prototype is ineligible for requests with disk spill. The ordinary EN-1
route continues to apply its existing spill rules.

Separate speculative execution from logical commitment. Use stable parent and
successor ordinals and commit a prefix in that order; later duplicate winners,
findings and resource reservations cannot supersede the prefix. Retained first
parents serve reconstruction. The native runtime provides independent replay.

Keep phase zero in a standalone prototype. A future accelerator for ordinary
simulation belongs within the existing in-process simulator and requires
full result parity and throughput under its output contract. Witness-search
items have a separate eligibility and parity decision.

Load only kernels generated from admitted checked operators. Validate lengths,
ordinals, output bounds and completeness before a device result crosses into
the host settlement path.

## Alternatives Considered

- **A distinct analysis engine.** Would duplicate item eligibility, verdict
  settlement, stop accounting and evidence rules.
- **Return every candidate edge.** Simple boundary and easy cross-check, with
  transfer proportional to every attempted edge.
- **Re-run CPU exploration after failure.** Saves parent storage. The current
  retained-graph contract requires reconstruction from first-parent information
  without re-expanding explored states.

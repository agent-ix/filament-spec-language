---
id: FR-1095
org: agent-ix
title: "Qualify packed finite GPU exploration"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-101, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-126, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-255, type: depends_on }
---
# FR-1095: Qualify packed finite GPU exploration

## Description

Where a qualified GPU exploration target is selected, the target SHALL commit an
FR-101-equivalent canonical exploration prefix over an admitted finite layout.

## Behavior

The CPU-owned layout defines exact field widths and enumeration order. Use
checked ordinal ranks for finite scalar domains, typed bounded slots for object
populations and references, and bounded lengths plus canonical element ranks
for collections. Presence and identity are explicit. Inactive fields have
one representation. A scalar or collection extent needed for finiteness
requires an explicit bound when it cannot be established. Unbounded integers,
rationals and text are outside the device subset. A finite checked value
without a lossless device representation is unsupported. Runtime search
limits do not supply type bounds.

Each device segment produces a bounded, ordered commit. Device activity beyond
the last committed state cannot affect the reported result. The exact key is
the full layout encoding and includes any claim product component. A dense
index is exact only over its proved rankable domain. Frontier output and replay
use typed canonical state keys. The first experimental GPU target is
ineligible for fingerprinting or spill. This is an admission result with no
model verdict. The ordinary EN-1 routes apply their existing rules for both.

Commit the same deterministic cumulative logical charges per retained entry
and use the same stop imposed by the retained-byte budget. Use a separate
physical allocation ceiling to admit and bound host and device buffers. A
model that exceeds the declared target capability at admission receives
an ineligibility result. When a deadline or cancellation interrupts a run,
settle its common stop record at the last committed prefix. When the device
fails or returns malformed data after admission, report the typed operational
failure, withhold verdict and evidence, and discard a poisoned context
before another request.

## Dependencies

- [FR-101](./FR-101-explore-finite-models-with-canonical-order-and-the-fspec-sampler.md)
- [FR-126](./FR-126-check-a-temporal-clause-over-every-behaviour-of-a-model.md)
- [FR-255](./FR-255-name-the-setting-that-raises-a-reached-limit.md)
- [ADR-047](../decisions/ADR-047-accelerate-packed-finite-workloads-on-the-gpu.md)
- Proposed compiled CPU explorer layout, ordered transition and stop contracts,
  and first-parent reconstruction. This requirement is dormant pending that
  contract and the resident-exploration decision gate.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-1095-AC-1 | A finite bounded fixture with optional scalar fields, collections, two typed references and boundary integer values round-trips to identical canonical keys. Every pair of fixture states with different keys has different packed words. An absent required domain bound names that domain, and a bounded layout with an unsupported value refuses before device execution. | Test |
| FR-1095-AC-2 | A diamond graph with converging equal keys and distinct equal-hash keys chooses the same first parent, frontier, findings and statistics as the interpreter when later workers finish first. An injected collision preserves both unequal states. | Test |
| FR-1095-AC-3 | On the same wide-level fixture, a state, transition, candidate or retained-byte limit produces the interpreter's stop and ordered committed prefix. Cancellation settles a valid canonical prefix with the existing cancelled cause. Device work beyond the stop contributes no findings or logical counts. | Test |
| FR-1095-AC-4 | Missing driver, incompatible device, explicit spill or fingerprint mode each produce an identifiable GPU admission result before kernel launch, with no model verdict. The ordinary EN-1 route still runs with no driver and applies its existing spill and fingerprint rules. | Test |
| FR-1095-AC-5 | Equal logical exploration prefixes charge the same retained-entry costs with differing host/device allocations. A physical reservation beyond the target ceiling fails admission. A failed launch or readback, truncated result or out-of-range ordinal yields an operational failure and no verdict or evidence. A deadline or cancellation during an uncommitted segment yields the existing typed stop from a committed prefix. | Test |

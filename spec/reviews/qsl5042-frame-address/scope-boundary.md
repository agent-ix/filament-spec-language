---
id: SR-16375
title: "Scope and boundary review of the QSL-5042 frame address contract"
type: SpecReview
analysis: scope-boundary
scope: "FR-1059 frame-address adapter and linked backend interfaces"
review_set: subset
---

## Summary

The adapter stays inside the existing FSL executor boundary. It supplies a
process-local address for immediate backend dispatch while the serialized plan
and child protocol remain portable.

### Review selection

- Scope: small (measured: one existing requirement; one method within the existing executor)
- Methods: base, ears-conformance, integrity, scope-boundary, dependency, evidence
- Reason: the public executor interface is consumed by separate backend crates.
- Skipped: evidence (no test-case rows changed); failure-domain (no new fault domain); risk-complexity (no new operating mode)

## Findings

| ID | Severity | Summary | Refs |
| --- | --- | --- | --- |
| FND-001 | low | No findings | FR-1059-AC-11 |

## System Context

```mermaid
flowchart LR
  jit[fsl-jit private shim]
  aot[generated AOT backend]
  executor[fsl-plan Executor]
  projection[portable plan archive]
  child[PL-3 child exchange]
  jit -->|checked frame index| executor
  aot -->|checked frame index| executor
  executor -->|ephemeral process-local word| jit
  executor -->|ephemeral process-local word| aot
  projection -. excludes address .-> executor
  child -. excludes address .-> executor
```

## In-Scope Responsibilities

- `fsl-plan::Executor` checks the frame index and provides the immediate runtime address.
- Backend adapters use the address only while the frame storage remains live.
- The archive codec and PL-3 transport exclude process-local addresses.

## External Dependencies

| Dependency | Type | Assumed or Guaranteed | Contract |
| --- | --- | --- | --- |
| fsl-jit shim | FSL backend crate | Guaranteed | Calls the shared executor adapter and forwards its returned runtime word to the private generated-code call. |
| Generated AOT backend | Rust child process | Guaranteed | Uses the shared executor operation; no address enters the archive or PL-3 message. |

## Responsibility Allocation

| Requirement | Owning Component | Class |
| --- | --- | --- |
| FR-1059-AC-11 | fsl-plan Executor | infrastructure |

---
id: NFR-160
org: agent-ix
title: "Measure artifact owner lifetimes through emission, strict read and replay"
type: NFR
quality_attribute: performance_efficiency
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-390
    type: constrains
  - target: ix://agent-ix/filament-spec-language/FR-940
    type: constrains
  - target: ix://agent-ix/filament-spec-language/NFR-141
    type: depends_on
---
# NFR-160: Measure artifact owner lifetimes through emission, strict read and replay

## Statement

The artifact lifetime qualification SHALL attribute co-resident allocations to
their backing owners while preserving canonical output, admission and
independent replay on the candidate workloads in TC-3321.

## Scope

Applies to the package and replay boundaries in ADR-043. Timed models,
deep sums and nested lets exercise different retention costs. The benchmark
worker transport is a separate measurement from the production formats.

## Measurement and Evaluation

| Metric | Target | Threshold | Method |
| --- | --- | --- | --- |
| Canonical output, stops and replay | Exact agreement on accepted and refused inputs | Zero differences from the fixture's expected canonical bytes, first witness or proof strength. Operations that execute retain their deterministic refusals, stops and contractual charges. A warm clause-root lookup observes cancellation without replaying the eliminated reconstruction's checks or charges. Actual allocator failures retain their typed stops and cleanup at the allocation exercised. | Verify TC-3321 on the candidate before interpreting timings. Compare canonical bytes directly and independently reconstruct replay evidence. Inject allocator failures separately from deterministic bound denials. |
| Overlapping owner memory | Attribute co-resident allocations to their backing owners | Identify the handoff and the lifetime of each participating owner. Record the live heap split at the co-resident peak, including any transport and worker buffers. Retain evidence that released scratch is absent from subsequent owners and that shared memory is counted once. | Record stage entry, handoff and release. Measure the maximum simultaneous outstanding bytes under the participating owners in each phase and report the bytes live under each owner at that instant. Report cumulative requests and declared charges separately. |
| Wall time and resident memory | Expose costs across phases | Report median wall time, peak heap and process peak RSS at both endpoints for each measured phase and the end-to-end run. | Isolate the production stages with the same fixture and limits. Include allocation outside the Rust allocator in process RSS. |
| Timed clause-root reuse | Reuse metadata under the original read owner and exact occurrence | One retained metadata entry per successfully resolved owner/occurrence used by the fixture. A hit performs no full clause-root graph reconstruction or charge replay. Every step still authenticates its own inputs, with the same answer and first witness. | Count graph builds and metadata hits in a separate instrumented run. Compare complete monitor events, settlements and replay outcomes against the reference. |
| Private worker transport | Attribute expanded request bytes to the harness | Measure transport and shipped bytes separately. Test framing only if the candidate measurements attribute material complete-worker time or peak heap to repeated JSON expansion or its decoding. Record the decision at each measured size. | Record encoded request bytes and original package bytes independently. Measure envelope I/O and wire-request reconstruction separately from request admission and replay execution. The framing gate requires a complete-worker observation over the same request. If the gate is met, compare JSON and private framing with the same original request and exact bytes. Check parity, missing/foreign attachment and admission limits. |

## Verification

Run the TC-3321 endpoint workloads on the candidate revision:
10 models with 2,500 sum additions and 2,500 nested lets, and 500 models with
10,000 sum additions and 5,000 nested lets. Use the validated fixture,
limits and build profile. Retain three timing observations per phase and
endpoint, including failures, and report median wall time with host load.
Record live-owner bytes, peak bytes and process RSS once per phase and
endpoint. Each phase must reproduce its
canonical expected output. Preserve owner, refusal and replay parity controls.
The result of one phase cannot establish the result of a later phase.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| NFR-160-AC-1 | The overlap benchmark measures package emission, strict read, and independent replay on the candidate revision for the TC-3321 endpoint workloads: 10 models with 2,500 sum additions and 2,500 nested lets, and 500 models with 10,000 sum additions and 5,000 nested lets. Replay measures the timestamped public ClauseRun phase separately from the positional observed-replay end-to-end control. | The retained candidate report contains all six phase and endpoint cells with three timings and one memory observation each. For every cell it identifies the phase, workload tuple, fixture identity, limits, build profile, host, wall time, live-owner bytes, peak bytes and process RSS. Each phase reproduces its canonical expected output. The replay observation identifies timestamped ClauseRun and positional observed-replay time and memory separately; it does not attribute timestamps to the observed replay envelope. Owner/refusal/replay parity controls pass at both endpoints. |
| NFR-160-AC-2 | Each shared input range resolves within the graph, source or request that admitted it. | Test |
| NFR-160-AC-3 | Repeated lookup of the same occurrence within an admitted read returns shared validated clause-root metadata. | Test |
| NFR-160-AC-4 | Candidate qualification records an independent observation for each stage listed in TC-3321. | Test, Analysis |
| NFR-160-AC-5 | The canonical writer encodes ordered rows directly from their settled owner. | Test |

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

The artifact lifetime qualification SHALL demonstrate reduced owner overlap
while preserving canonical output, admission and independent replay on the
matched workloads in TC-3321.

## Scope

Applies to the package and replay boundaries in ADR-043. Timed models,
deep sums and nested lets exercise different retention costs. The benchmark
worker transport is a separate measurement from the production formats.

## Measurement and Evaluation

| Metric | Target | Threshold | Method |
| --- | --- | --- | --- |
| Canonical output, stops and replay | Exact agreement on accepted and refused inputs | Zero differences in canonical bytes, first witness, deterministic typed refusal or stop, contractual charge, or proof strength. All intended success cases complete. Actual allocator failures retain their typed stops and cleanup at the allocation exercised. | Run TC-3321 against both revisions before interpreting timings. Compare canonical bytes directly and independently reconstruct replay evidence. Inject allocator failures separately from deterministic bound denials. |
| Overlapping owner memory | Earlier release and lower live peak where emitter, read and replay owners overlap | Identify the targeted handoff in each workload family before the comparison. At that handoff, the co-resident peak improves beyond session noise at the family's largest size. At every measured handoff and size, including later phases, co-resident owner-byte peaks stay within the reference plus session noise. Include transport and worker buffers in the totals at their live handoffs. | Record stage entry, handoff and release. Measure the maximum simultaneous outstanding bytes under the participating owners in each phase, and report the bytes live under each owner at that instant. Count shared allocations once under their backing owner. Report cumulative requests and declared charges separately. |
| Wall time and resident memory | Expose costs shifted between phases | At every size, peak heap, process peak RSS and elapsed wall time stay within the reference plus session noise for each phase and the end-to-end run. A claimed saving that crosses this bound needs an explicit, reviewed trade-off before qualification. An end-to-end gain requires an end-to-end measurement. | Isolate the production stages in fresh matched workers. Report both phase observations and end-to-end RSS, including allocation outside the Rust allocator. |
| Timed clause-root reuse | Reuse metadata under the original read owner and exact occurrence | One retained metadata entry per successfully resolved owner/occurrence used by the fixture. A hit performs no repeated full clause-root graph reconstruction, and every step still authenticates its own inputs. A warm lookup and cold reference under matched caller bounds agree on the admission decision and first deterministic stop. | Count graph builds and metadata hits in a separate instrumented run. Compare complete monitor events, settlements and replay outcomes against the reference. |
| Private worker transport | Attribute expanded request bytes to the harness | After the owner-lifetime changes, test framing only where the paired worker measurements attribute a time or peak cost beyond the corresponding complete-worker session noise to repeated JSON expansion or its decoding. Record the decision at each measured size. | In fresh matched workers, measure the encoded request bytes against the original request bytes. Isolate JSON envelope construction and decoding from shared admission and replay, and measure their wall time and live heap at the complete-worker peak. If the gate is met, compare JSON and private framing with the same original request and exact bytes. Rerun parity, missing/foreign attachment and admission limits. |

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

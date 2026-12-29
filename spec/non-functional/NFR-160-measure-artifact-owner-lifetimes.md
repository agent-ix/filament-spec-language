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
| Canonical output, stops and replay | Exact agreement on accepted and refused inputs | Zero differences in canonical bytes, first witness, typed refusal or stop, contractual charge, or proof strength. All intended success cases complete. | Run TC-3321 against both revisions before interpreting timings. Compare canonical bytes directly and independently reconstruct replay evidence. |
| Overlapping owner memory | Earlier release and lower live peak where emitter, read and replay owners overlap | In each workload family, at least one targeted stage's co-resident owner-byte peak improves beyond the measured session noise. Report the same metric at every size. A claimed saving cannot come from an unmeasured copy, transferred scratch, or skipped checks. | Record stage entry, handoff and release. Measure the maximum simultaneous outstanding bytes under the participating owners in each phase, and report the bytes live under each owner at that instant. Count shared allocations once under their backing owner. Report cumulative requests and declared charges separately. |
| Wall time and resident memory | Expose costs shifted between phases | Report paired wall time, peak heap and process peak RSS at every size, including regressions beyond session noise. An end-to-end gain requires an end-to-end measurement. | Isolate the production stages in fresh matched workers. Report both phase observations and end-to-end RSS, including allocation outside the Rust allocator. |
| Timed clause-root reuse | Reuse metadata under the original read owner and exact occurrence | One retained metadata entry per successfully resolved owner/occurrence used by the fixture. A hit performs no repeated full clause-root graph reconstruction, and every step still authenticates its own inputs. | Count graph builds and metadata hits in a separate instrumented run. Compare complete monitor events, settlements and replay outcomes against the reference. |
| Private worker transport | Attribute any expanded request bytes to the harness | Measure request size, decode time and peak over repeated workers separately from canonical artifact bytes and replay. Test framing only if removing repeated JSON expansion can improve worker wall or peak beyond session noise after the owner-lifetime changes. | If the gate is met, compare existing JSON and private framing with the same original request and exact bytes. Rerun parity, missing/foreign attachment and admission limits. No public wire change is implied by qualification. |

## Verification

Run the TC-3321 matrix with the NFR-141 same-host live A/B method. Use the
same fixtures, limits, build profile, allocator instrumentation and load
sampling on both sides. Retain five paired observations per size and phase,
including failures, and report medians and the session noise. Use the
matching uninstrumented runs for elapsed time. Keep the suite's prior breadth,
deep Debug, comparison and descriptor controls. The result of one phase
cannot establish the result of a later phase.

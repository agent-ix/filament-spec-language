---
id: NFR-152
org: agent-ix
title: "Qualify offline replay throughput"
type: NFR
quality_attribute: performance_efficiency
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-1076, type: constrains }
---
# NFR-152: Qualify offline replay throughput

## Statement

Qualification of an accelerated replay route SHALL establish a throughput
gain on a representative recorded trace corpus.

## Measurement and Evaluation

| Metric | Target | Threshold | Method |
|--------|--------|-----------|--------|
| Warm wall time for an equal corpus and complete result | At most half the matched CPU baseline median | At most two-thirds of that median | Hold trace revisions, profile, resource limits and output constant. Compare a CPU candidate to the best existing CPU evaluator and a GPU candidate to the best qualified same-host CPU evaluator. Include per-campaign reading, validating, packing, transfer, replay, evidence and serialization. Retain at least 11 paired observations. |
| Reference disagreements | Zero | Zero | Compare per-trace verdict, typed failures, source locations and evidence on the shared temporal and in-scope protocol conformance cases plus mixed-length generated traces. |
| Corpus crossover and setup | Report cold and warm crossover | At least one representative workload amortizes its extra setup | Record trace count, event count, length distribution, profile, byte traffic and separate setup. Compare one-off and resident reuse. |

## Verification

Select both a short corpus and a large corpus representative of a recorded
campaign. Establish the deployment result using the actual admitted corpus
and evidence. A packed timing fixture can screen sizes and transfer cost.

Before adopting an offline CPU batch route, compare complete native and
candidate results for a four-row corpus, a 259-row corpus, and long homogeneous
32-position corpora, plus tied-order and fallback cases. Use at least 11
paired warm observations per corpus and worker width. The candidate must
retain zero per-row discrepancies and a warm median no greater than two-thirds
of the matched serial baseline median for every batch-selected corpus/width;
otherwise the selector retains the native route for that corpus/width and
records the measured boundary. Report reading, validation, sorting,
progression, evidence, and serialization inside each complete-result timing.
Measure the serial and batch paths over the same start and completion boundary,
exclude parity assertions and other comparison work from both, and retain all
paired raw observations alongside the medians.

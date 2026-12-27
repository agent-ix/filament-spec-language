---
id: NFR-151
org: agent-ix
title: "Qualify semantic mutation throughput"
type: NFR
quality_attribute: performance_efficiency
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-1075, type: constrains }
---
# NFR-151: Qualify semantic mutation throughput

## Statement

Qualification of an accelerated sensitivity evaluator SHALL measure
throughput at the same replayed distinctions and reporting scope.

## Measurement and Evaluation

| Metric | Target | Threshold | Method |
|--------|--------|-----------|--------|
| Warm matched campaign time | At most half the matched same-host CPU baseline median | At most two-thirds of that median on a sustained representative campaign | Compare a CPU candidate to the best existing CPU route and a GPU candidate to the best qualified CPU route. Include per-campaign lowering, storage, transfer, outcome collection, fixed-suite scoring, native witness replay and result emission. Report reusable initialization separately as cold setup. Retain at least 11 paired observations. |
| Disposition and evidence agreement | Zero differences | Zero differences | Compare both distinction directions, replay, denominator counts, allocation/budget stops and unresolved cases against independently calculated reference outcomes. |

## Verification

Include work with an early witness, a late witness, exact equivalence and
unresolved or undefined evaluation. Report cells actually evaluated as well
as possible matrix size and output bytes. Include a bounded temporal or
protocol campaign after qualifying its own witness and admission contract.

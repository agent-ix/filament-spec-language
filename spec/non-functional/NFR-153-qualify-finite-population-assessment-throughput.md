---
id: NFR-153
org: agent-ix
title: "Qualify finite population assessment throughput"
type: NFR
quality_attribute: performance_efficiency
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-1077, type: constrains }
---
# NFR-153: Qualify finite population assessment throughput

## Statement

Qualification of an accelerated population assessment route SHALL establish
a throughput gain with equivalent completeness, evidence and exact arithmetic.

## Measurement and Evaluation

| Metric | Target | Threshold | Method |
|--------|--------|-----------|--------|
| Warm wall time on a representative finite population | At most half the matched same-host CPU baseline median | At most two-thirds of that median | Compare a CPU candidate to the best existing CPU route and a GPU candidate to the best qualified CPU route under identical inputs, bounds and outputs. Sample at least 11 paired observations and include per-view admission, joins or declared reference access, type conversion, transfer, reductions and evidence. Report reusable initialization as cold setup. |
| Disagreement in outputs or typed stops | Zero | Zero | Compare exact results and evidence over sparse, partial, empty and complete views and arithmetic boundary cases. |
| Crossover across sizes and reuse | Record separately for one pass and repeated admitted views | At least one representative deployment workload amortizes extra setup | Record observed row count, object and relationship widths, device residency and update size, and report cold and warm times. |

## Verification

Compare a small complete snapshot, a sparse or partially known view and a
million-row-scale complete case. Include one simple aggregate and one
related-workflow stress control. Only claim coverage and acceleration for
operator and view classes that qualify.

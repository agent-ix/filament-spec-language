---
id: NFR-154
org: agent-ix
title: "Qualify bounded analysis acceleration"
type: NFR
quality_attribute: performance_efficiency
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-1078, type: constrains }
  - { target: ix://agent-ix/filament-spec-language/FR-1079, type: constrains }
  - { target: ix://agent-ix/filament-spec-language/FR-1080, type: constrains }
  - { target: ix://agent-ix/filament-spec-language/FR-1081, type: constrains }
  - { target: ix://agent-ix/filament-spec-language/FR-1082, type: constrains }
  - { target: ix://agent-ix/filament-spec-language/FR-1096, type: constrains }
---
# NFR-154: Qualify bounded analysis acceleration

## Statement

Each qualified GPU route SHALL demonstrate an end-to-end improvement
against its matched CPU baseline under equivalent semantics and evidence.

## Measurement and Evaluation

| Metric | Target | Threshold | Method |
|--------|--------|-----------|--------|
| Warm total wall time per eligible route | At most half the CPU median | At most two-thirds of the measured CPU median on a representative admitted model | Compare equal inputs, bounds, computation and emitted evidence with at least 11 paired observations. Use the fastest qualified same-host CPU path including the compiled CPU path if available. Include per-campaign preparation, transfer, search and checking. |
| Outcomes and replay | Zero discrepancies | Zero discrepancies against the interpreter on the claimed subset | Compare canonical results, typed stops, certificates and native replay. Inject a bad row count, ordinal or slot at the device boundary. The host must reject it with a typed result before the checker or replay consumes it. |
| Resource and phase attribution | Report target memory and time on each route | Measured setup amortizes and target residency stays within its physical ceiling | Report product construction, replay and certificate/solver time separately from transfer and scheduling. Preserve logical budgets independent of memory allocation. |

## Verification

Exercise mapped refinement with history and hidden candidate sets, two- and
three-copy relational cases, a bounded role/queue arena, uneven-cost search,
finite early/late/no-candidate synthesis, and EN-5 graph build plus CPU solve.
Only use a result to qualify the route actually tested. Record workload sizes
and the serial or parallel CPU baseline by name. A synthetic kernel timing
alone does not qualify the full route.

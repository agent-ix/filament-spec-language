---
id: NFR-159
org: agent-ix
title: "Qualify resident GPU safety throughput"
type: NFR
quality_attribute: performance_efficiency
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-1095, type: constrains }
  - { target: ix://agent-ix/filament-spec-language/FR-1071, type: constrains }
---
# NFR-159: Qualify resident GPU safety throughput

## Statement

Qualification of GPU safety exploration SHALL establish an end-to-end
throughput gain against a tuned compiled CPU explorer under equal safety,
resource and evidence requirements.

## Measurement and Evaluation

| Metric | Target | Threshold | Method |
|--------|--------|-----------|--------|
| Warm total wall time on a representative bounded FSL safety workload with at least 1,000,000 reachable states and a level at least 100,000 states wide | GPU at most half the CPU median | GPU median no greater than two-thirds of the CPU median on at least one supported host | At least 11 paired retained observations. Include transfer, canonical commitment, property decisions and required evidence. Report interquartile ranges. |
| Parity discrepancies in claimed subset | Zero | Zero | Run the interpreter differential corpus and generated finite cases. Compare typed outcomes, stops, evidence and replay. |
| Logical retained-entry charge and physical allocation | Equal logical stop and bounded residency | Same logical stop as the reference and physical peak at or below the declared target ceiling | Record logical charge and peak allocated host and device bytes separately. Exercise logical exhaustion and allocation admission independently. |

## Verification

Include a wide bounded counter-ring stress fixture, a bounded protocol with
contended resources and a small refusal and replay corpus. Select a real
workload before recommending rollout. Record inventory of explored states
and peak frontier size, cold and warm wall time, selected host and toolchain,
and exhaustion or refusal. Use the compiled CPU contract and baseline as the
comparison owner. Preserve proof checks and interpreter parity under ADR-029.

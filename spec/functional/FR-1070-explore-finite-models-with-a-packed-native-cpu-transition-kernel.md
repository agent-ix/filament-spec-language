---
id: FR-1070
org: agent-ix
title: "Explore admitted finite models with a packed native CPU transition kernel"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-101
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-294
    type: uses
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
---
# FR-1070: Explore admitted finite models with a packed native CPU transition kernel

## Description

This requirement specifies an optional EN-1 implementation for finite checked
state models. It adds no semantic rule to [FR-101](./FR-101-explore-finite-models-with-canonical-order-and-the-fspec-sampler.md),
[FR-120](./FR-120-simulate-a-checked-package-s-state-family.md), or
[ADR-018](../decisions/ADR-018-temporal-properties-over-every-behaviour.md).
The implementation compiles an explicitly admitted finite model shape into a
packed CPU transition kernel. The EN-1 router selects the existing reference
engine for requests outside the native profile; the native provider also
returns a typed refusal if it is invoked for an unsupported model.

## Inputs

- A checked model subject and EN-1 request.
- The declared finite-layout support profile and caller limits.
- FR-294 `PrepareLimits` and the request cancellation handle for native-kernel
  preparation.
- The existing exact reference implementation for parity and replay checks.
- A published admission profile enumerating supported constructs, value
  domains, and typed refusal cases.

## Outputs

- The same EN-1 outcome and canonical state/transition accounting as FR-101
  for a request admitted by the native profile.
- The existing exact reference-engine result for a request outside that
  profile.
- A typed, source-located refusal if native preparation is invoked for a
  construct outside the qualified finite-layout profile.

## Behavior

- When a checked model falls within the qualified finite-layout profile, the
  native transition kernel SHALL encode every admitted state injectively and
  emit successors in FR-101 canonical order.
- When the EN-1 router selects the native kernel, it SHALL apply a
  published admission profile that enumerates supported constructs, finite
  value domains and excluded constructs with their typed refusal causes.
- When the EN-1 router receives a safety or reachability request, it SHALL
  select the native kernel only if the complete model and requested capability
  fall within the published profile; otherwise it SHALL route the request to
  the current exact reference engine.
- When a request requires liveness, fairness, symmetry or product exploration,
  the EN-1 router SHALL route it to the current exact reference engine.
- While native-kernel preparation is active, the EN-1 router SHALL apply FR-294's
  `prepare.compile_work_units` and `prepare.code_bytes` limits and cancellation
  handle.
- When native-kernel preparation reaches either FR-294 preparation limit or
  observes cancellation, the EN-1 router SHALL return the corresponding typed
  limit or cancellation outcome and start no search.
- When a state value cannot be represented without loss, the native
  transition kernel SHALL stop with the existing typed resource outcome or
  refuse the model before search; it SHALL NOT truncate values or merge keys.
- When the model contains a construct outside the qualified profile, the
  native provider SHALL return a stable typed refusal naming that construct
  and its source locus before search begins if it is invoked.
- When the native engine completes an EN-1 request, it SHALL preserve FR-101's
  limits, horizon, cancellation, outcome and accounting semantics and
  ADR-018's verdict-strength rules.
- When the native engine returns a counterexample, the existing native replay
  path SHALL reproduce the same verdict and the complete ordered trace.
- If the native engine cannot preserve an exact FR-101 result, then the engine SHALL return a typed refusal or failure.
- The native explorer SHALL verify exact state equality before using a
  fingerprint match to suppress a state.
- When a request requires liveness, fairness, symmetry or product exploration,
  the EN-1 router SHALL dispatch it to its current exact implementation until
  that capability has separate parity evidence and explicit admission.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-1070-AC-1 | For every supported finite-layout fixture, packed state encoding is injective over the declared domain and native results match EN-1's counts, verdict, canonical order, and limit outcome. | Test |
| FR-1070-AC-2 | For each construct outside the native profile, the router selects the exact reference engine; direct native preparation returns a stable typed refusal with source locus and starts no search. | Test |
| FR-1070-AC-3 | Every native counterexample fixture replays through the existing runtime to the same verdict and ordered trace. | Test |
| FR-1070-AC-4 | Requests that require liveness, fairness, symmetry, or product exploration reach their current exact EN-1 implementations until that capability has separate parity evidence and explicit admission. | Inspection |
| FR-1070-AC-5 | The published admission profile lists each supported construct and finite value domain, and each excluded construct's typed refusal cause and source-locus rule. | Inspection |
| FR-1070-AC-6 | A preparation over either configured FR-294 bound returns its named typed limit outcome, and cancellation during preparation returns the typed cancellation outcome before search begins. | Test |

## Dependencies

- **Upstream**: [FR-101](./FR-101-explore-finite-models-with-canonical-order-and-the-fspec-sampler.md), [FR-120](./FR-120-simulate-a-checked-package-s-state-family.md), [FR-294](./FR-294-run-every-execution-backend-behind-one-seam.md), [ADR-018](../decisions/ADR-018-temporal-properties-over-every-behaviour.md).
- **Downstream**: [NFR-147](../non-functional/NFR-147-measure-the-packed-native-model-explorer.md).

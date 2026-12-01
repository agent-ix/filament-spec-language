---
id: FR-1053
title: "Bound digital product memory during construction"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-023
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-203
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-204
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-196
    type: references
  - target: ix://agent-ix/filament-spec-language/ADR-028
    type: depends_on
---
# FR-1053: Bound digital product memory during construction

## Description

EN-5's digital timed product SHALL remain bounded in memory while it is being
built. A caller's `max_states` and `max_transitions` count bounds alone do not
protect the process when a reachable product is large. EN-5 SHALL meter the
bytes of product data that it retains or plans to retain and stop admitting
product states before that meter exceeds its ceiling.

## Inputs

- FR-203's `ExactProbLimits`, including `exact_prob.max_states` and
  `exact_prob.max_transitions`.
- FR-204's digital MDP state keys, states, transitions, actions, labels and
  any product data staged while admitting them.

## Outputs

- A completed digital product within its count and byte limits; or
- `Incomplete(LimitReached{ExactProbMaxStates, value, required: None})`,
  retaining the configured `exact_prob.max_states` value and no proof, value,
  certificate or counterexample from the partial product.

## Behavior

### Product byte admission

- EN-5 SHALL account for the bytes of each retained product state key, state,
  transition, action, label and associated product-owned record, together with
  temporary or planned product data that is live while a state or transition
  is being admitted. It SHALL charge a candidate before retaining or allocating
  its full representation. The charge SHALL use checked arithmetic; overflow
  SHALL stop admission rather than wrap or bypass the ceiling.
- A digital product SHALL have a 1 GiB ceiling for its retained and currently
  planned product working memory. This is a fixed internal EN-5 safety bound,
  not a new configurable `ExactProbLimits` member. It is a product admission
  bound, not a claim that measured process RSS equals charged product bytes.
  The bound leaves headroom for the model, runtime and other process memory
  under the 8 GiB resource cap used by the acceptance case.
- Before admitting a new product state, EN-5 SHALL enforce both the configured
  `exact_prob.max_states` count and the remaining byte ceiling. Before
  materializing an outgoing transition or staging a planned target, it SHALL
  enforce `exact_prob.max_transitions` and account for the data it will retain
  or keep live. It SHALL NOT construct an unbounded vector of candidate states
  or transitions before applying these limits.
- When the byte ceiling prevents admission of any retained or planned product
  data, including a state, transition or staging allocation, EN-5 SHALL stop
  with the typed `ExactProbMaxStates` limit and the configured
  `exact_prob.max_states` value. It SHALL return a settled incomplete record,
  never a truth value or partial evidence, and SHALL NOT rely on the operating
  system to terminate the process for memory exhaustion.
- This byte ceiling applies to FR-204's digital product. It does not change
  FR-204's route selection or the separate limits on its region product.

### Measurement calibration

QSL-3849 measured the same positive-reward digital product family in separate
8 GiB-capped runs. Its maximum RSS was 102,144 KiB at 100 states, 104,912 KiB
at 250 states, 109,976 KiB at 500 states and 118,520 KiB at 1,000 states.
The observed 100-to-1,000-state increase was 15.99 MiB, about 18.2 KiB per
added state. These are process measurements that include fixed and runtime
overhead; they calibrate the acceptance workload and are not a direct
per-state allocation charge.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1053-AC-1 | The digital builder charges retained and live planned product data before admission and never exceeds its 1 GiB product byte ceiling. Its meter does not treat the QSL-3849 process RSS measurements as direct allocations: the recorded maxima are 102,144 KiB at 100 states, 104,912 KiB at 250 states, 109,976 KiB at 500 states and 118,520 KiB at 1,000 states under separate 8 GiB-capped runs; the observed increase is 15.99 MiB across 900 added states, including fixed/runtime overhead. | Test (TC-709) |
| FR-1053-AC-2 | With QSL-3842's model and claim unchanged, `ExactProbLimits::default()` (including `exact_prob.max_states` 10,000,000) and an 8 GiB process cap, the product stops with a settled `Incomplete(LimitReached{ExactProbMaxStates, 10,000,000, None})` before the cap is exhausted. The process is not OOM-killed and produces a record. | Test (TC-709) |

## Dependencies

- FR-204 defines the digital timed product and its route; this requirement
  constrains only its product-construction memory.
- FR-203 defines exact-run limits and incomplete settlement.
- FR-196 defines the EN-5 probabilistic product.
- ADR-028 defines the exact probabilistic engine and digital MDP.

## Invariants

```text
live_retained_product_bytes + live_planned_product_bytes <= 1 GiB
```

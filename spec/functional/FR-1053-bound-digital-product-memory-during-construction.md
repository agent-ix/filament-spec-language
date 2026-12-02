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
  - target: ix://agent-ix/filament-specification/FR-331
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

- FR-203's `ExactProbLimits`, including `exact_prob.max_states`,
  `exact_prob.max_transitions` and this requirement's narrow exception,
  `exact_prob.max_product_working_bytes`.
- FR-204's digital MDP state keys, states, transitions, actions, labels and
  any product data staged while admitting them.

## Outputs

- A completed digital product within its count and byte limits; or
- `Incomplete(LimitReached{ExactProbMaxStates, value, required: None})`,
  with no proof, value, certificate or counterexample from the partial
  product. For byte-meter exhaustion, `value` is the configured
  `exact_prob.max_product_working_bytes` and `setting` is
  `exact_prob.max_product_working_bytes`. For state-count exhaustion, `value`
  is the configured `exact_prob.max_states` and `setting` is
  `exact_prob.max_states`. Both use FR-331's existing `limit-reached` shape
  `{limit, value, setting[, required]}`; FR-331 owns that wire detail.

## Behavior

### Product byte admission

- EN-5 SHALL account for the bytes of each retained product state key, state,
  transition, action, label and associated product-owned record, together with
  temporary or planned product data that is live while a state or transition
  is being admitted. It SHALL charge a candidate before retaining or allocating
  its full representation. The charge SHALL use checked arithmetic; overflow
  SHALL stop admission rather than wrap or bypass the ceiling.
- FR-203 bounds EN-5 work through `ExactProbLimits` and named request settings.
  As a narrow exception solely for digital product construction under FR-204,
  `ExactProbLimits` SHALL include the optional request member
  `max_product_working_bytes`, exposed as `exact_prob.max_product_working_bytes`.
  Its default is 1 GiB, and the caller MAY override it in the request. No other
  FR-203 limit or setting is changed by this exception.
- EN-5 SHALL enforce the configured `max_product_working_bytes` as the ceiling
  for retained and currently planned product working memory. The default 1 GiB
  is an internal EN-5 safety bound, not a process-memory limit and not a claim
  that measured process RSS equals charged product bytes. This bound leaves
  headroom for the model, runtime and other process memory under the 8 GiB
  resource cap used by the default-limit acceptance case.
- Before admitting a new product state, EN-5 SHALL enforce both the configured
  `exact_prob.max_states` count and the remaining byte ceiling. Before
  materializing an outgoing transition or staging a planned target, it SHALL
  enforce `exact_prob.max_transitions` and account for the data it will retain
  or keep live. It SHALL NOT construct an unbounded vector of candidate states
  or transitions before applying these limits.
- When the configured byte ceiling prevents admission of any retained or planned product
  data, including a state, transition or staging allocation, EN-5 SHALL stop
  with the existing typed `ExactProbMaxStates` limit, the configured
  `exact_prob.max_product_working_bytes` as `value`, and
  `exact_prob.max_product_working_bytes` as `setting`. When the configured
  `exact_prob.max_states` count prevents admission, EN-5 SHALL use that limit,
  the configured `exact_prob.max_states` as `value`, and
  `exact_prob.max_states` as `setting`. The cause remains FR-331's existing
  `limit-reached` shape `{limit, value, setting[, required]}`; no new cause
  member or kind is introduced. EN-5 SHALL return a settled incomplete record,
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
| FR-1053-AC-1 | The digital builder charges retained and live planned product data before admission and never exceeds the request's `exact_prob.max_product_working_bytes` ceiling (default 1 GiB). A request override is honored. Byte-meter exhaustion settles with the existing typed `ExactProbMaxStates` limit, the configured byte ceiling as `value`, and `exact_prob.max_product_working_bytes` as `setting`. State-count exhaustion uses that same limit, the configured `exact_prob.max_states` as `value`, and `exact_prob.max_states` as `setting`. The meter does not treat the QSL-3849 process RSS measurements as direct allocations: the recorded maxima are 102,144 KiB at 100 states, 104,912 KiB at 250 states, 109,976 KiB at 500 states and 118,520 KiB at 1,000 states under separate 8 GiB-capped runs; the observed increase is 15.99 MiB across 900 added states, including fixed/runtime overhead. | Test (TC-3248) |
| FR-1053-AC-2 | With QSL-3842's model and claim unchanged, `ExactProbLimits::default()` (including the default `exact_prob.max_product_working_bytes` of 1 GiB and `exact_prob.max_states` of 10,000,000) and an 8 GiB process cap, the product stops with a settled `Incomplete(LimitReached{ExactProbMaxStates, 1,073,741,824, None})`, whose setting is `exact_prob.max_product_working_bytes`, before the cap is exhausted. The process is not OOM-killed and produces a record. | Test (TC-3248) |

## Dependencies

- FR-204 defines the digital timed product and its route; this requirement
  constrains only its product-construction memory.
- FR-203 defines exact-run limits and incomplete settlement.
- FR-331 owns the existing `limit-reached` cause wire fields and JSON shape.
- FR-196 defines the EN-5 probabilistic product.
- ADR-028 defines the exact probabilistic engine and digital MDP.

## Invariants

```text
live_retained_product_bytes + live_planned_product_bytes
    <= exact_prob.max_product_working_bytes
default(exact_prob.max_product_working_bytes) = 1 GiB
```

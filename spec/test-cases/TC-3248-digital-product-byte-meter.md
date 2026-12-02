---
id: TC-3248
title: "Digital product byte meter settles before process exhaustion"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-1053
    type: verifies
  - target: ix://agent-ix/filament-specification/FR-331
    type: references
---
# TC-3248: Digital product byte meter settles before process exhaustion

## Description

Verify that EN-5 bounds retained and planned digital product bytes, honors a
request override, distinguishes byte-meter from state-count exhaustion in the
existing typed incomplete cause, and stops QSL-3842's unchanged positive-
reward timed model before an 8 GiB process cap or OOM. QSL-3849's separate-run
RSS series calibrates the workload only; it is not a direct allocation
measurement.

## Test Procedure

Run the QSL-3842 exact-probabilistic model and claim with its original domain,
unit, snapshot, and default settings under an 8 GiB process cap. Run the same
model with `exact_prob.max_product_working_bytes` overridden to 1 byte while
keeping `exact_prob.max_states` at 10,000,000. Run it again with the default
byte budget and `exact_prob.max_states` set to 64. Inspect each settled item
record and the process outcome. Calibrate the acceptance workload against
QSL-3849's separate 8 GiB-capped runs at 100, 250, 500, and 1,000 states.

## Expected Results

The default and 1-byte override runs settle as `incomplete` with the existing
`limit-reached` cause and `limit` set to `max_states`. For the default run,
`value` is 1,073,741,824 and `setting` is
`exact_prob.max_product_working_bytes`; for the override run, `value` is 1
with that same setting. The 64-state run has `value` 64 and setting
`exact_prob.max_states`. Each produces a record before process memory
exhaustion and carries no truth value or partial proof evidence. The default
run is not OOM-killed under the 8 GiB process cap. QSL-3849's RSS values remain
calibration observations including runtime overhead, rather than being
interpreted as direct product allocation sizes.

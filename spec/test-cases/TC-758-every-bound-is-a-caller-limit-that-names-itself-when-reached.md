---
id: TC-758
title: "Every bound is a caller limit that names itself when reached"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-277
    type: verifies
---
# TC-758: Every bound is a caller limit that names itself when reached

## Description

Verify that each lifecycle limit comes from the caller's limits value, and
that reaching it returns the common stop or refusal naming the limit, bound,
attempted count and setting.

Scope: FR-277-AC-1, FR-277-AC-2, FR-277-AC-3.

## Test Procedure

1. For each field of the limits types of `parse`, `format`, `select`, `check`, `package`, `execute`, `analyze`, `monitor`, `replay`, `inspect` and `render`, run the operation over its TC-755 step 6 input with default limits and read the stop record or refusal for that field.
2. Rerun with that field set to one below the counter.
3. Rerun with that field set to the counter.
4. Generate a source whose body is a 100,000-term sum and `check` it with `s3.nodes` raised to its node count, on a thread with the platform's default stack.
5. `check` the same source with `s3.nodes` one below its node count.
6. `execute` a function with `value.integer_bits` one below the largest value it forms.

Tag the tests `#[trace("TC-758", "<AC id>")]`.

## Expected Results

- Step 1: each run succeeds.
- Step 2: each run returns the common stop naming its bound and setting, except `format.output_bytes`, which returns `resource_exhausted`; each model-normalization field of `select` returns a stop naming its stage-local count bound and attempted count, without accounting-contract or charge-point fields; and `intake.input_bytes` returns `resource_exhausted`/`intake-limit-exceeded` with `kind`, `bound`, `actual` and `setting`. `execute` returns `Incomplete` with the common `StopRecord`; `analyze` settles each open item `incomplete` with that stop as its cause.
- Step 3: each run succeeds.
- Step 4: `check` succeeds, and the thread does not overflow its stack.
- Step 5: `check` returns `LimitExceeded` naming `s3.nodes`; no outcome names a depth.
- Step 6: the outcome `Incomplete` carries the common `StopRecord` naming
  `value.integer_bits`, its configured bound and the attempted value size.

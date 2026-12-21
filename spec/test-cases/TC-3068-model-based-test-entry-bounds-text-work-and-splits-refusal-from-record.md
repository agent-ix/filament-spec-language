---
id: TC-3068
title: "The model-based test entry bounds Text values and splits request refusals from settled records"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-752
    type: verifies
---
# TC-3068: The model-based test entry bounds Text values and splits request refusals from settled records

## Description

Verify `run_model_based_test`'s contract: exact Text ranking without domain-table materialization, value and storage limits before retention, request refusals as `Err`, every FSpec FR-190 settlement as a record, the `RootAdmission` seam, and the plan coordinator's limit mapping. Scope: FR-752-AC-10, FR-752-AC-11.

Catches a generator that allocates a caller-sized Text table before charging it, panics or settles `unsupported` on a large Text root, returns oracle disagreement as an error, admits refusal cases through anything other than `admit_arguments`, or ignores `AnalyzeLimits.simulation`.

## Test Procedure

1. Run the value clause `Huge` (`t: Text[0, 1099511627776; nfc]`, body `size(t) >= 0`) with seed 7 and `max_cases` 30 under a text-size or storage bound that the generated root exceeds; repeat over `unicode-scalars`; repeat over `Text[0, 4; nfc]` with sufficient bounds.
2. Call the entry with `max_cases` 0, `max_trace_length` 0, an unknown clause identity, and over an empty domain.
3. Over FR-752-AC-7's model, call the entry with a test-double `RootAdmission` that accepts `by` 7, then with `NativeAdmission`; call it for `Inc` with `max_trace_length` `None`, with no subject, and for `Square` with a subject and with `max_trace_length` `None`.
4. Call the entry for `Inc` with `explore.states` 1, then run `Inc` as a `model_based_test` plan step with `AnalyzeLimits.simulation` `max_states` 1.

## Expected Results

- Step 1: `Ok`, `incomplete`, typed value or storage stop naming its setting, bound, needed amount and generation locus, with `cases.generated` 0, no panic and not `unsupported`, twice; then `tested` with `cases.generated` 30.
- Step 2: `Err(ModelBasedTestRefusal)` naming each member, no case run; the empty domain `invalid_model_binding`/`malformed-declaration`.
- Step 3: `Ok` settled `failed` `oracle-disagreement`; then `Ok` settled `tested`, the `by` 0 and 7 cases refused by `admit_arguments`; then `missing-member` naming `max_trace_length`, `missing-member` naming `subject`, `unknown-member` naming `subject`, and a `Square` run that completes.
- Step 4: `tested`; the `by` 6 partition `uncovered` `undetermined` naming `max_states`/`explore.states`/1 with no case generated for it; `jam` `undetermined` naming the same limit; the plan step's record equal to the direct run's.

---
id: FR-1038
title: "Read the run request's verification plan member and run the selected plan"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-753
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-1037
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-824
    type: depends_on
---
# FR-1038: Read the run request's verification plan member and run the selected plan

## Description

FSL SHALL read a `native-run/1` request's `verification_plan` member as
FSpec FR-824's verification plan request, select the plan it names from the
plan documents FR-753 emits for the run's package, hand `initial`,
`seed`, `max_trace_length` and `max_value_bits` to the steps FSpec FR-824 says consume them, run the plan by FR-753's
coordinator when `execute` holds, and write FSpec FR-824's
`filament.verification-plan-outcome/v1` document as the run outcome's
`verification_plan` member, with the exit FSpec FR-824 assigns.

## Behavior

- The `verification_plan` member SHALL be the run request's one plan
  member, read by `fsl-command`'s strict reader before any stage runs for
  its closed member list and JSON kinds. FSL SHALL locate every refusal at
  FSpec FR-824's pointer prefixed by `/request/verification_plan`, the
  member's pointer in the `native-run/1` document the caller sent, as
  FR-1015 locates `export` refusals under `/request/export` and FR-1039
  locates `package` refusals under `/request/package`: FSpec FR-824's
  `/seed` is reported as `/request/verification_plan/seed`, and the whole
  member's defects at `/request/verification_plan`. The diagnostic carries
  the pointer as `details.path` and the code and cause FSpec FR-824 states
  for the defect: `invalid_runtime_input` with its member cause for a
  malformed member, and the selection's `missing_declaration`/`missing-name`
  or `ambiguous_declaration`/`ambiguous-name` for a plan name, as every other
  run-request member refuses.
- A member of the `verification_plan` object whose value is JSON `null` is
  read as absent, as the `export` reader reads it (FSpec FR-824); a `null`
  `verification_plan` member is not an object and refuses
  `wrong-value-kind` at `/request/verification_plan`. A `seed` that is a
  JSON number but not an integer literal from 0 to 2^64 − 1 (negative,
  fractional, exponent form, too large) refuses `invalid-value`; a `seed`
  of another JSON kind refuses `wrong-value-kind`.
- `max_trace_length` and `max_value_bits` SHALL be read as `seed` is: an
  integer literal from 1 to 2^64 − 1, and from 1 to 64, respectively, else
  `invalid-value`, and `wrong-value-kind` for another JSON kind, at
  `/request/verification_plan/max_trace_length` and
  `/request/verification_plan/max_value_bits`. When `execute` holds and the
  selected plan has a step that consumes one of them, an absent member
  refuses `invalid_runtime_input`/`missing-member` at its pointer, naming
  the first consuming step in source order, before any step runs and after
  the selection, `max_trace_length` first when both are missing; FSL sets
  no default, because FSpec FR-190 forbids inventing a bound.
- A `measured` step's decision is written only in its disposition's
  `result`, at `result.verdict.decision`, and the disposition carries no
  other member than FSpec FR-824's closed member table; a run with `execute` `false`
  writes `status` `null`.
- FSL SHALL select the plan as FSpec FR-824 "Selection" states, by the
  emitted plan documents' `plan.qualified_name`, using the same lookup and
  refusals FR-1037 uses for a synthesis declaration, so an omitted name
  runs the unit's only plan.
- FSL SHALL read `/request/verification_plan/universe_snapshot` as a path to a
  `filament.state.snapshot/v1` document relative to the run request's
  directory. It SHALL admit that document as a current snapshot for the
  selected model using FR-106 and use each admitted `complete: true`
  population row's exact object-key list to provide the selected steps'
  population universes. The snapshot is a source
  of object identities only; its field values do not become initial states.
  When both `universe_snapshot` and `initial` are present, the former is the
  universe authority and every initial snapshot is admitted against it; an
  initial snapshot cannot add an object key to that universe. When
  `universe_snapshot` is absent, FSL SHALL retain the existing universe
  derivation from the admitted initial snapshots.
- FSL SHALL admit `universe_snapshot` before admitting `initial` snapshots.
  A missing path refuses `io-error` at
  `/request/verification_plan/universe_snapshot`; a non-string value refuses
  `wrong-value-kind` at that pointer; a document that fails FR-106 admission
  retains FR-106's code and cause and prefixes its member path with
  `/request/verification_plan/universe_snapshot`.
- FSL SHALL resolve `initial` against the request file's directory and
  admit it for each consuming step's model with that model's snapshot
  admission, and SHALL give each `model_based_test` and
  `probabilistic_statistical` step the request's `seed` (default `0`),
  and SHALL carry `max_trace_length` and `max_value_bits` in `PlanInputs`
  (FR-753) to the `model_based_test` steps FSpec FR-824 says consume them.
  When `initial` is absent, FSL SHALL give each consuming state-subject step
  FR-120's complete initial-state domain over the admitted finite population
  universes from `universe_snapshot` and FR-752's FR-190 value domains.
- The consumer set for `universe_snapshot` SHALL contain only state-subject
  `model_based_test` steps, independently of the broader `initial` consumer
  set. When a caller supplies `universe_snapshot` to a plan with no such
  tester, FSL SHALL refuse it as `unknown-member` before opening that snapshot
  file, on both routes.
- FSL SHALL refuse `universe_snapshot`, `initial`, `seed`, `max_trace_length` or `max_value_bits`
  on a selected plan with no step that consumes it, `unknown-member` at its
  pointer.

- The request member `require_certified`, a JSON boolean, absent meaning
  `false`, sets the `certification` the run's steps settle under ([FR-1052](FR-1052-settle-a-proof-that-is-not-certified-inconclusive-when-the-request-requires-certified-proofs.md)).

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1038-AC-1 | `{"plan": "Release", "execute": true, "initial": "initial.json", "seed": 7, "max_trace_length": 8}` over FR-753-AC-4's unit writes `verification_plan.format` `filament.verification-plan-outcome/v1`, `safe` `refuted`, `tested` with `evidence` `tested`, `timely` `blocked` by `safe`, `failed_steps` `["safe"]` and `inputs` `{"initial": "initial.json", "seed": 7, "max_trace_length": 8, "max_value_bits": null}`, exit `22`, FSpec FR-301's highest-severity code of the refuted and the blocked step; `{"plan": "Release", "emit": true, "execute": false}` writes the plan document with three nodes and one `requires` edge, exit `0`. | Test (TC-3018) |
| FR-1038-AC-2 | `{"max_trace_length": 8, "universe_snapshot": "universe.json"}` over the unit's only plan runs `Release`; FSL admits `/request/verification_plan/universe_snapshot` before any `initial` snapshot, and the admitted current `universe.json` supplies the finite object universe. With no `initial` snapshot, the FR-752 record is `tested`, its `inputs.initial` is `null`, and each case starts from FR-120's complete initial-state domain. A numeric `universe_snapshot` refuses `wrong-value-kind` at `/request/verification_plan/universe_snapshot`; a missing file refuses `io-error` there; an incomplete population row supplies no finite universe and reaches FR-752's RequiresBound refusal. With a second plan `Other` it refuses `invalid_runtime_input`/`missing-member` at `/request/verification_plan/plan`; `plan` `Nope` and `plan` `Never` (an invariant) each refuse `missing_declaration`/`missing-name` there; `seed` `"7"` refuses `wrong-value-kind` at `/request/verification_plan/seed`; each request refusal exits `20` with no `verification_plan` outcome. | Test (TC-3018) |
| FR-1038-AC-3 | Over FR-753-AC-4's unit, `seed` `-1`, `7.5` and `18446744073709551616` each refuse `invalid_runtime_input`/`invalid-value` with `details.path` exactly `/request/verification_plan/seed`, and `"verification_plan": null` refuses `wrong-value-kind` with `details.path` exactly `/request/verification_plan`, each exit `20` with no outcome; `{"plan": "Release", "seed": null, "emit": null, "initial": null, "max_value_bits": null, "max_trace_length": 8}` runs `Release` with `inputs` `{"initial": null, "seed": 0, "max_trace_length": 8, "max_value_bits": null}`; a `measured` disposition has exactly the members `status`, `method`, `evidence`, `blocked_by` and `result`, its decision at `result.verdict.decision.type`; `{"plan": "Release", "emit": true, "execute": false}` writes `status` `null`, exit `0`. | Test (TC-3032) |
| FR-1038-AC-4 | Over FR-753-AC-4's unit, `{"plan": "Release"}` refuses `invalid_runtime_input`/`missing-member` with `details.path` exactly `/request/verification_plan/max_trace_length`, naming the step `tested`; `max_trace_length` 0, `-1` and `8.5` each refuse `invalid-value` and `"8"` `wrong-value-kind` there; `max_value_bits` 8 on `Release` refuses `unknown-member` at `/request/verification_plan/max_value_bits`; with a plan `Sized` whose one `model_based_test` step `s` checks a state clause over a model with a field `n: Integer`, `{"plan": "Sized", "max_trace_length": 8}` refuses `missing-member` at `/request/verification_plan/max_value_bits` naming `s`, and `max_value_bits` 65 `invalid-value` there; each exits `20` with no outcome. With `max_value_bits` 8, `s` runs with `max_trace_length` 8 and `max_value_bits` 8, its FR-752 record's `provenance.max_value_bits` is 8, and `inputs.max_value_bits` is 8. | Test (TC-3032) |

## Dependencies

- FR-753 (the plan and coordinator); FR-1037 (the shared selection);
  FSpec FR-824.

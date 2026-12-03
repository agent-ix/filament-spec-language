---
id: TC-761
title: "FSL engine manifests register, and the provider entry returns analyze's records"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-280
    type: verifies
---
# TC-761: FSL engine manifests register, and the provider entry returns analyze's records

## Description

Verify what FSL supplies to the driver's `prove`: each engine's FR-331 manifest and the provider entry.

Scope: FR-280-AC-1, FR-280-AC-2, FR-280-AC-4 to FR-280-AC-11.

## Test Procedure

1. Inspect the source ownership boundary: each engine manifest is defined in its engine module, while `fsl-route` contains registry and conversion logic only. Read each FSL engine's provider manifest with the FR-331 reader and convert it with FR-288's conversion.
2. For each TC-762 item, settle it `Supported` on its engine as a `NegotiatedItem` and pass it, with the `CheckedPackage`, `SubjectBinding`, `SourceProvision` and `AnalyzeLimits` of the same run, to `fsl_analyze::provider::run`; call `analyze` over `Engines::fsl()` with the same item settled `Supported` on the same backend.
3. Convert EN-4's manifest, admit the descriptor, register it with a descriptor advertising the same pair with evidence `{exact}`, and compute the candidates of a `statistical` and of an `exact` probabilistic item.
4. Check `Service` (FR-185-AC-7), supplemented with TC-628 step 4's independent `test/mixed-workload` selection and `Both` workload, and confirm `emit_checked` emits the supplemented unit with `Both` over the selected package's `model_root` and its two operation weights (FR-740-AC-9). Keep `Service`'s stochastic model, `Steady` workload, claim, initial snapshot and universe unchanged. Pass its `CheckedPackage` and the `SourceProvision` of its source to `fsl_analyze::provider::run` with the `NegotiatedItem` settled `Supported(en-4)` for the `2 ms` claim of ADR-024 §7.2 over `Service` (`statistical`, Okamoto, seed 7, `max_witnesses` 3); call `analyze` with the same item, checked package, binding and limits; replay each returned witness with `replay_sampled_witness` over `Service`'s checked subject.
5. Pass step 2's routed items in reverse order to the entry; then pass them with a binding whose `universes` name an undeclared population, and with a binding whose `initial` snapshot identity is absent from `snapshots`.
6. Convert EN-1's manifest, admit the descriptor, register it with a descriptor advertising `temporal-satisfaction` with `dynamics` `["hybrid"]`, and compute the candidates of a temporal item with no `requirements` and of one carrying `"requirements": ["hybrid-dynamics"]`.
7. Convert EN-5's manifest, admit the descriptor, and register `Engines::fsl()`'s descriptors; compute the candidates of an `exact` and of a `statistical` probabilistic item.
8. Through `fsl_analyze::provider::run` over `Engines::fsl()`, run FR-281-AC-1's, AC-2's, AC-11's and AC-6 (a)'s items, each as a `NegotiatedItem` settled `Supported` on its engine, and call `analyze` with the same items.
9. Pass step 2's items to the entry with a `SourceProvision` that omits the source the package names.

Tag the tests `#[trace("TC-761", "<AC id>")]`; tag step 1 ownership inspection with `FR-280-AC-11`.

## Expected Results

- Step 1: each converts to a `BackendDescriptor` whose (kind, mode) pairs equal the claim kinds the engine settles in TC-762.
- Step 2: each pair of terminal records is equal.
- Step 3: the descriptor advertises exactly (`probabilistic-satisfaction`, `unbounded`) with `{statistical}` and the `domains` `{population, integer}`, and is admitted; the `statistical` item's candidates are the EN-4 identity alone and the `exact` item's the other identity alone.
- Step 4: `emit_checked` emits the supplemented unit, including `Both` with the selected package's `model_root` and exactly its two operation weights; the strict reader admits it. The entry returns one `measured`, `rejected` record equal to `analyze`'s, with the same three witnesses, and each witness replays `Reproduced`.
- Step 5: the records return in the reversed order, each equal to step 2's; then one `declined` record per item, cause `invalid-input`, code `invalid_runtime_input`/`wrong-role-mapping`; then one `declined` record per item, cause `incomplete-input`, code `unavailable_observation`/`missing-required-artifact`; no engine runs in either.
- Step 6: the descriptor advertises exactly (`temporal-satisfaction`, `bounded`) and (`temporal-satisfaction`, `unbounded`) with the `domains` `{population, integer}`, fairness kinds `{weak, strong}`, no evidence kinds and no `dynamics`, under a `BackendId` other than EN-4's, and is admitted; the item with no `requirements` has the EN-1 identity alone as its candidate and the hybrid item the other identity alone.
- Step 7: the descriptor advertises exactly (`probabilistic-satisfaction`, `unbounded`) with `{exact}` and the `domains` `{population, integer}` under `en-5`, and is admitted; `Engines::fsl()` holds `en-5`; the `exact` item with an `unbounded` extent settles `Supported(en-5)`.
- Step 8: `proved` naming `en-5`; `refuted` naming `en-1` with its counterexample; `unsupported` with `unsupported_projection`/`unbounded-extent`; `incomplete` naming `max_states`; each equal to `analyze`'s record for the same item.
- Step 9: one `declined` record per item, cause `incomplete-input`, code `missing_import`/`missing-selection`, no engine run.

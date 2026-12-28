---
id: TC-3020
title: "Export admission codes, observer refusal, charges and cause spelling"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-1015
    type: verifies
---
# TC-3020: Export admission codes, observer refusal, charges and cause spelling

## Description

Verify the structured refusal codes of malformed export members, the `unsupported` refusal of an observer the build cannot run, the `limit-reached` cause of a denied charge, the once-per-node charge of shared closure nodes, and the spelling of a cause's `node` and `locus`. Scope: FR-1015-AC-9 to AC-17 and AC-20 to AC-21.

## Test Procedure

1. Export the counter with `obligations` `[]`, without `obligations`, and with `minimum_fidelity` `7`.
2. Export `SlowEnough` over `Braking` under `any` with `observer` `apalache` and an `output` path, then with `export.nodes` 1 added, then without `observer`; export the counter's `Bounded` to Lean with `observer` `lean` and an `output` path, then with `export.nodes` 1 added.
3. Export the counter under `export.steps` 1, then under `export.nodes` 1 and `export.steps` 1.
4. Over the spine unit with invariants `Low` and `High`, find the least `export.nodes` for `["Low"]`, `["High"]` and `["Low", "High"]`.
5. Export `SlowEnough` over `Braking` under `any` and read each cause's `node` and `locus`.
6. Export the counter's `Bounded` to TLA+ and to Lean. Count its export definitions N, including the separately written TLA+ `VARIABLES` statement, and find the least `export.nodes` C. Export again under `export.steps` C + N and C + N - 1, each with a fresh output path.
7. In a build that does not lower protocol subjects, export a temporal clause that a protocol requires, under the default floor and under `any`.
8. Export a program whose checked package admission refuses `invalid_package`, and one with a missing import.
9. Export with a `protocols` binding an analyze request accepts, then with an unknown member in it.
10. On a host with neither `FSL_TOOL_JAVA` nor `FSL_TOOL_TLA2TOOLS` set, export the counter's `Bounded` to TLA+ with `observer` `tlc` and `output` `{"file": "m.tla"}`, then with `export.nodes` 1 added.
11. Export the counter's no-initial temporal clause `T` to TLA+ without limits. Count all export definitions N in the target text, counting one statement for `CONSTANTS`, each contiguous `ASSUME`, and `VARIABLES` separately. Independently find the least `export.nodes` C that permits classification, then export with `export.steps` C + N to `exact.tla` and C + N - 1 to the distinct `under.tla` path.

## Expected Results

- Step 1: `code` `invalid_runtime_input` with `cause` `invalid-value`, `missing-member` and `wrong-value-kind`, at their `/request/export` paths, exit 20; no `invalid-request`.
- Step 2: `unsupported_projection`/`unsupported-requested-capability` naming `apalache`, exit 21, no text, package or file; `export.refusal` holds exactly `code`, `cause`, `capability` `observer`, `observer` `apalache`, a non-empty string `reason` and `details` `{"path": "/request/export/observer"}`; the same with `export.nodes` 1, not `incomplete`; then `assembled`, exit 0; the Lean export refuses the same way naming `lean`, with and without `export.nodes` 1.
- Step 3: `incomplete`, `records` `[]`, `cause` `limit-reached` with `steps`, 1 and `export.steps`, exit 22; then `nodes`, 1 and `export.nodes`.
- Step 4: the pair's value is less than the sum of the singles and at least their maximum.
- Step 5: each `node` is a canonical node-id string of the package, equal to the matching `name_map` entry's; each `locus` is `null` or a region with `start < end`.
- Step 6: `assembled`, exit 0, under C + N, and the new file equals `target_text` byte for byte. Under C + N - 1, `incomplete` with `limit-reached` `steps`, value C + N - 1, `export.steps`, exit 22, and no package, target text or output file.
- Step 7: `refused` with the seven-member `unimplemented_capability`/`unimplemented-meaning` refusal naming the protocol clause construct, exit 21, no text, package or file, under both floors.
- Step 8: each keeps its own code, cause, locus and exit; neither exits 30.
- Step 9: admitted with the binding; then the analyze reader's refusal at `/request/export/protocols/0`, exit 20.
- Step 10: `refused`, `unsupported_projection`/`tool-unavailable`, `export.refusal` holding exactly `code`, `cause`, `capability` `observer`, `observer` `tlc`, `tool` `tlc`, a non-empty string `reason` and `details` `{"path": "/request/export/observer"}`; exit 21, `last_stage` null, no text, package or file; the same with `export.nodes` 1, not `incomplete`.
- Step 11: under C + N the export is `assembled`, exit 0, and `exact.tla` exists with bytes equal to the unbounded target text. Under C + N - 1 it is `incomplete`, `records` `[]`, with cause `{"type": "limit-reached", "limit": "steps", "value": C + N - 1, "setting": "export.steps"}`, exit 22; it has no `target_text` or `package` member and no `under.tla` file.

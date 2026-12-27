---
id: TC-2410
title: "An analyze request over a selected checked package equals the request over its source"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-850
    type: verifies
---
# TC-2410: An analyze request over a selected checked package equals the request over its source

## Description

Verify that a `native-analyze/1` request selecting a v2 checked package is
analyzed from its handoff directory's package, manifest and root/dependency
witness files alone, gives the source route's outcome, and
refuses malformed or mismatched package input before any engine runs.
Scope: FR-850-AC-1 to FR-850-AC-5, FR-850-AC-12 to AC-17 and FR-850-AC-19.

## Test Procedure

1. Compile the Counter program with `Bounded`, `BelowThree` and `AtMostTwo` through a compile request carrying the `handoff` member; analyze it from source and from the handoff directory selected as `package` `{"directory": ...}`, with explicit items and with no `items`.
2. Compare the `AtMostTwo` refutations of the two routes.
3. Select a handoff directory whose `checked-package.json` holds `{}`, a v1 document, the bytes with one source-map entry removed, and non-JSON bytes.
4. Add `program`, a `libraries` entry or `integer_division` beside `package`; empty `models`; add a `models` entry the package does not record.
5. Ask for the item `{"claim": "Missing"}` over the package.
6. Compile a root importing `test/z` as `z`, whose `answer` calls `test/a::answer`, returning Integer `42`. The root's function returns `z::answer()` and its Counter temporal claim is `always holds(c.value <= z::answer() - 40)`. Run its function and analyze its claim from source and from the written handoff. Remove source files and `sources/`, then repeat package execution and counterexample replay.
7. Compile the FR-517-AC-28 diamond sharing `test/shared`. Check its one shared artifact triple; remove a transitive artifact, supply a foreign/conflicting artifact, and mutate manifest order, uniqueness, closure membership and canonical paths. Execute every supplemental FR-850-AC-13 table variant separately, retaining raw duplicate JSON members: malformed JSON; missing/repeated top-level and row members; unknown members; wrong kinds; unknown format; reachable `test/shared` row omitted while its physical files remain; and listed `test/shared` artifact file removed. Exercise a symlink, non-regular file and lock cycle.
8. Remove each dependency witness in turn, including an empty equality file, then swap non-empty witnesses between distinct packages; retain the unchanged directory as a positive control.
9. Measure the total files/bytes of the selected root and closure once, then run at the exact byte allowance and one below; test totals 64 and 65 files and exact/one-short strict-read heap and native-join logical storage allowances. For the transitive function counterexample of supplemental FR-850-AC-15, also request independent `Bounded`. For each route `r`, measure its unchanged FR-071-AC-7 encoded-request baseline `P_r`, including root bytes and all existing target/profile/stage/source/byte-provision metadata and payloads. The source fixture legitimately has `P_source > P_directory`. Measure the same unique consumed external `test/z` and `test/a` package-byte total `D` on both routes, excluding the root and unconsumed artifacts; set `R_r = P_r + D`. Repeat each route at `replay.input_bytes` `P_r` and `R_r`, with earlier replay phases fitting `P_r`, intake/I2/search bounds sufficient and source absent on the package route. Preserve the source replay path and existing decode order.
10. Add a domain selection used only by a library in that closure, supplying its matching document beside the root's documents; repeat with that document missing and with content the dependency's recorded selection refuses.
11. Run FR-941's worked two-refuting-requirements finite replay with each authored `requires` order. Read the requirement-set order from admitted resolved structural keys. Compile each source into its own handoff, record its source result, remove source provisions, and repeat its package request with unchanged trace, models, bindings and sufficient limits.
12. Compile a unit containing a 270-member enum and one equality application `a = b` over that enum. Its package, manifest, identity and equality files total more than 8388608 bytes while admission fits the published `i2.*` defaults. Analyze the handoff directory and the source with no limit given.

## Expected Results

- Step 1: equal outcomes except the `request` selection member; equal exit codes; equal default item order.
- Step 2: equal counterexample and replay target, `reproduced` `true`.
- Step 3: each refuses `invalid_package` at the request stage with the reader's cause and pointer, exit 20, `items` empty.
- Step 4: `invalid-request` naming the member; `missing_import`/`missing-selection` naming `test/counter`; `invalid_package`/`conflicting-definition` naming the extra entry; each exit 20.
- Step 5: the item settles `invalid-request` `unknown-claim` naming `Missing`.
- Step 6: function value `42` on both routes and equal source/package item records/counterexamples/reproduced replays, including after source deletion; no source compile or source provision is consulted.
- Step 7: the diamond's shared triple is read/admitted once. Assert the exact code, cause and retained file/pointer in every supplemental FR-850-AC-13 mutation row, before any item runs (`items` `[]`, `last_stage` `null`, exit `20`). In particular, omitted `test/shared` selection yields `missing_import`/`missing-selection` at `dependencies/0/checked-package.json`, `/lock/dependency_selections/0`, naming `test/shared`; leaving its manifest row but removing its package file instead yields `invalid_package`/`missing-file` naming `dependencies/2/checked-package.json`. No unlisted directory search repairs the first. A missing manifest refuses even for an import-free unit.
- Step 8: missing indexed witness files refuse `missing-file`; foreign witness joins retain the original refusal at the dependency's file, never joined against the root; the positive control completes.
- Step 9: exact intake/read/join allowances complete; one-short bytes/file-count stops are intake `incomplete`/`resource_exhausted`, exit `22`; read/join stops retain the original `i2.*` setting and typed refusal, with no per-dependency budget reset. Shared diamond files count once. At `replay.input_bytes = P_r`, the encoded request fits but the consumed closure produces actual attempted total exactly `R_r = P_r + D`: the library-dependent item is item-local `inconclusive`/`replay_refused` carrying `stage_limit_exceeded`/`input-bytes-exceeded`, setting `replay.input_bytes`, bound `P_r` and actual `R_r`. Assert each complete route-specific refusal and numeric diagnostic rendering without stripping or normalizing fields. `Bounded` remains `proved` with its unlimited record and both items remain. It is never an unverified `refuted`, `failed` or whole-request refusal. At exact total `R_r`, the library item returns its original `refuted` counterexample with `replay.reproduced` `true`, and `Bounded` is unchanged. Unlimited/exact-success semantic records agree across routes; the only additional cross-route differences allowed are the effective replay-byte-budget value and numeric byte-budget refusal values/renderings named by FR-850. The root is counted once; no existing metadata/source-provision charge disappears, no decode phase moves and no source fallback runs.
- Step 10: the library-only domain document is admitted against that library; its removal refuses missing selection, and changed content retains the dependency reader's refusal, never an extraneous-root-model refusal or a substituted witness.
- Step 11: both routes select the same first canonical refuting clause and carry equal temporal disposition, counterexample, diagnostic, replay and exit code under FR-850's existing exceptions. Reversing authored requirements does not change the selected clause/evidence. No source or authored-order carrier is consulted on the package route.
- Step 12: both routes settle the claim `proved` with equal items, exit 0.

Tests: package-route command integration tests and `fsl-analyze/tests/it/analyze_package_selection.rs`.

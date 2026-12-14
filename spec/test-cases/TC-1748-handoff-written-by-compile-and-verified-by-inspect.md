---
id: TC-1748
title: "Handoff written by compile and verified by inspect"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-665
    type: verifies
---
# TC-1748: Handoff written by compile and verified by inspect

## Description

Verify the compile request's `handoff` member and the handoff verify operation. Scope: FR-665-AC-1, FR-665-AC-2, FR-665-AC-3, FR-665-AC-5, FR-665-AC-6 and FR-665-AC-7: every `inspect --handoff` refusal carries an `input` locus naming the directory as written and the member file.

## Test Procedure

1. Compile `tests/fixtures/spine-compile.native` with FR-665-AC-1's `handoff` member.
2. Verify the directory; then a copy with an altered node count in `selection.json`, copies whose `checked-package.json` has its first byte changed to `!`, is empty and is the single byte `0xFF`, and a copy with the `end` of the first `source_map` region one greater. Over the handoff of a unit with `div` under the floor law, verify AC-6's changed copies.
3. Send the request without `native_join`, with `corpus` `all` and with member `digest`; then repeat step 1 over the existing directory.
4. Run `inspect --handoff handoff` with `selection.json` removed, then as `inspect --handoff ./handoff/`; run `inspect --handoff absent`; inspect step 2's node-count copy and a copy whose `checked-package.json` `contract_version` is `filament.checked-package/v1` and read each diagnostic's `locus`.
5. Compile a request whose `program` is `unit.native` with source identity `test:unit:a` and whose one library `test/a` is `lib.native`, with FR-665-AC-1's `handoff` member; `unit.native` is a first-line comment `// checked unit` then `import "test/a" as a; function answer using v(): Integer pure { 7 + a::answer() }`. Inspect `handoff` (control), then each of these copies, one change each, everything else held fixed: (a) the unit file with `{ 7 +` changed to `{ 8 +`; (b) the unit file with the first comment letter `c` of `checked` changed to `k`, the length unchanged; (c) the library file with its body edited; (d) `checked-package.json` replaced by the file written by the same request with only the unit's source identity changed to `test:unit:b`; (e) `checked-package.json` with the `source` values of two `source_map` entries, one in the unit and one in the library, swapped; (f) the moved-region copy of step 2.

Tag the tests `#[trace("TC-1748", "<AC id>")]`.

## Expected Results

- Step 1: exit 0; the directory holds the package bytes, `selection.json` of format `filament.checked-handoff.selection/1`, `identities.json`, `equality.json` and `inventory.json`, and no `mutations/`.
- Step 2: success with operation `inspect`; the count's `SelectionAxis` refusal; the strict reader's typed refusal for each damaged file, written as `handoff-reader` at `member` `checked-package.json`; success for the moved region; AC-6's code, cause and pointer for each changed law row.
- Step 3: `invalid-request` naming the member and no directory; the repeat refuses naming the path and leaves the files unchanged.
- Step 4: `handoff-read` with `{"kind": "input", "member": "selection.json", "operand": "handoff", "pointer": null}`, exit 20, then the same with `operand` `./handoff/`; `handoff-read` with `member` `null` for `absent`; `handoff-read-back-differs` at `member` `selection.json`; `handoff-reader` at `member` `checked-package.json`, `pointer` `/contract_version`, for the `v1` header copy; no `artifact` locus.
- Step 5: the control and (f) exit 0, operation `inspect`, category success. (a), (b) and (c) exit 20, operation `inspect`, one diagnostic with code `handoff-source-digest-differs` and `locus` `{"kind": "input", "member": "<the edited file, relative to handoff>", "operand": "handoff", "pointer": null}`; (a) and (b) are separate vectors, so the digest and not a package difference decides (b). (d) and (e) exit 20, operation `inspect`, one diagnostic with code `handoff-source-identity-differs` and `locus` `{"kind": "input", "member": "checked-package.json", "operand": "handoff", "pointer": null}`.

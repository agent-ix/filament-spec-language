---
id: TC-742
title: "native-run-result/2 carries basis and witness, and its strict reader refuses malformed and /1 documents"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-267
    type: verifies
---
# TC-742: native-run-result/2 carries basis and witness, and its strict reader refuses malformed and /1 documents

## Description

Verify FR-267: the `/2` writer encodes FR-266's `basis` and `witness`
canonically, the reader round-trips them and refuses every malformed
witness, basis and version, and `run`'s command-error envelope is `/2`.

Scope: FR-267-AC-1 to FR-267-AC-3 and FR-267-AC-19.

## Test Procedure

1. Write the `/2` documents for FR-266-AC-1's `AllBelow` over `high` and
   over `low` reports and FR-108's value-limit-stop report. Re-encode each
   document's parsed JSON with the RFC 8785 encoder and compare bytes; read
   each back.
2. Edit the `high` document, one edit per read: remove `witness.index`;
   add a member to `witness`; set `witness.trace_position` to `0`; remove
   `basis`; set `basis` to `closed-scope`, keeping `witness`; remove
   `witness`, keeping `decisive-counterexample`; set `format` to
   `native-run-result/1`; set `format` to `native-run-result/3`.
3. Call `command`'s `run` in process over a native-run/1 request whose source declares
   `edition "9-draft"`, in the change that lands FR-100's clause runner.

4. Write FR-330-AC-12's `forall` violation report, read it back, and then add a `decisive` member inside the written `temporal` member and read that.

Tag the tests `#[trace("TC-742", "FR-267-AC-n")]`.

## Expected Results

- Step 1: `format` `native-run-result/2`; `decisive-counterexample` with the
  `forall` occurrence key, the reference to `mid`, `index` 1, the
  population-root path and no `trace_position` member; `closed-scope` and
  `unavailable` with no `witness` member. Each document's bytes equal its
  re-encoding, and each read gives the written basis and record.
- Step 2: eight refusals, each naming the edited member; the two `format`
  edits refuse under the unsupported-version rule.
- Step 3: exit 20, no result document, a refusal envelope holding exactly
  `format` `native-run-result/2`, `stage` `profile`,
  `code` `unknown_edition`, `cause` `unsupported-selection`, `message`,
  `details` and `basis` `unavailable`,
  with no `witness` member.
- Step 4: the read-back report has an equal verdict and counterexample and no `decisive`; the written `temporal` member holds none; the edited document is refused naming the `decisive` member.

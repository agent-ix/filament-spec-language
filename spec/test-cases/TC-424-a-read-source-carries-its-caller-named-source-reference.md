---
id: TC-424
title: "An admitted source carries the source reference its caller named, and its node keys follow its labels"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-001
    type: verifies
---
# TC-424: An admitted source carries the source reference its caller named, and its node keys follow its labels

## Description

Verify FR-001's source reference: admission keeps the caller's two labels
exactly, refuses an empty or blank label, and a declaration's key depends
on the authority and identity but not on the source bytes. This catches a
defaulted or path-derived label, a reference that carries any other member,
and source content that leaks into a node key.

Scope: FR-001-AC-1, FR-001-AC-5 to FR-001-AC-16.

## Test Procedure

1. Admit bytes `b` as authority `agent-ix`, identity `specs/a.quire`.
   Admit bytes `b'` under the same labels.
2. Admit `b` twice, each with one of the two labels empty, twice more,
   each with one label a single space, and twice more, each with one
   label U+3000 IDEOGRAPHIC SPACE. Admit `b` once with the authority U+200B
   ZERO WIDTH SPACE.
3. Check package declarations holding record `Point` with field
   `x: Int[0, 9]` under the reference of `b` as (`a`, `u`), under the
   reference of `b'` as (`a`, `u`), under the reference of `b` as
   (`c`, `u`), and under the reference of `b` as (`a`, `v`).
4. Admit `a\xffb` and `ab\0c` as (`a`, `u`); admit `b` with an empty
   identity; admit five bytes under a four-byte ceiling.
5. Render the region `[4, 7)` of admitted source `ab\ncdéf`.
6. Admit `b` with the identity and the authority blank; with the identity
   blank and an empty path; and with both labels non-blank and an empty
   path.
7. Apply a low-level incremental edit with a foreign expected source identity;
   offer a retained authoring request with a foreign source label at the current
   issued revision directly to the owner's raw edit, with an otherwise valid
   replacement. Verify its requested tuple and that bytes and revision remain
   unchanged. Capture a valid request, edit its owner, and receive the old answer;
   also offer another edit with the old request.
8. From a caller outside CST, use `SourceIdentity::first_blank_label` for
   the blank-label combinations in steps 2 and 6. Construct the existing
   typed refusal from its public fields, with no region, and project it
   through `fsl_cst::diagnostic::source_refusal` before offering bytes or
   admitting a source. Also project an empty-path refusal.
9. Project each `SourceReadCause`, retaining distinctive source labels,
   path and message. Use no region for blank-label, empty-path,
   reference-invariant and byte-budget refusals; use the original offered
   source's region for invalid UTF-8, BOM and NUL refusals.
10. Repeat projection with ceilings below and above 1 MiB. For source-read
    refusals reachable through `Source::read_typed`, compare direct
    projection with `read_source` under the same inputs and ceiling.
11. From outside Foundation, borrow each typed refusal through
    `fsl_foundation::diagnostic::source_refusal`, using its original offered
    bytes and ceiling. Repeat with distinctive identity, path and message,
    with ceilings below and above 1 MiB, and with no region and an
    unrenderable region. After the native projection, consume the same
    refusal through CST's projection. For every source-read refusal
    reachable through `Source::read_typed`, compare the direct borrowed
    native projection with `Source::read` under equal inputs and ceiling.

Tag the tests `#[trace("TC-424", "FR-001-AC-n")]` with the AC each backs.

## Expected Results

- Step 1: the reference reads the two labels exactly and has no other
  member; the second is equal to it.
- Step 2: each blank-label admission refuses with
  `invalid_source_identity`, cause `blank-label`, field `label` naming the
  blank label (`authority` or `identity`). The U+200B authority admits.
- Step 3: `Point` has the same key under the first two references, and
  the third and fourth references each give a key different from it and
  from each other.
- Step 4: region `[1, 1)` under the `RawSourceRef` of `a\xffb`; region
  `[2, 3)` under that of `ab\0c`; the last two refuse with no region, not a
  region at byte 0. This checks the behaviour change FR-001 states.
- Step 5: start line 2, column 2; end line 2, column 4. The region holds
  only its reference, 4 and 7.
- Step 6: `blank-label` with `label` `authority`; `blank-label` with `label`
  `identity`, not `empty-path`; `invalid_source_identity`/`empty-path` with
  no field.
- Step 7: the low-level edit and the current authoring edit from the retained
  foreign-label request each refuse with `invalid_source_map`
  and no region, with host causes `EditPredecessor` and `RequestRevision`
  respectively; neither is `invalid_source_identity`. The obsolete authoring
  answer and edit return `Stale`, retaining their full requested
  source/revision/profile and the owner's current revision, with no applicable
  result payload and no mutation.
- Step 8: no bytes, admitted source or filesystem operation is needed.
  The projected cause's `identity_fields()` names `blank-label` and exactly
  the first blank label, authority before identity. U+200B is not blank.
  Empty-path has cause `empty-path` and no label. Every absent region stays
  absent, never byte zero.
- Step 9: the code and complete cause match FR-001's projection table;
  phase is `Source`, related regions are empty, and the identity, path,
  message and optional region equal the supplied values exactly.
- Step 10: only byte-budget refusals carry a syntax limit, with precisely
  the supplied bound. Direct projection and `read_source` agree on every
  diagnostic field, including the limit and optional region.
- Step 11: the native diagnostic retains the exact mapping, phase, identity,
  path, message, identity cause and byte-budget context FR-001 specifies.
  Located refusals retain their offered-byte coordinates; absent or
  unrenderable regions retain only the native zero-width origin fallback.
  The original refusal remains available and unchanged for CST, whose
  region stays absent or retains its original endpoints. Direct native
  projection and `Source::read` agree on every native field, with no
  second admission or dummy source.
